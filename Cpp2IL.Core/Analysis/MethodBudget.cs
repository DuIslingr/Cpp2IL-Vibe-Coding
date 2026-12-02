using System;
using System.Collections.Concurrent;
using System.Diagnostics;
using System.IO;
using System.Linq;
using System.Threading;
using Cpp2IL.Core.Api;
using Cpp2IL.Core.Logging;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// (BDSP fork) How many workers fill method bodies and what one method may cost - for the generator running inside the player on
/// a phone (2-4 GB for the whole app), where a method's analysis must never take the process down.
/// <list type="bullet">
/// <item>CPP2IL_WORKERS: parallel workers of the method stage (default: every core; phones 2).</item>
/// <item>CPP2IL_METHOD_MEMORY_BUDGET_MB: budget mode (default off; phones 512). Methods of more than CPP2IL_ALONE_METHOD_BYTES
/// native bytes (default 16000) run after the parallel stage, one at a time on a 256 MB-stack thread, the heap collected before
/// each; while one runs a watchdog samples the managed heap, and when the growth passes the valve (CPP2IL_BUDGET_VALVE_MB, default
/// the budget) it forces a full collection (at most once per CPP2IL_BUDGET_VALVE_INTERVAL_MS, default 1000): a method whose LIVE
/// growth is still over the budget is abandoned at its next pass boundary (or on OutOfMemoryException) and becomes a marker
/// body - generation goes on. Outside budget mode the big methods run on such threads beside the parallel stage.</item>
/// <item>CPP2IL_METHOD_MEMORY_REPORT=&lt;file&gt;: one row per analysed method (rva, native bytes, allocated bytes, ms; for the
/// methods run alone the peak heap growth and the peak live growth the forced collections found), the largest logged.</item>
/// </list>
/// </summary>
public static class MethodBudget
{
    private static bool Phone => OperatingSystem.IsAndroid() || OperatingSystem.IsIOS() || Environment.GetEnvironmentVariable("CPP2IL_PHONE_MODE") == "1";

    private static int Env(string name, int fallback) => int.TryParse(Environment.GetEnvironmentVariable(name), out var v) ? v : fallback;

    /// <summary>MaxDegreeOfParallelism of the method stage (-1 = every core).</summary>
    public static int Workers => GeneratorProfile.Workers ?? Env("CPP2IL_WORKERS", Phone ? 2 : -1);

    /// <summary>Heap growth one method run alone may cause, in MB (0 = budget mode off).</summary>
    public static int BudgetMb => GeneratorProfile.MethodMemoryBudgetMb ?? Env("CPP2IL_METHOD_MEMORY_BUDGET_MB", Phone ? 512 : 0);

    /// <summary>Native size above which a method runs alone in budget mode.</summary>
    public static int AloneBytes => Env("CPP2IL_ALONE_METHOD_BYTES", 16000);

    public static bool Enabled => BudgetMb > 0;

    public static string? ReportPath => Environment.GetEnvironmentVariable("CPP2IL_METHOD_MEMORY_REPORT");

    // ---- the method running alone under the budget -------------------------------------------------------------------------

    private static volatile bool _exceeded;
    private static long _peak;
    private static long _peakLive;
    private static long _valveCollections;
    /// <summary>Collections the budget watchdog forced (past the valve) while big methods ran alone.</summary>
    public static long ValveCollections => Interlocked.Read(ref _valveCollections);
    /// <summary>The largest live heap growth the budget watchdog's forced full collections found while the last method ran alone
    /// (0 when it never grew past the valve): what the method really holds, without uncollected garbage.</summary>
    public static long LastPeakLive => Interlocked.Read(ref _peakLive);
    [ThreadStatic] private static bool _budgetedThread;

    /// <summary>True on the thread analysing a budgeted method: the analysis profiler checks the budget at every pass boundary.</summary>
    internal static bool Active => _budgetedThread;

    internal static void ThrowIfExceeded()
    {
        if (_budgetedThread && _exceeded)
            throw new DecompilerException($"Method analysis passed the memory budget ({BudgetMb} MB of heap growth)");
    }

    /// <summary>Runs one method alone: full collection first, a watchdog sampling the heap meanwhile. Returns the peak heap
    /// growth in bytes.</summary>
    public static long RunAlone(Action fill)
    {
        GC.Collect(); GC.WaitForPendingFinalizers(); GC.Collect();
        var baseline = GC.GetTotalMemory(false);
        var limit = (long)BudgetMb * 1024 * 1024;
        // CPP2IL_BUDGET_VALVE_MB: the growth past which the watchdog collects (default the budget itself: the runtime collects
        // garbage on its own, a forced full collection is only worth it when the method may really be over; small = fine live
        // sampling for measurements). CPP2IL_BUDGET_VALVE_INTERVAL_MS: at most one forced collection per interval (default 1000)
        var valve = int.TryParse(Environment.GetEnvironmentVariable("CPP2IL_BUDGET_VALVE_MB"), out var valveMb) ? valveMb * 1048576L : limit;
        var interval = int.TryParse(Environment.GetEnvironmentVariable("CPP2IL_BUDGET_VALVE_INTERVAL_MS"), out var intervalMs) ? intervalMs : 1000;
        _exceeded = false; _peak = 0; _peakLive = 0;
        using var done = new ManualResetEventSlim(false);
        var watchdog = new Thread(() =>
        {
            var lastValve = 0L;
            do
            {
                var grown = GC.GetTotalMemory(false) - baseline;
                if (grown > Interlocked.Read(ref _peak)) Interlocked.Exchange(ref _peak, grown);
                // Most of the growth is garbage the collector has not taken yet (a 100 KB static constructor allocates
                // gigabytes in all but holds ~40 MB). Past the valve (the budget), collect (at most once per interval) and
                // judge the method by what is still alive: only that over the budget abandons it.
                if (limit > 0 && grown > valve && Environment.TickCount64 - lastValve > interval)
                {
                    GC.Collect(2, GCCollectionMode.Forced, blocking: true, compacting: false);
                    lastValve = Environment.TickCount64;
                    var live = GC.GetTotalMemory(false) - baseline;
                    if (live > Interlocked.Read(ref _peakLive)) Interlocked.Exchange(ref _peakLive, live);
                    if (live > limit) _exceeded = true;
                    Interlocked.Increment(ref _valveCollections);
                }
            } while (!done.Wait(10));
        }) { IsBackground = true, Name = "Cpp2IL method budget" };
        watchdog.Start();
        _budgetedThread = true;
        try
        {
            fill();
        }
        finally
        {
            _budgetedThread = false;
            done.Set();
            watchdog.Join();
            _exceeded = false;
        }
        return Interlocked.Read(ref _peak);
    }

    // ---- per-method report -------------------------------------------------------------------------------------------------

    private static readonly ConcurrentBag<(ulong rva, string name, int bytes, long allocated, double ms, long peak, long live)> Rows = new();

    public static bool Reporting => ReportPath != null;

    public static void Record(MethodAnalysisContext method, long allocated, double ms, long peak, long live = 0)
        => Rows.Add((method.Rva, method.FullName, method.RawBytes.Length, allocated, ms, peak, live));

    public static void WriteReport()
    {
        if (ReportPath is not { } path || Rows.IsEmpty) return;
        var rows = Rows.OrderByDescending(r => Math.Max(r.allocated, r.peak)).ToList();
        using (var w = new StreamWriter(path))
        {
            w.WriteLine("rva\tnative_bytes\tallocated_mb\tms\tpeak_heap_growth_mb\tpeak_live_after_full_gc_mb\tmethod");
            foreach (var r in rows)
                w.WriteLine($"{r.rva:X}\t{r.bytes}\t{r.allocated / 1048576.0:F1}\t{r.ms:F0}\t{(r.peak > 0 ? (r.peak / 1048576.0).ToString("F1") : "")}\t{(r.live > 0 ? (r.live / 1048576.0).ToString("F1") : "")}\t{r.name}");
        }
        Logger.InfoNewline($"Per-method memory report: {path} ({rows.Count} methods). Largest: "
                           + string.Join("; ", rows.Take(8).Select(r => $"{r.name} {r.bytes} B: alloc {r.allocated / 1048576.0:F0} MB"
                               + (r.peak > 0 ? $", peak +{r.peak / 1048576.0:F0} MB (live after full GC +{r.live / 1048576.0:F0} MB)" : "") + $", {r.ms:F0} ms")), "Budget");
        Rows.Clear();
    }

    public static Stopwatch StartTimer() => Stopwatch.StartNew();
}
