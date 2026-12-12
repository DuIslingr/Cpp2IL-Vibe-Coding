using System;
using System.Collections.Concurrent;
using System.Diagnostics;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// (BDSP fork) per-pass wall time of MethodAnalysisContext.Analyze, keyed by the source line of the pass. Off unless
/// CPP2IL_PROFILE_PASSES=&lt;ms&gt; is set: then a method whose analysis takes at least that long prints its slowest passes, a single
/// pass over the threshold is printed as soon as it ends (so a run stopped by a time limit still shows where it was), and the
/// totals over all methods are printed at exit (CPP2IL_PROFILE_PASSES_TOTALS=1).
/// </summary>
public sealed class AnalysisProfiler
{
    private static readonly long ThresholdMs = long.TryParse(Environment.GetEnvironmentVariable("CPP2IL_PROFILE_PASSES"), out var ms) ? ms : -1;
    // CPP2IL_PROFILE_LIVE_MIN_BYTES=<n>: for methods of at least n native bytes, a full collection after every pass and the live
    // heap recorded (slow; for one method at a time, CPP2IL_ONLY_RVAS): which pass leaves how much alive
    private static readonly int LiveMinBytes = int.TryParse(Environment.GetEnvironmentVariable("CPP2IL_PROFILE_LIVE_MIN_BYTES"), out var lb) ? lb : -1;
    private readonly long _liveBase = -1;
    private long _livePeak;
    private string _livePeakLine = "";
    private readonly System.Collections.Generic.List<string> _liveSteps = new();
    private static readonly ConcurrentDictionary<string, long> Totals = new();
    private static readonly ConcurrentDictionary<string, long> AllocTotals = new();
    private long _lastAlloc;
    private static int _registered;

    private readonly MethodAnalysisContext _method;
    private bool _budgetOnly;
    private readonly long _start;
    private long _last;
    private readonly System.Collections.Generic.List<(string line, long ticks)> _marks = new();

    [ThreadStatic] private static AnalysisProfiler? _current;
    // (gen-mem) a method whose analysis throws never reaches Finish: its profiler (and the method it names) would stay on the
    // thread. The method stage calls this after every method, where no profiler is open.
    internal static void ResetThread() => _current = null;
    private AnalysisProfiler? _outer;

    private AnalysisProfiler(MethodAnalysisContext method)
    {
        _method = method;
        if (LiveMinBytes >= 0 && method.RawBytes.Length >= LiveMinBytes) _liveBase = GC.GetTotalMemory(true);
        _start = _last = Stopwatch.GetTimestamp();
        _lastAlloc = GC.GetAllocatedBytesForCurrentThread();
        _outer = _current;
        _current = this;
    }

    /// <summary>A mark inside a pass (attributed to the caller's line), on the profiler of the method this thread analyses.</summary>
    public static void Here([CallerLineNumber] int lineNumber = 0, [CallerFilePath] string file = "") => _current?.Mark(lineNumber, file);

    /// <summary>A mark under a key of the caller's choosing (e.g. per opcode), on the current profiler.</summary>
    public static void HereAs(string key) => _current?.Mark(0, key);
    public static bool Active => _current != null && !_current._budgetOnly;

    public static AnalysisProfiler? Start(MethodAnalysisContext method, string? label = null)
    {
        if (ThresholdMs < 0) return MethodBudget.Active ? new AnalysisProfiler(method) { _budgetOnly = true } : null;
        if (Environment.GetEnvironmentVariable("CPP2IL_PROFILE_PASSES_TOTALS") == "1" && System.Threading.Interlocked.Exchange(ref _registered, 1) == 0)
            AppDomain.CurrentDomain.ProcessExit += (_, _) => PrintTotals();
        if (method.RawBytes.Length >= 20000 && label == null)
            Console.Error.WriteLine($"PROFILE start {method.FullName} {method.RawBytes.Length} bytes");
        return new AnalysisProfiler(method);
    }

    private static double Ms(long ticks) => ticks * 1000.0 / Stopwatch.Frequency;

    public void Mark([CallerLineNumber] int lineNumber = 0, [CallerFilePath] string file = "")
    {
        var line = lineNumber == 0 ? file : System.IO.Path.GetFileNameWithoutExtension(file) + ":" + lineNumber;
        MethodBudget.ThrowIfExceeded();
        if (_budgetOnly) return;
        var now = Stopwatch.GetTimestamp();
        var ticks = now - _last;
        _last = now;
        _marks.Add((line, ticks));
        var allocated = GC.GetAllocatedBytesForCurrentThread();
        var bytes = allocated - _lastAlloc;
        _lastAlloc = allocated;
        AllocTotals.AddOrUpdate(line, bytes, (_, t) => t + bytes);
        if (_liveBase >= 0)
        {
            var live = GC.GetTotalMemory(true) - _liveBase;
            if (live > _livePeak) { _livePeak = live; _livePeakLine = line; }
            _liveSteps.Add($"{line}:{live / 1048576}");
            _last = Stopwatch.GetTimestamp();   // the collection is not the pass's time
        }
        Totals.AddOrUpdate(line, ticks, (_, t) => t + ticks);
        if (Ms(ticks) >= ThresholdMs)
            Console.Error.WriteLine($"PROFILE pass {line} {Ms(ticks):F0} ms (at {Ms(now - _start):F0} ms) {_method.FullName}");
    }

    public void Finish()
    {
        _current = _outer;
        if (_liveBase >= 0)
            Console.Error.WriteLine($"PROFILE live {_method.FullName}: peak +{_livePeak / 1048576} MB after {_livePeakLine}; " + string.Join(" ", _liveSteps));
        if (_budgetOnly) return;
        var total = Stopwatch.GetTimestamp() - _start;
        if (Ms(total) < ThresholdMs) return;
        var top = _marks.GroupBy(m => m.line).Select(g => (line: g.Key, ticks: g.Sum(m => m.ticks))).OrderByDescending(m => m.ticks).Take(15);
        Console.Error.WriteLine($"PROFILE method {_method.FullName} {_method.RawBytes.Length} bytes {_method.ConvertedIsil?.Count} isil: {Ms(total):F0} ms; "
                                + string.Join(", ", top.Select(m => $"{m.line} {Ms(m.ticks):F0}")));
    }

    private static void PrintTotals()
    {
        Console.Error.WriteLine("PROFILE totals: " + string.Join(", ", Totals.OrderByDescending(t => t.Value).Take(40).Select(t => $"{t.Key} {Ms(t.Value):F0}")));
        Console.Error.WriteLine("PROFILE allocation totals (MB): " + string.Join(", ", AllocTotals.OrderByDescending(t => t.Value).Take(60).Select(t => $"{t.Key} {t.Value / 1048576}")));
    }
}
