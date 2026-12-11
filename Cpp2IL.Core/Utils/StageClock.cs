using System;
using System.Diagnostics;
using System.IO;
using System.Threading;
using Cpp2IL.Core.Logging;

namespace Cpp2IL.Core.Utils;

/// <summary>
/// (BDSP 2026-12-02) Wall time against process CPU time per generation stage, so the parallel stages' real use of the cores
/// shows (CPU/wall), with the lock contentions, GC pause time and peak resident memory of each. Environment.CpuUsage and /proc/self/status;
/// on Windows the peak comes from Process.PeakWorkingSet64 (the published tool may trim System.Diagnostics.Process: then the
/// current working set).
/// </summary>
public static class StageClock
{
    private static long _wall = Stopwatch.GetTimestamp();
    private static TimeSpan _cpu = TimeSpan.Zero;
    private static long _contentions;
    private static TimeSpan _pause = TimeSpan.Zero;

    /// <summary>The first stage counts from here (Program.Main).</summary>
    public static void Start() => _wall = Stopwatch.GetTimestamp();

    // CPP2IL_STAGE_LIVE=1: also the live heap after a full collection, and the current resident set, at every stage mark
    private static readonly bool Live = Environment.GetEnvironmentVariable("CPP2IL_STAGE_LIVE") == "1";

    public static long ResidentMb()
    {
        try
        {
            foreach (var line in File.ReadLines("/proc/self/status"))
                if (line.StartsWith("VmRSS:", StringComparison.Ordinal))
                    return long.Parse(line.Substring(6).Trim().Split(' ')[0]) / 1024;
        }
        catch (Exception) { }
        return Environment.WorkingSet / 1048576;
    }

    /// <summary>Peak resident set in MB: VmHWM where /proc exists, else (Windows) the process's peak working set, else the
    /// current working set.</summary>
    public static long PeakResidentMb()
    {
        try
        {
            foreach (var line in File.ReadLines("/proc/self/status"))
                if (line.StartsWith("VmHWM:", StringComparison.Ordinal))
                    return long.Parse(line.Substring(6).Trim().Split(' ')[0]) / 1024;
        }
        catch (Exception) { }
        try { return PeakWorkingSetMb(); }
        catch (Exception) { }               // (a trimmed tool without System.Diagnostics.Process)
        return Environment.WorkingSet / 1048576;
    }

    // separate, so a missing System.Diagnostics.Process fails here and not in PeakResidentMb's compilation
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static long PeakWorkingSetMb()
    {
        using var p = Process.GetCurrentProcess();
        return p.PeakWorkingSet64 / 1048576;
    }

    // CPP2IL_STAGE_LIVE: allocation per named step inside a stage (Count), printed and cleared with the next mark
    public static readonly bool Detail = Live;
    private static readonly System.Collections.Concurrent.ConcurrentDictionary<string, long> Steps = new();
    public static long Allocated() => GC.GetAllocatedBytesForCurrentThread();
    public static void Count(string step, long since) { if (Detail) Steps.AddOrUpdate(step, GC.GetAllocatedBytesForCurrentThread() - since, (_, v) => v + GC.GetAllocatedBytesForCurrentThread() - since); }

    public static void Mark(string stage)
    {
        var now = Stopwatch.GetTimestamp();
        var cpu = Environment.CpuUsage.TotalTime;
        var contentions = Monitor.LockContentionCount;
        var pause = GC.GetTotalPauseDuration();
        var wallMs = (now - _wall) * 1000.0 / Stopwatch.Frequency;
        var cpuMs = (cpu - _cpu).TotalMilliseconds;
        Logger.InfoNewline($"Stage {stage}: wall {wallMs:F0} ms, cpu {cpuMs:F0} ms ({(wallMs > 0 ? cpuMs / wallMs : 0):F1} cores), "
                           + $"lock contentions {contentions - _contentions}, GC pause {(pause - _pause).TotalMilliseconds:F0} ms, "
                           + $"heap {GC.GetTotalMemory(false) / 1048576} MB, peak resident {PeakResidentMb()} MB"
                           + (Live ? $", live {GC.GetTotalMemory(true) / 1048576} MB, resident {ResidentMb()} MB" : ""), "Stage");
        if (Detail && !Steps.IsEmpty)
        {
            Logger.InfoNewline($"Allocation by step in {stage}: " + string.Join(", ", System.Linq.Enumerable.Select(
                System.Linq.Enumerable.OrderByDescending(Steps, p => p.Value), p => $"{p.Key} {p.Value / 1048576} MB")), "Stage");
            Steps.Clear();
        }
        if (LibCpp2IL.LockProfiler.Enabled) Logger.InfoNewline($"Locks in stage {stage}: {LibCpp2IL.LockProfiler.Report()}", "Stage");
        _wall = now; _cpu = cpu; _contentions = contentions; _pause = pause;
    }
}
