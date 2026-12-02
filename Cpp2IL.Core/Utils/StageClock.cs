using System;
using System.Diagnostics;
using System.Threading;
using Cpp2IL.Core.Logging;

namespace Cpp2IL.Core.Utils;

/// <summary>
/// (BDSP 2026-12-02) Wall time against process CPU time per generation stage, so the parallel stages' real use of the cores
/// shows (CPU/wall), with the lock contentions, GC pause time and peak working set of each.
/// </summary>
public static class StageClock
{
    // the first stage counts from process start
    private static long _wall = Stopwatch.GetTimestamp()
        - (long)((DateTime.Now - Process.GetCurrentProcess().StartTime).TotalSeconds * Stopwatch.Frequency);
    private static TimeSpan _cpu = TimeSpan.Zero;
    private static long _contentions;
    private static TimeSpan _pause = TimeSpan.Zero;

    public static void Mark(string stage)
    {
        var process = Process.GetCurrentProcess();
        var now = Stopwatch.GetTimestamp();
        var cpu = process.TotalProcessorTime;
        var contentions = Monitor.LockContentionCount;
        var pause = GC.GetTotalPauseDuration();
        var wallMs = (now - _wall) * 1000.0 / Stopwatch.Frequency;
        var cpuMs = (cpu - _cpu).TotalMilliseconds;
        Logger.InfoNewline($"Stage {stage}: wall {wallMs:F0} ms, cpu {cpuMs:F0} ms ({(wallMs > 0 ? cpuMs / wallMs : 0):F1} cores), "
                           + $"lock contentions {contentions - _contentions}, GC pause {(pause - _pause).TotalMilliseconds:F0} ms, "
                           + $"heap {GC.GetTotalMemory(false) / 1048576} MB, peak working set {process.PeakWorkingSet64 / 1048576} MB", "Stage");
        if (LibCpp2IL.LockProfiler.Enabled) Logger.InfoNewline($"Locks in stage {stage}: {LibCpp2IL.LockProfiler.Report()}", "Stage");
        _wall = now; _cpu = cpu; _contentions = contentions; _pause = pause;
    }
}
