using System;
using System.Diagnostics;
using System.IO;
using System.Threading;
using Cpp2IL.Core.Logging;

namespace Cpp2IL.Core.Utils;

/// <summary>
/// (BDSP 2026-12-02) Wall time against process CPU time per generation stage, so the parallel stages' real use of the cores
/// shows (CPU/wall), with the lock contentions, GC pause time and peak resident memory of each. No System.Diagnostics.Process
/// (trimmed out of the published tool, and not for the in-player generator): Environment.CpuUsage and /proc/self/status.
/// </summary>
public static class StageClock
{
    private static long _wall = Stopwatch.GetTimestamp();
    private static TimeSpan _cpu = TimeSpan.Zero;
    private static long _contentions;
    private static TimeSpan _pause = TimeSpan.Zero;

    /// <summary>The first stage counts from here (Program.Main).</summary>
    public static void Start() => _wall = Stopwatch.GetTimestamp();

    /// <summary>Peak resident set (VmHWM) in MB where /proc exists, else the current working set.</summary>
    public static long PeakResidentMb()
    {
        try
        {
            foreach (var line in File.ReadLines("/proc/self/status"))
                if (line.StartsWith("VmHWM:", StringComparison.Ordinal))
                    return long.Parse(line.Substring(6).Trim().Split(' ')[0]) / 1024;
        }
        catch (Exception) { }
        return Environment.WorkingSet / 1048576;
    }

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
                           + $"heap {GC.GetTotalMemory(false) / 1048576} MB, peak resident {PeakResidentMb()} MB", "Stage");
        if (LibCpp2IL.LockProfiler.Enabled) Logger.InfoNewline($"Locks in stage {stage}: {LibCpp2IL.LockProfiler.Report()}", "Stage");
        _wall = now; _cpu = cpu; _contentions = contentions; _pause = pause;
    }
}
