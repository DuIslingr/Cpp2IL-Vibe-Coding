using System;
using System.Collections.Concurrent;
using System.Diagnostics;
using System.Linq;
using System.Threading;

namespace LibCpp2IL;

/// <summary>
/// (BDSP 2026-12-02) CPP2IL_PROFILE_LOCKS=1: how often each named lock of the parallel method stage is taken, how often a
/// thread had to wait for it and for how long in all. Off, Enter is Monitor.Enter.
/// </summary>
public static class LockProfiler
{
    public static readonly bool Enabled = Environment.GetEnvironmentVariable("CPP2IL_PROFILE_LOCKS") == "1";
    private sealed class Counter { public long Taken, Waited, WaitTicks; }
    private static readonly ConcurrentDictionary<string, Counter> Counters = new();

    public static void Enter(object gate, string name)
    {
        if (!Enabled) { Monitor.Enter(gate); return; }
        var counter = Counters.GetOrAdd(name, _ => new Counter());
        Interlocked.Increment(ref counter.Taken);
        if (Monitor.TryEnter(gate)) return;
        var start = Stopwatch.GetTimestamp();
        Monitor.Enter(gate);
        Interlocked.Increment(ref counter.Waited);
        Interlocked.Add(ref counter.WaitTicks, Stopwatch.GetTimestamp() - start);
    }

    public static void Record(string name, bool waited, long waitTicks)
    {
        if (!Enabled) return;
        var counter = Counters.GetOrAdd(name, _ => new Counter());
        Interlocked.Increment(ref counter.Taken);
        if (!waited) return;
        Interlocked.Increment(ref counter.Waited);
        Interlocked.Add(ref counter.WaitTicks, waitTicks);
    }

    /// <summary>One line per lock (taken / waited / total wait), then the counters restart.</summary>
    public static string Report()
    {
        var text = string.Join("; ", Counters.OrderByDescending(c => c.Value.WaitTicks).Select(c =>
            $"{c.Key}: taken {c.Value.Taken}, waited {c.Value.Waited}, {c.Value.WaitTicks * 1000.0 / Stopwatch.Frequency:F0} ms"));
        Counters.Clear();
        return text;
    }
}
