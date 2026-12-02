using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using System.Text.RegularExpressions;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Analysis;

// (gap-calls r3) IL2CPP emits `_inline` copies of small methods into other translation units for cross-file inlining; when
// clang then keeps such a copy out of line it is a function no metadata names ("Method not found @1C93200": a copy of
// SequenceCameraObject.CalcPseudoTarget(in Vector3, in Vector3) next to BattleViewSystem's code, with its own method-init
// flag reached through the GOT). A call to an unknown native function is a call of managed method M when their bodies are
// the same code: equal length within 16 instructions, the same instruction sequence with immediates/addresses masked, every
// difference inside the first 32 instructions (frame saves and the method-init guard: flag address, cbnz/tbnz, usage index), and the same
// call targets in the same order outside the init call. M must be the only method at its address. Same code, same ABI.
public static class NativeInlineCopyRecovery
{
    private static readonly ConcurrentDictionary<(ApplicationAnalysisContext, ulong), MethodAnalysisContext?> Cache = new();
    private static readonly ConcurrentDictionary<ApplicationAnalysisContext, ulong[]> Starts = new();
    // per method start: its instruction count and a hash of its callee sequence (built once, on the first query)
    private static readonly ConcurrentDictionary<ApplicationAnalysisContext, Lazy<List<(ulong Start, int Count, int Calls)>>> Index = new();
    private static readonly Regex Numbers = new(@"0x[0-9A-Fa-f]+|#-?\d+|\b\d+\b", RegexOptions.Compiled);

    public static MethodAnalysisContext? For(ApplicationAnalysisContext app, ulong target)
        => Cache.GetOrAdd((app, target), key => Find(key.Item1, key.Item2));

    private static MethodAnalysisContext? Find(ApplicationAnalysisContext app, ulong target)
    {
        try
        {
            if (app.Binary.PointerSizeBytes != 8 || app.MethodsByAddress.ContainsKey(target)) return null;
            var keys = app.GetOrCreateKeyFunctionAddresses();
            if (keys.IsKeyFunctionAddress(target)) return null;
            var starts = Starts.GetOrAdd(app, a => a.MethodsByAddress.Keys.Where(k => k != 0).OrderBy(k => k).ToArray());
            var copy = Body(app, target, starts);
            if (copy == null || copy.Count < 24) return null;
            var initMethod = keys.il2cpp_codegen_initialize_method;
            var copyCalls = Calls(copy, initMethod);
            if (copyCalls.Count == 0) return null;
            var length = copy.Count;
            if (Environment.GetEnvironmentVariable("CPP2IL_INLINE_COPY_DEBUG") == "1")
                Console.Error.WriteLine($"INLINE_COPY {target:X}: {length} instructions, {copyCalls.Count} calls");
            var callsHash = Hash(copyCalls);
            var index = Index.GetOrAdd(app, a => new Lazy<List<(ulong, int, int)>>(() =>
            {
                var list = new List<(ulong, int, int)>();
                foreach (var start in starts)
                {
                    if (!a.MethodsByAddress.TryGetValue(start, out var ms) || ms.Count != 1) continue;
                    try
                    {
                        if (Body(a, start, starts) is { Count: >= 24 } body) list.Add((start, body.Count, Hash(Calls(body, initMethod))));
                    }
                    catch (Exception) { }
                }
                return list;
            })).Value;
            MethodAnalysisContext? found = null;
            foreach (var (start, count, calls) in index)
            {
                if (Environment.GetEnvironmentVariable("CPP2IL_INLINE_COPY_DEBUG") == "1" && app.MethodsByAddress[start][0].Name == Environment.GetEnvironmentVariable("CPP2IL_INLINE_COPY_NAME"))
                    Console.Error.WriteLine($"INLINE_COPY candidate {start:X} count {count} calls {calls} want {callsHash}");
                if (calls != callsHash || Math.Abs(count - length) > 16) continue;
                var methods = app.MethodsByAddress[start];
                var candidate = Body(app, start, starts);
                if (candidate == null || !Calls(candidate, initMethod).SequenceEqual(copyCalls)) continue;
                if (!SameCode(copy, candidate)) continue;
                if (Environment.GetEnvironmentVariable("CPP2IL_INLINE_COPY_DEBUG") == "1")
                    Console.Error.WriteLine($"INLINE_COPY {target:X} ({length}) matches {start:X} {methods[0].FullName} ({candidate.Count})");
                if (found != null && !ReferenceEquals(found, methods[0])) return null;   // ambiguous
                found = methods[0];
            }
            return found;
        }
        catch (Exception) { return null; }
    }

    // instructions from `start` up to the next known method start (at most 2048), trailing NOPs dropped
    private static List<Arm64Instruction>? Body(ApplicationAnalysisContext app, ulong start, ulong[] starts)
    {
        var next = Array.BinarySearch(starts, start + 1);
        if (next < 0) next = ~next;
        var end = next < starts.Length ? starts[next] : start + 0x2000;
        var size = (int)Math.Min(end - start, 0x2000);
        if (size <= 0 || !app.Binary.TryMapVirtualAddressToRaw(start, out var raw)) return null;
        var content = app.Binary.GetRawBinaryContent();
        var rawStart = (int)raw;
        if (rawStart + size > content.Length) return null;
        List<Arm64Instruction> list = [];
        foreach (var instruction in Disassembler.Disassemble(content.Slice(rawStart, size), start, new Disassembler.Options(true, true, false)))
            list.Add(instruction);
        // (an unknown target has no known next start: stop after a ret / tail branch that nothing earlier branches past)
        var reach = start;
        for (var n = 0; n < list.Count; n++)
        {
            var i = list[n];
            if (Target(i) is { } t && t > reach && t < end) reach = t;
            var terminal = i.Mnemonic == Arm64Mnemonic.RET
                || i.Mnemonic == Arm64Mnemonic.B && i.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL
                   && !(i.BranchTarget >= start && i.BranchTarget <= i.Address);
            if (terminal && i.Address >= reach) { list.RemoveRange(n + 1, list.Count - n - 1); break; }
        }
        while (list.Count > 0 && list[^1].Mnemonic == Arm64Mnemonic.NOP) list.RemoveAt(list.Count - 1);
        return list;
    }

    private static ulong? Target(Arm64Instruction i) => i.Mnemonic switch
    {
        Arm64Mnemonic.B => i.BranchTarget,
        Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ => unchecked((ulong)((long)i.Address + i.Op1Imm)),
        Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ => unchecked((ulong)((long)i.Address + i.Op2Imm)),
        _ => null,
    };

    private static List<ulong> Calls(List<Arm64Instruction> body, ulong initMethod)
        => body.Where(i => i.Mnemonic is Arm64Mnemonic.BL || i.Mnemonic == Arm64Mnemonic.B && i.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL
                && !(i.BranchTarget >= body[0].Address && i.BranchTarget <= body[^1].Address))
            .Select(i => i.BranchTarget).Where(t => t != initMethod).ToList();

    private static int Hash(List<ulong> calls)
    {
        var hash = new HashCode();
        foreach (var call in calls) hash.Add(call);
        return hash.ToHashCode();
    }

    private static string Token(Arm64Instruction i) => Numbers.Replace(i.ToString(), "N");

    // the same masked sequence, differing (LCS) only inside the first 16 instructions of each
    private static bool SameCode(List<Arm64Instruction> a, List<Arm64Instruction> b)
    {
        var x = a.Select(Token).ToArray();
        var y = b.Select(Token).ToArray();
        // skip the common suffix, then the rest must fit in the prologue window
        int i = x.Length - 1, j = y.Length - 1;
        while (i >= 0 && j >= 0 && x[i] == y[j]) { i--; j--; }
        return i < 32 && j < 32;   // (the frame saves, the method-init guard and its class init: up to ~30 instructions)
    }
}
