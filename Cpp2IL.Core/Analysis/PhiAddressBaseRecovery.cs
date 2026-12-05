using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (gap-battleui) a loop that keeps both an object and the address of one of its fields in registers: clang turns
// `for (i = 0; i < list.Count; i++) { ...; list = this._list; }` into `x9 = x22 + 0x18` (a pre-indexed `ldr w8, [x9, #0x18]!`
// next to x22 = list) on every way into the loop head, and the head reads `ldr w8, [x9]` (BUIActionList.Initialize). In SSA the
// read goes through p = phi(a_1..a_n), and next to it, in the same block, q = phi(b_1..b_n) with a_i = b_i + k on every edge
// - each a_i made by an exact 64-bit add of k to b_i, or itself a phi pairing the same way with b_i's phi (a loop of joins;
// assumed while it is being proven). Then p == q + k on every path, and [p + d] is [q + k + d]: the field read through the
// object the metadata resolver can type. Only memory operands are rewritten; the phis stay (dead ones go with DCE).
public static class PhiAddressBaseRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } cfg || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var definitions = new Dictionary<LocalVariable, Instruction>();
        var multiple = new HashSet<LocalVariable>();
        foreach (var instruction in cfg.Instructions)
            if (instruction.Destination is LocalVariable defined && !definitions.TryAdd(defined, instruction)) multiple.Add(defined);
        foreach (var defined in multiple) definitions.Remove(defined);
        if (!definitions.Values.Any(i => i.OpCode == OpCode.Phi)) return 0;
        var blockOf = new Dictionary<Instruction, Block>();
        foreach (var block in cfg.Blocks)
            foreach (var instruction in block.Instructions)
                blockOf[instruction] = block;
        var changed = 0;
        foreach (var instruction in cfg.Instructions.ToArray())
        {
            if (instruction.OpCode == OpCode.Phi) continue;
            for (var n = 0; n < instruction.Operands.Count; n++)
            {
                if (instruction.Operands[n] is not MemoryOperand { Base: LocalVariable pointer, Index: null, Scale: 0 } memory
                    || !definitions.TryGetValue(pointer, out var pointerPhi) || pointerPhi.OpCode != OpCode.Phi
                    || !blockOf.TryGetValue(pointerPhi, out var home)) continue;
                if (Pair(pointerPhi, home) is not var (root, offset) || offset + memory.Addend is < 0 or > int.MaxValue) continue;
                instruction.SetOperand(n, new MemoryOperand(root, addend: offset + memory.Addend));
                changed++;
            }
        }
        return changed;

        // a phi q in p's block with p == q + k on every path: (q, k)
        (LocalVariable Root, long Offset)? Pair(Instruction pointerPhi, Block home)
        {
            var incoming = pointerPhi.Operands.Skip(1).ToArray();
            if (incoming.Length < 2 || incoming.Any(o => o is not LocalVariable)) return null;
            // the offset the first edge proves names the candidate k
            if (FirstStep(pointerPhi, new HashSet<Instruction>()) is not { } k) return null;
            foreach (var candidate in home.Instructions)
            {
                if (candidate.OpCode != OpCode.Phi) continue;
                if (ReferenceEquals(candidate, pointerPhi) || candidate.Operands.Count != pointerPhi.Operands.Count
                    || candidate.Operands[0] is not LocalVariable { Type: { IsValueType: false } } root) continue;
                var assumed = new HashSet<(LocalVariable, LocalVariable)>();
                if (Same(pointerPhi, candidate, k, assumed)) return (root, k);
            }
            return null;
        }

        // the immediate of the first add found through the phi's operands (phis followed depth first)
        long? FirstStep(Instruction phi, HashSet<Instruction> seen)
        {
            if (!seen.Add(phi) || seen.Count > 64) return null;
            foreach (var operand in phi.Operands.Skip(1))
            {
                if (operand is not LocalVariable value) return null;
                if (AddedTo(value) is var (_, step)) return step;
                if (definitions.TryGetValue(value, out var inner) && inner.OpCode == OpCode.Phi && FirstStep(inner, seen) is { } found) return found;
            }
            return null;
        }

        // through plain register copies (`mov x9, x22`) to the value they copy
        LocalVariable Root(LocalVariable value)
        {
            for (var depth = 0; depth < 8 && definitions.TryGetValue(value, out var made)
                 && made is { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0, Operands: [_, LocalVariable copied] }; depth++)
                value = copied;
            return value;
        }

        // value = base + k by an exact 64-bit add of an immediate
        (LocalVariable Base, long K)? AddedTo(LocalVariable value)
            => definitions.TryGetValue(value, out var made)
               && made is { OpCode: OpCode.Add, NativeArithmeticSize: 8, Operands: [_, LocalVariable added, Immediate { Value: > 0 and < 0x10000 } step] }
                ? (added, step.Value) : null;

        // every operand pair of the two phis (same block, same edge order) satisfies a == b + k
        bool Same(Instruction aPhi, Instruction bPhi, long k, HashSet<(LocalVariable, LocalVariable)> assumed)
        {
            if (!assumed.Add(((LocalVariable)aPhi.Operands[0], (LocalVariable)bPhi.Operands[0]))) return true;
            if (assumed.Count > 64 || aPhi.Operands.Count != bPhi.Operands.Count) return false;
            for (var i = 1; i < aPhi.Operands.Count; i++)
            {
                if (aPhi.Operands[i] is not LocalVariable a || bPhi.Operands[i] is not LocalVariable b) return false;
                if (AddedTo(a) is var (added, step))
                {
                    if (step != k || !ReferenceEquals(Root(added), Root(b))) return false;
                    continue;
                }
                // both phis again, in one block: the pairing goes on there (a loop of joins)
                if (!definitions.TryGetValue(a, out var innerA) || innerA.OpCode != OpCode.Phi
                    || !definitions.TryGetValue(b, out var innerB) || innerB.OpCode != OpCode.Phi
                    || !blockOf.TryGetValue(innerA, out var blockA) || !blockOf.TryGetValue(innerB, out var blockB)
                    || !ReferenceEquals(blockA, blockB) || !Same(innerA, innerB, k, assumed)) return false;
            }
            return true;
        }
    }
}
