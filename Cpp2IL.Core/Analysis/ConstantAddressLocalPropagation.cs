using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) A register that holds the address of one local on every path (two arms each `add x0, sp, #8` before a shared
// call: the SSA phi became a local assigned `&sick` in both predecessors) is that address. Typed after the struct it points to,
// the merged local stored a managed pointer into a struct-typed local ("stores M into V", calc.MakeDefaultPokeSickCont). When
// every write of a local is `L = &X` for the same X and every read of L is a whole operand, the reads become &X and the writes go.
public static class ConstantAddressLocalPropagation
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var instructions = graph.Instructions.ToList();
        var count = 0; var resolve = false;
        foreach (var group in instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!))
        {
            var local = group.Key;
            if (local.IsThis || local.IsReturn || local.IsReturnBuffer || method.ParameterLocals.Contains(local)) continue;
            var writes = group.ToList();
            if (writes.Any(w => w is not { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: LocalVariable }] })) continue;
            var targets = writes.Select(w => ((AddressOf)w.Operands[1]).Target).Distinct().ToList();
            if (targets.Count != 1 || ReferenceEquals(targets[0], local)) continue;
            var reads = instructions.Where(i => !writes.Contains(i) && i.Operands.Any(o => Mentions(o, local))).ToList();
            // every read is the local itself as a whole operand (never a field, memory base or address of it)
            // (or the base of a memory access through it: [L + k] is [X + k], X's field once resolved)
            if (reads.Any(r => r.Operands.Select((o, n) => (o, n)).Any(p => Mentions(p.o, local)
                    && (p.o is not (LocalVariable or MemoryOperand { Index: null, Base: LocalVariable }) || targets[0] is not LocalVariable && p.o is MemoryOperand
                        || r.IsAssignment && p.n == (r.IsCall ? 1 : 0) && p.o is LocalVariable)))) continue;
            foreach (var read in reads)
                for (var n = 0; n < read.Operands.Count; n++)
                    if (read.Operands[n] is LocalVariable l && ReferenceEquals(l, local))
                        read.SetOperand(n, new AddressOf(targets[0]));
                    else if (read.Operands[n] is MemoryOperand { Base: LocalVariable b } m && ReferenceEquals(b, local))
                    { read.SetOperand(n, new MemoryOperand((LocalVariable)targets[0], addend: m.Addend)); resolve = true; }
            foreach (var write in writes) { write.OpCode = OpCode.Nop; write.SetOperands(); }
            count++;
        }
        // (BDSP fork) the same for `L = P + k` on every path, P a parameter never written (str x22, [x19, #0x18]! - the pre-index
        // writeback leaves x19 = this + 0x18 in each arm of a coroutine's MoveNext, then stur w8, [x19, #-0x8] sets <>1__state):
        // when every read of L is a memory base, [L + j] is [P + k + j], the field once resolved
        foreach (var group in graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!).ToList())
        {
            var local = group.Key;
            if (local.IsThis || local.IsReturn || local.IsReturnBuffer || method.ParameterLocals.Contains(local)) continue;
            var writes = group.ToList();
            if (writes.Any(w => w is not { OpCode: OpCode.Add, Operands: [_, LocalVariable, Immediate] })) continue;
            var bases = writes.Select(w => (LocalVariable)w.Operands[1]).Distinct().ToList();
            var offsets = writes.Select(w => ((Immediate)w.Operands[2]).Value).Distinct().ToList();
            if (bases.Count != 1 || offsets.Count != 1 || ReferenceEquals(bases[0], local) || !method.ParameterLocals.Contains(bases[0])
                || bases[0].Type is not { IsValueType: false } || graph.Instructions.Any(i => i.Destination is LocalVariable d && ReferenceEquals(d, bases[0])))
                continue;
            var all = graph.Instructions.ToList();
            var reads = all.Where(i => !writes.Contains(i) && i.Operands.Any(o => Mentions(o, local))).ToList();
            if (reads.Count == 0 || reads.Any(r => r.Operands.Any(o => Mentions(o, local)
                    && o is not MemoryOperand { Index: null, Base: LocalVariable b } || r.IsAssignment && r.Destination is LocalVariable d && ReferenceEquals(d, local))))
                continue;
            foreach (var read in reads)
                for (var n = 0; n < read.Operands.Count; n++)
                    if (read.Operands[n] is MemoryOperand { Base: LocalVariable b } m && ReferenceEquals(b, local))
                        read.SetOperand(n, new MemoryOperand(bases[0], addend: m.Addend + offsets[0]));
            foreach (var write in writes) { write.OpCode = OpCode.Nop; write.SetOperands(); }
            resolve = true;
            count++;
        }
        if (resolve) MetadataResolver.ResolveFieldOffsets(method);
        return count;
    }

    private static bool Mentions(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        AddressOf { Target: var t } => Mentions(t, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Mentions(f.Parent, local),
        MemoryOperand m => m.Base != null && Mentions(m.Base, local) || m.Index != null && Mentions(m.Index, local),
        _ => false
    };
}
