using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// Distribute ONE leading read over a pointer phi, before SSA destruction.
// No speculative read: every predecessor has only this successor. No read
// crosses a call/store/other instruction in the join. This preserves each
// edge's pointer provenance instead of merging static storage and array data.
public static class PhiMemoryLoadRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } cfg) return 0;
        var count = 0;
        foreach (var block in cfg.Blocks.ToArray())
        {
            var load = block.Instructions.FirstOrDefault(i => i.OpCode is not (OpCode.Phi or OpCode.Nop));
            // (gap-classmeta) plain reads into locals ahead of it in the join (`ldp s8, s9, [x20, #0xa8]` before the element load of a
            // shared tail): the pointer load may move above them - they neither write memory nor call
            for (var k = load == null ? -1 : block.Instructions.IndexOf(load); load != null && k < block.Instructions.Count; k++)
            {
                var candidate = block.Instructions[k];
                if (candidate is { OpCode: OpCode.Move, NativeReadSize: > 0, Operands: [LocalVariable, MemoryOperand { Base: LocalVariable b, Index: null, Scale: 0 }] }
                    && cfg.Instructions.Count(i => ReferenceEquals(i.Destination, b)) == 1
                    && cfg.Instructions.First(i => ReferenceEquals(i.Destination, b)) is { OpCode: OpCode.Phi } bPhi && block.Instructions.Contains(bPhi))
                { load = candidate; break; }
                if (candidate is not { OpCode: OpCode.Move, NativeWriteSize: 0, Operands: [LocalVariable, MemoryOperand or LocalVariable or Immediate] }
                    && candidate.OpCode is not (OpCode.Phi or OpCode.Nop)) break;
            }
            if (load != null && block.Instructions.Take(block.Instructions.IndexOf(load)).Any(i => i.OpCode is not (OpCode.Phi or OpCode.Nop)
                    && (i.Operands.Count < 2 || i.Operands[0] is not LocalVariable || i.NativeWriteSize != 0 || i.OpCode != OpCode.Move
                        || load.Operands[1] is MemoryOperand { Base: LocalVariable lb } && i.Operands.Skip(1).Any(o => Contains(o, lb))
                        || load.Operands[1] is MemoryOperand { Base: LocalVariable lb2 } && ReferenceEquals(i.Destination, lb2)))) continue;
            if (load is not { OpCode: OpCode.Move, NativeReadSize: > 0,
                Operands: [LocalVariable value, MemoryOperand { Base: LocalVariable pointer, Index: null, Scale: 0 } memory] }
                || ReferenceEquals(value, pointer) || block.Predecessors.Count < 2
                || block.Predecessors.Distinct().Count() != block.Predecessors.Count) continue;
            var definitions = cfg.Instructions.Where(i => ReferenceEquals(i.Destination, pointer)).ToArray();
            if (definitions is not [Instruction { OpCode: OpCode.Phi } phi]
                || !block.Instructions.Contains(phi) || phi.Operands.Count != block.Predecessors.Count + 1
                || phi.Operands.Skip(1).Any(o => o is not LocalVariable || ReferenceEquals(o, pointer))
                || cfg.Instructions.Count(i => ReferenceEquals(i.Destination, value)) != 1
                || block.Predecessors.Any(p => p.Successors.Count != 1 || !ReferenceEquals(p.Successors[0], block)
                    || ReferenceEquals(p, cfg.EntryBlock) || ReferenceEquals(p, cfg.ExitBlock)
                    || ReferenceEquals(p, block)
                    || p.Instructions.LastOrDefault()?.OpCode is OpCode.ConditionalJump or OpCode.IndirectJump or OpCode.Return or OpCode.Throw)
                || cfg.Instructions.Where(i => !ReferenceEquals(i, phi) && !ReferenceEquals(i, load))
                    .Any(i => i.Operands.Any(o => Contains(o, pointer)))) continue;
            var dominance = new DominatorInfo(cfg);
            var valid = true;
            for (var n = 0; n < block.Predecessors.Count; n++)
            {
                var input = (LocalVariable)phi.Operands[n + 1]; var predecessor = block.Predecessors[n];
                var writes = cfg.Instructions.Where(i => ReferenceEquals(i.Destination, input)).ToArray();
                if (method.ParameterLocals.Contains(input) && writes.Length == 0) continue;
                if (writes.Length != 1) { valid = false; break; }
                var owner = cfg.Blocks.SingleOrDefault(b => b.Instructions.Contains(writes[0]));
                if (owner == null || !dominance.Dominates(owner, predecessor)) { valid = false; break; }
            }
            if (!valid) continue;
            var inputs = new IOperand[phi.Operands.Count]; inputs[0] = value;
            for (var n = 0; n < block.Predecessors.Count; n++)
            {
                var predecessor = block.Predecessors[n];
                var edgeValue = new LocalVariable("phi_read_" + block.ID + "_" + n,
                    new(null, "phi_read_" + block.ID + "_" + n), value.Type);
                method.Locals.Add(edgeValue); inputs[n + 1] = edgeValue;
                IOperand edgeSource = new MemoryOperand(phi.Operands[n + 1], addend: memory.Addend);
                // Preserve a known object's split field address as [object+offset],
                // not an untyped pointer that survives until IL emission. This
                // is one exact SSA ADD, not recursive affine guessing. The usual
                // metadata/width resolver still owns the field identification.
                var incoming = (LocalVariable)phi.Operands[n + 1];
                var addressWrites = cfg.Instructions.Where(i => ReferenceEquals(i.Destination, incoming)).ToArray();
                if (addressWrites is [Instruction { OpCode: OpCode.Add,
                    Operands: [_, LocalVariable { Type: { IsValueType: false } ownerType } root, Immediate offset] }]
                    && ownerType is not (RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext
                        or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext or PointerTypeAnalysisContext or ByRefTypeAnalysisContext)
                    && offset.Value >= 0 && memory.Addend >= 0 && offset.Value <= int.MaxValue - memory.Addend
                    && cfg.Instructions.Count(i => ReferenceEquals(i.Destination, root)) <= 1)
                    edgeSource = new MemoryOperand(root, addend: offset.Value + memory.Addend);
                var edgeLoad = new Instruction(load.Index, OpCode.Move, edgeValue, edgeSource) { NativeReadSize = load.NativeReadSize };
                var insertion = predecessor.Instructions.Count;
                if (predecessor.Instructions.LastOrDefault()?.OpCode == OpCode.Jump) insertion--;
                predecessor.Instructions.Insert(insertion, edgeLoad);
            }
            phi.SetOperands(inputs.ToList()); block.Instructions.Remove(load); count++;
        }
        return count;
    }

    private static bool Contains(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable v => ReferenceEquals(v, local),
        MemoryOperand m => m.Base != null && Contains(m.Base, local) || m.Index != null && Contains(m.Index, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Contains(f.Parent, local),
        ArrayAccess a => ReferenceEquals(a.Array, local) || Contains(a.Index, local),
        ArrayLength a => ReferenceEquals(a.Array, local), AddressOf a => Contains(a.Target, local), _ => false
    };
}
