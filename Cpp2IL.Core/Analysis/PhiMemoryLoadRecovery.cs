using System.Collections.Generic;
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
    // staticOnly (gap-classmeta): a second round distributes only class-static reads (the field read through the storage phi the
    // first round made); any other leading load stays where the first round left it
    public static int Run(MethodAnalysisContext method, bool staticOnly = false)
    {
        if (method.ControlFlowGraph is not { } cfg) return 0;
        var count = 0;
        var edgeReads = new HashSet<LocalVariable>();
        foreach (var block in cfg.Blocks.ToArray())
        // (gap-e2e) the next leading read once one has moved onto the edges (EvCmd_DISPLAY_MESSAGE: ShowDisplayMessage(
        // [x8], [x9]) of a shared tail - x8 and x9 each a literal slot on one way in, split[1] / split[0] on the other)
        for (int pass = 0, last = -1; pass < 8 && last != count; pass++)
        {
            last = count;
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
                // (gap-e2e) a later pass moves a read only over constants and copies, never above another read (a class test's
                // klass read before the field read it guards: BoxWindow.RestoreRangeSelect)
                if (pass > 0 && candidate is { Operands: [_, MemoryOperand] }) break;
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
            if (staticOnly && !(definitions is [Instruction { OpCode: OpCode.Phi } staticPhi] && StaticStorageRead(cfg, staticPhi, memory))) continue;
            if (definitions is not [Instruction { OpCode: OpCode.Phi } phi]
                || !block.Instructions.Contains(phi) || phi.Operands.Count != block.Predecessors.Count + 1
                || phi.Operands.Skip(1).Any(o => o is not LocalVariable || ReferenceEquals(o, pointer))
                || cfg.Instructions.Count(i => ReferenceEquals(i.Destination, value)) != 1
                || block.Predecessors.Any(p => (p.Successors.Count != 1 || !ReferenceEquals(p.Successors[0], block)
                        || p.Instructions.LastOrDefault()?.OpCode is OpCode.ConditionalJump) && !StaticStorageRead(cfg, phi, memory)
                    || ReferenceEquals(p, cfg.EntryBlock) || ReferenceEquals(p, cfg.ExitBlock)
                    || ReferenceEquals(p, block)
                    || p.Instructions.LastOrDefault()?.OpCode is OpCode.IndirectJump or OpCode.Return or OpCode.Throw)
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
            // (gap-e2e) a later pass takes a read through a phi of the original ways in only, never one through the values an
            // earlier pass read onto the edges (a chained dereference: navigator.userParam then its as-cast)
            if (pass > 0 && phi.Operands.Skip(1).Any(o => o is LocalVariable l && edgeReads.Contains(l))) continue;
            var inputs = new IOperand[phi.Operands.Count]; inputs[0] = value;
            for (var n = 0; n < block.Predecessors.Count; n++)
            {
                var predecessor = block.Predecessors[n];
                // (a later pass over the same join names its reads apart: one register name is one variable downstream)
                var edgeName = "phi_read_" + block.ID + "_" + n + (pass > 0 ? "_" + pass : "");
                var edgeValue = new LocalVariable(edgeName, new(null, edgeName), value.Type);
                method.Locals.Add(edgeValue); inputs[n + 1] = edgeValue; edgeReads.Add(edgeValue);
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
                if (predecessor.Instructions.LastOrDefault()?.OpCode is OpCode.Jump or OpCode.ConditionalJump) insertion--;
                predecessor.Instructions.Insert(insertion, edgeLoad);
            }
            phi.SetOperands(inputs.ToList()); block.Instructions.Remove(load); count++;
        }
        return count;
    }

    // (gap-classmeta) a read of class static storage through a phi of class handles (`klass = c ? typeof(A) : typeof(B);
    // klass->static_fields`, BattleStr.getTextDataModel), or of a static field through a phi of such storage: in IL these become
    // ldsfld of each class's own field, which never faults (the type initializer runs first), so a predecessor that also branches
    // elsewhere (its class-init check) may read it ahead of its branch
    // Only for a phi of DIFFERENT classes: one class on every path is an exact pointer the metadata resolver already reads as is.
    private static bool StaticStorageRead(ISILControlFlowGraph cfg, Instruction phi, MemoryOperand memory)
    {
        var owners = new List<string>();
        foreach (var operand in phi.Operands.Skip(1))
        {
            if (operand is not LocalVariable input || cfg.Instructions.Where(i => ReferenceEquals(i.Destination, input)).ToArray() is not [var def]) return false;
            if (memory.Addend == 0xB8 && def is { OpCode: OpCode.Move, Operands: [_, TypeAnalysisContext klass] }) owners.Add(klass.FullName);
            else if (input.Type is StaticFieldStorageTypeAnalysisContext storage && def is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Addend: 0xB8 }] })
                owners.Add(storage.OwnerType.FullName);
            else return false;
        }
        return owners.Distinct().Count() > 1;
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
