using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork 2026-12-02) A local nothing ever reads, written only by plain copies of locals and constants: a register the
// native code kept a value in that no recovered instruction consumes (FieldManager.OnZoneChange: `this` on one path, an int on
// another, coalesced into one local that only ever receives). Its copies emit stores of mixed kinds into one IL local
// ("stores I4 into a O local") for nothing: drop them. A copy from memory, a field or an array is kept (it may fault).
public static class UnreadCopyRemoval
{
    private static bool Mentions(IOperand? operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        MemoryOperand m => Mentions(m.Base, local) || Mentions(m.Index, local),
        FieldReference f => ReferenceEquals(f.Local, local) || Mentions(f.Parent, local),
        AddressOf a => Mentions(a.Target, local),
        ArrayAccess a => ReferenceEquals(a.Array, local) || Mentions(a.Index, local),
        ArrayLength l => ReferenceEquals(l.Array, local),
        PointerAccess p => Mentions(p.Base, local) || Mentions(p.Index, local),
        _ => false,
    };

    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var removed = 0;
        for (var round = 0; round < 4; round++)
        {
            var copies = graph.Blocks.SelectMany(b => b.Instructions.Select(i => (Block: b, Instruction: i)))
                .Where(p => p.Instruction is { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0, Operands: [LocalVariable, LocalVariable or Immediate] })
                .ToList();
            var candidates = copies.Select(p => (LocalVariable)p.Instruction.Operands[0]).Distinct()
                .Where(l => !method.ParameterLocals.Contains(l) && !l.IsThis).ToHashSet();
            // only locals every definition of which is such a copy, and that no operand reads
            foreach (var instruction in graph.Instructions)
            {
                for (var slot = 0; slot < instruction.Operands.Count; slot++)
                {
                    var operand = instruction.Operands[slot];
                    var isDestination = ReferenceEquals(operand, instruction.Destination) && operand is LocalVariable
                        && (slot == 0 || instruction.OpCode is OpCode.Call && slot == 1);
                    if (isDestination)
                    {
                        if (operand is LocalVariable written && candidates.Contains(written)
                            && !(instruction is { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0, Operands: [_, LocalVariable or Immediate] }))
                            candidates.Remove(written);
                        continue;
                    }
                    candidates.RemoveWhere(c => Mentions(operand, c));
                }
                if (instruction.ImplicitDefinition != null)
                    candidates.RemoveWhere(c => c.Register.Number == instruction.ImplicitDefinition.Value.Number && c.Register.Name == instruction.ImplicitDefinition.Value.Name);
            }
            if (candidates.Count == 0) break;
            var dead = copies.Where(p => candidates.Contains((LocalVariable)p.Instruction.Operands[0])).ToList();
            foreach (var (block, instruction) in dead)
            {
                var index = block.Instructions.IndexOf(instruction);
                // keep branch targets valid: a block's first instruction becomes a no-op instead of disappearing
                if (index == 0) { instruction.OpCode = OpCode.Nop; instruction.SetOperands(); }
                else block.Instructions.RemoveAt(index);
                removed++;
            }
            foreach (var local in candidates) method.Locals.Remove(local);
        }
        return removed;
    }
}
