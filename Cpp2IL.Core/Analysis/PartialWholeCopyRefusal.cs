using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) A native load or store narrower than the struct it names is a piece of it, never the whole value: `ldr x8,
// [sp, #0x70]; str x8, [sp]` reads the first 8 bytes of a SYSTEMDATA in stack_-90 and writes them to the base slot of another,
// but the slots are named after the structs, so it was lifted as the whole copy `copy = data` - silently dropping the other
// bytes' changes. Copies that recovery proved (WholeStackValueCopyRecovery, ArgumentAggregateAssembly, ...) carry no native
// width; one whose first field has exactly that width is PartialStructSlotRecovery's (`f = slot.x`). Any other still live
// in SSA after dead-code elimination is refused (the body stays unrecovered) instead of being a wrong copy.
public static class PartialWholeCopyRefusal
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var count = 0;
        foreach (var block in graph.Blocks)
        for (var index = 0; index < block.Instructions.Count; index++)
        {
            var instruction = block.Instructions[index];
            if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable to, LocalVariable from] }) continue;
            int width;
            LocalVariable named;
            if (instruction.NativeWriteSize > 0) { width = instruction.NativeWriteSize; named = to; }
            else if (instruction.NativeReadSize > 0) { width = instruction.NativeReadSize; named = from; }
            else continue;
            if (named.Type is not { IsValueType: true } type || type.IsEnumType || TypeSizes.IsScalarValueType(type)
                || type.HasAnyGenericParameters() || type is GenericInstanceTypeAnalysisContext) continue;
            var size = TypeSizes.UnboxedSize(type, 8);
            if (size <= width) continue;
            // a narrower access to the start that is exactly the first field: PartialStructSlotRecovery turns it into that field
            if (NestedFieldAccess.Find(type, named, 0, width, method) is { } first && first.Offset == 0
                && (first.Field.FieldType.IsValueType ? TypeSizes.UnboxedSize(first.Field.FieldType, 8) == width : width == 8)) continue;
            // a piece written into a local that is written whole again before anything reads it is dead (an address-taken
            // stack local is not renamed in SSA, so dead-code elimination keeps it): drop it
            if (ReferenceEquals(named, to) && OverwrittenBeforeRead(block, index, to))
            {
                instruction.OpCode = OpCode.Nop; instruction.SetOperands(); instruction.NativeReadSize = instruction.NativeWriteSize = 0;
                continue;
            }
            instruction.OpCode = OpCode.NotImplemented;
            instruction.SetOperands(new StringLiteral($"Partial struct copy taken for the whole value ({width} of {size} bytes of {type.Name})"));
            count++;
        }
        return count;
    }

    private static bool OverwrittenBeforeRead(Cpp2IL.Core.Graphs.Block block, int index, LocalVariable local)
    {
        for (var k = index + 1; k < block.Instructions.Count; k++)
        {
            var next = block.Instructions[k];
            // (in SSA the slot's versions are separate locals: compare the storage, not the version)
            var reads = next.Operands.Select((o, n) => (o, n)).Any(p => (p.n > 0 || !next.IsAssignment) && Mentions(p.o, local));
            if (reads) return false;
            if (next is { OpCode: OpCode.Move, NativeWriteSize: 0 } && next.Destination is LocalVariable whole && whole.Register.Name == local.Register.Name) return true;
        }
        return false;
    }

    private static bool Mentions(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => l.Register.Name == local.Register.Name,
        AddressOf { Target: var t } => Mentions(t, local),
        FieldReference f => f.Local.Register.Name == local.Register.Name || f.Parent != null && Mentions(f.Parent, local),
        MemoryOperand m => m.Base != null && Mentions(m.Base, local) || m.Index != null && Mentions(m.Index, local),
        _ => false
    };
}
