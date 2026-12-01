using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) `obj.structField = default` / `= new S()` is a run of zero stores (str xzr, stp xzr, str q0 of a zero
// vector) over the field's bytes. Some line up with one inner field (resolved), the wide ones stay "Unmanaged memory
// store". A straight run of zero stores, with only register moves between them, whose bytes on one object cover a
// whole struct field exactly (and none of them sticks out of it) becomes one `obj.field = default(S)`.
public static class ZeroStructFieldRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var count = 0;
        foreach (var block in graph.Blocks)
        {
            var run = new List<(Instruction Store, LocalVariable Root, long Start, long Width)>();
            var others = new List<(Instruction Store, LocalVariable Root, long Start, long Width)>();
            void Flush()
            {
                foreach (var group in run.GroupBy(r => r.Root))
                {
                    // a zero store that overwrites an earlier non-zero store's bytes would vanish into the default: keep it
                    var safe = group.Where(z => !others.Any(o => ReferenceEquals(o.Root, z.Root)
                        && block.Instructions.IndexOf(o.Store) < block.Instructions.IndexOf(z.Store)
                        && o.Start < z.Start + z.Width && z.Start < o.Start + o.Width)).ToList();
                    count += Collapse(method, block, safe);
                }
                run.Clear(); others.Clear();
            }
            foreach (var instruction in block.Instructions.ToList())
            {
                if (ZeroStore(instruction) is { } store) { run.Add(store); continue; }
                // a value stored into a field of the same object inside the run (`_mvParam.tbl_id = id` among the zeroing):
                // it stays after the default; remembered so no later zero store over it is folded away
                if (run.Count > 0 && instruction is { OpCode: OpCode.Move, Operands: [FieldReference { RequiresReceiver: true } stored, LocalVariable or Immediate or FloatLiteral] }
                    && stored.Local.Type is { IsValueType: false } && (instruction.Operands[1] is not LocalVariable || true))
                {
                    long start = 0;
                    for (var level = stored; level != null; level = level.Parent) start += level.Offset;
                    var type = stored.Field.FieldType;
                    long width = instruction.NativeWriteSize > 0 ? instruction.NativeWriteSize : !type.IsValueType ? 8 : TypeSizes.UnboxedSize(type, 8);
                    if (width > 0) { others.Add((instruction, stored.Local, start, width)); continue; }
                }
                if (instruction.OpCode == OpCode.Nop
                    || instruction is { OpCode: OpCode.Move, Operands: [LocalVariable, Immediate or LocalVariable or FloatLiteral or DoubleLiteral] }) continue;
                Flush();
            }
            Flush();
        }
        if (count > 0) DeadCodeEliminator.Run(method);
        return count;
    }

    private static (Instruction, LocalVariable, long, long)? ZeroStore(Instruction instruction)
    {
        if (instruction is not { OpCode: OpCode.Move, Operands: [var target, var value] }
            || value is not (Immediate { Value: 0 } or FloatLiteral { Value: 0 } or DoubleLiteral { Value: 0 })) return null;
        switch (target)
        {
            case MemoryOperand { Base: LocalVariable { Type: { IsValueType: false } } root, Index: null, Scale: 0, Addend: > 0 } memory
                when instruction.NativeWriteSize is 1 or 2 or 4 or 8 or 16:
                return (instruction, root, memory.Addend, instruction.NativeWriteSize);
            case FieldReference field when field.RequiresReceiver && field.Local.Type is { IsValueType: false }:
            {
                long start = 0;
                for (var level = field; level != null; level = level.Parent) start += level.Offset;
                var type = field.Field.FieldType;
                long width = instruction.NativeWriteSize > 0 ? instruction.NativeWriteSize
                    : !type.IsValueType ? 8 : TypeSizes.UnboxedSize(type, 8);
                return width > 0 ? (instruction, field.Local, start, width) : null;
            }
            default:
                return null;
        }
    }

    private static int Collapse(MethodAnalysisContext method, Block block, List<(Instruction Store, LocalVariable Root, long Start, long Width)> stores)
    {
        if (stores.Count < 2) return 0;
        var root = stores[0].Root;
        var owner = root.Type!;
        if (owner is SzArrayTypeAnalysisContext || owner.HasAnyGenericParameters() || owner is GenericInstanceTypeAnalysisContext) return 0;
        var count = 0;
        for (var type = owner; type != null; type = type.BaseType)
        foreach (var field in type.Fields)
        {
            if (field.IsStatic || (field.Attributes & System.Reflection.FieldAttributes.Literal) != 0) continue;
            var fieldType = field.FieldType;
            if (!fieldType.IsValueType || fieldType.IsEnumType || TypeSizes.IsScalarValueType(fieldType)
                || fieldType.HasAnyGenericParameters() || fieldType is GenericInstanceTypeAnalysisContext) continue;
            long start = field.Offset, size = TypeSizes.UnboxedSize(fieldType, 8);
            if (size <= 0) continue;
            var inside = stores.Where(s => s.Start < start + size && s.Start + s.Width > start).ToList();
            if (inside.Count < 2 || inside.Any(s => s.Start < start || s.Start + s.Width > start + size)) continue;
            var covered = new bool[size];
            foreach (var s in inside)
                for (var b = s.Start; b < s.Start + s.Width; b++) covered[b - start] = true;
            if (covered.Any(c => !c)) continue;
            var first = inside.OrderBy(s => block.Instructions.IndexOf(s.Store)).First().Store;
            first.SetOperands(new FieldReference(field, root, (int)start), new DefaultStructValue(fieldType));
            first.NativeWriteSize = 0;
            foreach (var s in inside.Where(s => !ReferenceEquals(s.Store, first)))
            {
                s.Store.OpCode = OpCode.Nop;
                s.Store.SetOperands();
            }
            count++;
        }
        return count;
    }
}
