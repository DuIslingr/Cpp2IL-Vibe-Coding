using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-memory r21, battle start: BattlePlayerEntity.Initialize) clang copies a struct's PADDING bytes along with its fields when it
// splits a struct assignment into pieces (`TrainerSimpleParam = param`: memmove of the first 0x24 bytes, then trainerAge, the three
// bytes after it through a stack round trip `ldurh [x1, #0x25]; ldrb [x1, #0x27]` -> `sturh [x19, #0xed]; strb [x19, #0xef]`, the
// blink ints and the 4 tail bytes `ldr w25, [x1, #0x34]` -> [x19, #0xfc]). Padding holds no value a managed program can see, so a
// raw read whose bytes are all padding of its typed base, every use of which is a raw store of the same width whose bytes are all
// padding of a struct inside its typed base, is no copy at all: the read and its stores go. Anything else stays.
public static class PaddingCopyRemoval
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var defs = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.ToList());
        var count = 0;
        foreach (var load in graph.Instructions.ToList())
        {
            if (load is not { OpCode: OpCode.Move, NativeReadSize: > 0 and <= 8, Operands: [LocalVariable value, MemoryOperand { Base: LocalVariable source, Index: null } read] }
                || defs.GetValueOrDefault(value)?.Count != 1 || method.ParameterLocals.Contains(value)
                || !Padding(source.Type, read.Addend, load.NativeReadSize)) continue;
            var uses = graph.Instructions.Where(i => !ReferenceEquals(i, load) && i.Operands.Any(o => Mentions(o, value))).ToList();
            if (uses.Count == 0 || uses.Any(u => u is not { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable target, Index: null } write, LocalVariable stored] }
                    || !ReferenceEquals(stored, value) || u.NativeWriteSize != load.NativeReadSize || !Padding(target.Type, write.Addend, u.NativeWriteSize))) continue;
            foreach (var store in uses.Append(load))
            {
                store.OpCode = OpCode.Nop; store.SetOperands(); store.NativeReadSize = 0; store.NativeWriteSize = 0;
            }
            count++;
        }
        return count;
    }

    private static bool Mentions(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        MemoryOperand m => ReferenceEquals(m.Base, local) || ReferenceEquals(m.Index, local),
        FieldReference f => ReferenceEquals(f.Local, local),
        AddressOf a => Mentions(a.Target, local),
        ArrayAccess a => ReferenceEquals(a.Array, local) || Mentions(a.Index, local),
        _ => false,
    };

    // bytes [offset, offset + width) through a base of this type (a struct by value / ref / pointer: from its start; an object: from
    // its header) lie inside one non-scalar value-type field (or the struct itself) and touch none of its leaves
    private static bool Padding(TypeAnalysisContext? type, long offset, int width)
    {
        if (type is ByRefTypeAnalysisContext { ElementType: { } byRef }) type = byRef;
        else if (type is PointerTypeAnalysisContext { ElementType: { } pointee }) type = pointee;
        if (type == null || offset < 0 || width <= 0 || type.HasAnyGenericParameters()) return false;
        if (type.IsValueType)
        {
            if (type.IsEnumType || TypeSizes.IsScalarValueType(type)) return false;
            var size = TypeSizes.UnboxedSize(type, 8);
            return offset + width <= size && ConstantStoreLaneRecovery.LeafRanges(type) is { Count: > 0 } leaves
                && !leaves.Any(l => l.Offset < offset + width && offset < l.Offset + l.Size);
        }
        // an object: the struct field holding the bytes
        for (var owner = type; owner != null; owner = owner.BaseType)
            foreach (var field in owner.Fields)
            {
                if (field.IsStatic || (field.Attributes & System.Reflection.FieldAttributes.Literal) != 0 || field.Offset < 0) continue;
                var fieldType = field.FieldType;
                if (!fieldType.IsValueType || fieldType.IsEnumType || TypeSizes.IsScalarValueType(fieldType) || fieldType is GenericInstanceTypeAnalysisContext) continue;
                var size = TypeSizes.UnboxedSize(fieldType, 8);
                if (offset >= field.Offset && offset + width <= field.Offset + size) return Padding(fieldType, offset - field.Offset, width);
            }
        return false;
    }
}
