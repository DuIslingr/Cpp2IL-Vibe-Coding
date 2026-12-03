using System;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) A narrower native access to the START of a struct stack slot
// (ldr s0,[sp,#v] after v[axis]=x; str w8,[sp,#v]) reads/writes its first field,
// not the whole value: `float f = vector3Slot` -> `f = slot.x`. Only with a
// recorded native width smaller than the struct, an exact-width leaf at offset 0
// and the same scalar type on the other side. Whole-width copies stay copies.
public static class PartialStructSlotRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var count = 0;
        // struct stack slots by frame offset (stack_-90 = -0x90), and the slots something writes
        var structs = graph.Instructions.SelectMany(i => i.Operands).OfType<LocalVariable>()
            .Where(l => l.Type is { IsValueType: true } t && !t.IsEnumType && !TypeSizes.IsScalarValueType(t) && !t.HasAnyGenericParameters()
                && Offset(l) is not null).Distinct().ToList();
        var written = graph.Instructions.Where(i => i.Destination is LocalVariable).Select(i => (LocalVariable)i.Destination!).ToHashSet();
        foreach (var instruction in graph.Instructions)
        {
            // the same, returned directly (the copy into X0 was coalesced: `return stack_-84`)
            if (instruction is { OpCode: OpCode.Return, Operands: [LocalVariable { Type: null } returned] } && !written.Contains(returned)
                && Offset(returned) is { } returnedOffset && method.ReturnType is { } returnType && returnType.FullName != "System.Void"
                && Interior(structs, returned, returnedOffset, returnType, 0, method) is { } returnedField)
            { instruction.SetOperand(0, returnedField); count++; continue; }
            if (instruction is not { OpCode: OpCode.Move, Operands: [var left, var right] }) continue;
            // (BDSP 2026-12-01) read: value = an interior slot of a struct slot that nothing writes on its own
            // (GetSaveTime: SYSTEMDATA in stack_-90 from get_SystemData, then `return` the GMTIME at stack_-84 = +0xC)
            if (left is LocalVariable { Type: { } wanted } && right is LocalVariable { Type: null } inner && !written.Contains(inner)
                && Offset(inner) is { } innerOffset && Interior(structs, inner, innerOffset, wanted, instruction.NativeReadSize, method) is { } interior)
            { instruction.SetOperand(1, interior); count++; continue; }
            // read: scalar = struct slot
            if (instruction.NativeReadSize > 0 && left is LocalVariable { Type: { } scalar } && right is LocalVariable slot
                && Leaf(slot, instruction.NativeReadSize, method) is { } read && SameScalar(read.Field.FieldType, scalar))
            { instruction.SetOperand(1, read); count++; continue; }
            // (gap-calls r9) the same into a still untyped register (`ldr s8, [sp, #m]` of a Matrix4x4 slot the split only now
            // gave its own type): the first field of exactly that width, and the register takes its type
            if (instruction.NativeReadSize > 0 && left is LocalVariable { Type: null } untypedScalar && !Offset(untypedScalar).HasValue
                && right is LocalVariable untypedSlot && Leaf(untypedSlot, instruction.NativeReadSize, method) is { } untypedRead
                && TypeSizes.IsScalarValueType(untypedRead.Field.FieldType))
            { instruction.SetOperand(1, untypedRead); untypedScalar.Type = untypedRead.Field.FieldType; count++; continue; }
            // (BDSP fork) read: a load as wide as the first field plus the padding after it (ldr x9 of an 8-byte half whose
            // first 2 bytes are GET_FUNC_TABLE_ELEM.itemno): the value is that field, whatever the register was typed as
            if (instruction.NativeReadSize > 0 && left is LocalVariable paddedTarget && right is LocalVariable paddedSlot
                && !Offset(paddedTarget).HasValue && PaddedLeaf(paddedSlot, instruction.NativeReadSize, method) is { } padded)
            {
                instruction.SetOperand(1, padded);
                paddedTarget.Type = padded.Field.FieldType;
                count++; continue;
            }
            // write: struct slot = scalar
            if (instruction.NativeWriteSize > 0 && left is LocalVariable target && right is LocalVariable { Type: { } stored }
                && Leaf(target, instruction.NativeWriteSize, method) is { } write && SameScalar(write.Field.FieldType, stored))
            { instruction.SetOperand(0, write); count++; }
        }
        return count;
    }

    private static FieldReference? Leaf(LocalVariable slot, int width, MethodAnalysisContext method)
    {
        if (slot.Type is not { IsValueType: true } type || type.IsEnumType || TypeSizes.IsScalarValueType(type)
            || type.HasAnyGenericParameters() || !slot.Register.Name.StartsWith("stack_")) return null;
        var size = type is GenericInstanceTypeAnalysisContext ? ClosedGenericValueLayout.TryGet(type, 8)?.Size ?? 0 : TypeSizes.UnboxedSize(type, 8);
        if (width >= size) return null;
        var leaf = NestedFieldAccess.Find(type, slot, 0, width, method);
        return leaf != null && TypeSizes.UnboxedSize(leaf.Field.FieldType, 8) == width ? leaf : null;
    }

    // the first field when it is a scalar narrower than `width` and only padding follows it within `width`
    private static FieldReference? PaddedLeaf(LocalVariable slot, int width, MethodAnalysisContext method)
    {
        if (slot.Type is not { IsValueType: true } type || type.IsEnumType || TypeSizes.IsScalarValueType(type)
            || type.HasAnyGenericParameters() || type is GenericInstanceTypeAnalysisContext || !slot.Register.Name.StartsWith("stack_")) return null;
        var size = TypeSizes.UnboxedSize(type, 8);
        if (width >= size) return null;
        foreach (var k in new[] { 4, 2, 1 })
        {
            if (k >= width || NestedFieldAccess.Find(type, slot, 0, k, method) is not { } leaf || leaf.Offset != 0 || leaf.Parent != null
                || TypeSizes.UnboxedSize(leaf.Field.FieldType, 8) != k || !TypeSizes.IsScalarValueType(leaf.Field.FieldType.IsEnumType ? leaf.Field.FieldType.EnumUnderlyingType! : leaf.Field.FieldType)) continue;
            // nothing else lives in [k, width)
            if (type.Fields.Any(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0 && f.Offset >= k && f.Offset < width)) return null;
            return leaf;
        }
        return null;
    }

    private static long? Offset(LocalVariable local)
        => local.Register.Name is { } name && name.StartsWith("stack_") && long.TryParse(name.AsSpan(6).TrimStart('-'),
            System.Globalization.NumberStyles.HexNumber, null, out var magnitude) ? (name[6] == '-' ? -magnitude : magnitude) : null;

    private static FieldReference? Interior(System.Collections.Generic.List<LocalVariable> structs, LocalVariable inner, long offset,
        TypeAnalysisContext wanted, int nativeWidth, MethodAnalysisContext method)
    {
        var width = wanted.IsValueType && !TypeSizes.IsScalarValueType(wanted) && !wanted.IsEnumType
            ? TypeSizes.UnboxedSize(wanted, 8) : nativeWidth;
        if (width <= 0) return null;
        FieldReference? found = null;
        foreach (var outer in structs)
        {
            if (ReferenceEquals(outer, inner) || Offset(outer) is not { } start) continue;
            var delta = offset - start;
            var size = TypeSizes.UnboxedSize(outer.Type!, 8);
            if (delta <= 0 || delta + width > size) continue;
            if (NestedFieldAccess.Find(outer.Type!, outer, delta, (int)width, method) is not { } field) continue;
            var fieldType = field.Field.FieldType;
            if (!(TrivialConstructorRecovery.SameType(fieldType, wanted) || SameScalar(fieldType, wanted))) continue;
            if (found != null) return null;   // two containing slots: not provable
            found = field;
        }
        return found;
    }

    private static bool SameScalar(TypeAnalysisContext field, TypeAnalysisContext other)
    {
        if (field.IsEnumType) field = field.EnumUnderlyingType!;
        if (other.IsEnumType) other = other.EnumUnderlyingType!;
        return TypeSizes.IsScalarValueType(field) && field.FullName == other.FullName;
    }
}
