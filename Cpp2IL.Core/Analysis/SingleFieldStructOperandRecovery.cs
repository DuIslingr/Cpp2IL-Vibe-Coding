using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) A struct with exactly one scalar instance field travels in a register as that field (PokeTypePair { ushort value }
// in w0): native integer work on it (`and w0, w0, #0x1f`) lifts as arithmetic on the struct-typed value - invalid CIL that
// crashed the JIT. As an operand of integer arithmetic, a comparison or a numeric conversion it is its field: tmp = s.value.
public static class SingleFieldStructOperandRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        var count = 0;
        foreach (var block in graph.Blocks)
        foreach (var instruction in block.Instructions.ToArray())
        {
            if (instruction is { OpCode: OpCode.Move, Operands: [var target, var source] })
            {
                // (BDSP fork) the other way round: an 8-byte copy at offset 0 of a single-field struct is the struct AND its field;
                // metadata resolution chose the field (pSickCont.raw = MakeNull(); desc.sickCont = sickCont.raw) where the other
                // side is the whole struct (BTL_SICKCONT { long raw }): copy the struct
                if (Whole(source, TypeOf(target)) is { } wholeSource) { instruction.SetOperand(1, wholeSource); count++; }
                else if (Whole(target, TypeOf(source)) is { } wholeTarget) { instruction.SetOperand(0, wholeTarget); count++; }
                continue;
            }
            if (instruction.OpCode is not (OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.And or OpCode.Or or OpCode.Xor
                    or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned or OpCode.Not
                    or OpCode.CheckEqual or OpCode.CheckNotEqual or OpCode.CheckLess or OpCode.CheckGreater
                    or OpCode.CheckLessOrEqual or OpCode.CheckGreaterOrEqual or OpCode.NumericConvert)) continue;
            var first = instruction.OpCode == OpCode.NumericConvert ? 3 : 1;
            for (var slot = first; slot < instruction.Operands.Count; slot++)
            {
                if (instruction.Operands[slot] is not LocalVariable { Type: { IsValueType: true, IsEnumType: false } type } value
                    || TypeSizes.IsScalarValueType(type) || type.HasAnyGenericParameters() || type is GenericInstanceTypeAnalysisContext) continue;
                var fields = type.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0).ToList();
                if (fields is not [var only]) continue;
                var fieldType = only.FieldType.IsEnumType ? only.FieldType.EnumUnderlyingType : only.FieldType;
                if (fieldType == null || !TypeSizes.IsScalarValueType(fieldType) || fieldType.FullName is "System.Single" or "System.Double") continue;
                var name = "struct_field_" + nextIndex;
                var read = new LocalVariable(name, new Register(null, name), fieldType);
                method.Locals.Add(read);
                block.Instructions.Insert(block.Instructions.IndexOf(instruction),
                    new Instruction(nextIndex++, OpCode.Move, read, new FieldReference(only, value, only.Offset)));
                instruction.SetOperand(slot, read);
                if (instruction.OpCode == OpCode.NumericConvert && slot == 3) instruction.SetOperand(2, fieldType);
                count++;
            }
        }
        return count;
    }

    private static TypeAnalysisContext? TypeOf(IOperand operand) => operand switch
    {
        LocalVariable local => local.Type,
        FieldReference field => field.Field.FieldType,
        _ => null,
    };

    // `struct.onlyField` read or written where a whole `struct` is wanted: the struct storage itself (its parent field, the
    // struct-typed local, or the referent of a ref to it)
    private static IOperand? Whole(IOperand operand, TypeAnalysisContext? wanted)
    {
        if (wanted is not { IsValueType: true, IsEnumType: false } || TypeSizes.IsScalarValueType(wanted)
            || operand is not FieldReference { Offset: 0 } field || field.Field.IsStatic
            || field.Field.DeclaringType is not { } owner || !TrivialConstructorRecovery.SameType(owner, wanted)
            || owner.HasAnyGenericParameters() || owner is GenericInstanceTypeAnalysisContext
            || owner.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0).ToList() is not [var only]
            || !ReferenceEquals(only, field.Field) || only.FieldType.IsValueType && !TypeSizes.IsScalarValueType(only.FieldType.IsEnumType ? only.FieldType.EnumUnderlyingType ?? only.FieldType : only.FieldType)) return null;
        if (field.Parent is { } parent) return TrivialConstructorRecovery.SameType(parent.Field.FieldType, owner) ? parent : null;
        return field.Local.Type switch
        {
            { } t when TrivialConstructorRecovery.SameType(t, owner) => field.Local,
            ByRefTypeAnalysisContext { ElementType: { } referent } when TrivialConstructorRecovery.SameType(referent, owner) => new MemoryOperand(field.Local),
            _ => null,
        };
    }
}
