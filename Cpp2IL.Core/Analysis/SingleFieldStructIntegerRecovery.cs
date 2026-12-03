using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-dispatch r5) A struct whose only instance field is one integer filling all of it (BTL_ACTION_PARAM { long raw }) travels in
// one X register; IL2CPP's inlined setters build it there with integer work (orr x0, x8, #3; str x0, [x1]; ret) and the lifted
// result local, typed as the struct, receives integers (verify "stores I4 into a V:BTL_ACTION_PARAM local": BTL_CLIENT.
// buildActionParamFromAiResult). Such an integer definition of a struct-typed local writes the struct's field (the integer in a
// temporary of the field's type, then local.field = it); an integer READ of such a local reads the field. Whole-struct moves,
// loads, stores, arguments and returns of the local stay as they are. Nothing else: a struct of two fields, padding, a float.
public static class SingleFieldStructIntegerRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var changed = 0;
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        foreach (var block in graph.Blocks)
            for (var n = 0; n < block.Instructions.Count; n++)
            {
                var instruction = block.Instructions[n];
                // integer reads of the struct local: its field
                if (instruction.OpCode is OpCode.Add or OpCode.Subtract or OpCode.And or OpCode.Or or OpCode.Xor or OpCode.ShiftLeft
                        or OpCode.ShiftRight or OpCode.ShiftRightUnsigned or OpCode.CheckEqual or OpCode.CheckNotEqual)
                    for (var slot = instruction.Destination != null ? 1 : 0; slot < instruction.Operands.Count; slot++)
                        if (instruction.Operands[slot] is LocalVariable { Type: { } readType } read && Single(readType) is { } readField)
                        {
                            var temp = Temp(method, readField.FieldType, ref nextIndex);
                            block.Instructions.Insert(n++, new Instruction(nextIndex++, OpCode.Move, temp, new FieldReference(readField, read, (int)readField.Offset)));
                            instruction.SetOperand(slot, temp);
                            changed++;
                        }
                if (instruction.Destination is not LocalVariable { Type: { } type } destination || Single(type) is not { } field) continue;
                var integerDefinition = instruction.OpCode is OpCode.Add or OpCode.Subtract or OpCode.And or OpCode.Or or OpCode.Xor
                        or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned or OpCode.Multiply or OpCode.Not
                    || instruction is { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, Immediate] }
                    || instruction is { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, LocalVariable { Type: { } source }] } && Integral(source);
                if (!integerDefinition) continue;
                var value = Temp(method, field.FieldType, ref nextIndex);
                instruction.SetOperand(0, value);
                block.Instructions.Insert(++n, new Instruction(nextIndex++, OpCode.Move, new FieldReference(field, destination, (int)field.Offset), value));
                changed++;
            }
        return changed;
    }

    private static bool Integral(TypeAnalysisContext type)
        => (type.IsEnumType ? type.EnumUnderlyingType?.FullName : type.FullName) is "System.SByte" or "System.Byte" or "System.Int16"
            or "System.UInt16" or "System.Char" or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.Boolean";

    // the one instance field of an integral type that fills the whole (non-generic) struct
    private static FieldAnalysisContext? Single(TypeAnalysisContext type)
    {
        if (type is not { IsValueType: true, IsEnumType: false } || TypeSizes.IsScalarValueType(type) || type.HasAnyGenericParameters()
            || type is GenericInstanceTypeAnalysisContext) return null;
        var fields = type.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0).ToList();
        if (fields is not [var only] || only.Offset != 0 || !Integral(only.FieldType) || only.FieldType.IsEnumType) return null;
        var size = TypeSizes.UnboxedSize(type, 8);
        return size > 0 && size == TypeSizes.UnboxedSize(only.FieldType, 8) ? only : null;
    }

    private static LocalVariable Temp(MethodAnalysisContext method, TypeAnalysisContext type, ref int nextIndex)
    {
        var name = "single_field_" + nextIndex;
        var local = new LocalVariable(name, new Register(null, name), type);
        method.Locals.Add(local);
        return local;
    }
}
