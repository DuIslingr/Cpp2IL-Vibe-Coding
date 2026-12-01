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
}
