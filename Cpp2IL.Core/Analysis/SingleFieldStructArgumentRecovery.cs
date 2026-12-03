using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-e2e) A struct with ONE instance field as wide as itself, passed by value, travels in one register as that field
// (`PlayerWork.RandomGroup = randomGroup` with _RANDOM_GROUP { RANDOM_SEED[] group }: x0 = the array), so the argument was
// lifted as the field's value - an array where a _RANDOM_GROUP is wanted (verify: O where V is wanted; InvalidProgramException
// at run time). When the callee's parameter at that position is such a struct and the argument is a local of exactly its
// field's type, the argument becomes a temp of the struct type with that field set: the same bits.
public static class SingleFieldStructArgumentRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        var count = 0;
        foreach (var block in graph.Blocks)
        foreach (var call in block.Instructions.ToArray())
        {
            if (call.OpCode is not (OpCode.Call or OpCode.CallVoid) || call.Operands.Count == 0 || call.Operands[0] is not MethodAnalysisContext callee) continue;
            var first = call.OpCode == OpCode.Call ? 2 : 1;
            for (var slot = first; slot < call.Operands.Count; slot++)
            {
                var ordinal = slot - first - (callee.IsStatic ? 0 : 1);
                if (ordinal < 0 || ordinal >= callee.Parameters.Count) continue;
                if (callee.Parameters[ordinal].ParameterType is not { IsValueType: true, IsEnumType: false } wanted
                    || TypeSizes.IsScalarValueType(wanted) || wanted.HasAnyGenericParameters() || wanted is GenericInstanceTypeAnalysisContext
                    || call.Operands[slot] is not LocalVariable { Type: { } given } argument
                    || TrivialConstructorRecovery.SameType(given, wanted)) continue;
                var fields = wanted.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0).ToList();
                if (fields is not [var only] || only.Offset != 0 || !TrivialConstructorRecovery.SameType(only.FieldType, given)
                    || (only.FieldType.IsValueType ? TypeSizes.UnboxedSize(only.FieldType, 8) : 8) != TypeSizes.UnboxedSize(wanted, 8)) continue;
                var name = "single_field_arg_" + nextIndex;
                var temp = new LocalVariable(name, new Register(null, name), wanted);
                method.Locals.Add(temp);
                var position = block.Instructions.IndexOf(call);
                block.Instructions.InsertRange(position, [
                    new Instruction(nextIndex++, OpCode.Move, temp, new DefaultStructValue(wanted)) { NativeAddress = call.NativeAddress },
                    new Instruction(nextIndex++, OpCode.Move, new FieldReference(only, temp, 0), argument) { NativeAddress = call.NativeAddress },
                ]);
                call.SetOperand(slot, temp);
                count++;
            }
        }
        return count;
    }
}
