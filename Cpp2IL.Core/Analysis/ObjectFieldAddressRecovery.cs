using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) `ref byte p = ref (id switch { HP => ref work.hp, ... })`: each arm adds a field offset to the object and the
// joined reference is dereferenced (ldobj) later. The arms stayed `object + 21` (verify: arithmetic on O and I4,
// BTL_POKEPARAM.doryoku_AddPower). When the sum is stored in a local already typed `ref T` and the object's type has exactly
// one instance field of type T at that offset, the arm is that field's address (ldflda).
public static class ObjectFieldAddressRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var count = 0;
        foreach (var instruction in graph.Instructions)
        {
            if (instruction is not { OpCode: OpCode.Add, Operands: [LocalVariable { Type: ByRefTypeAnalysisContext { ElementType: var element } } destination,
                    LocalVariable { Type: { IsValueType: false } objectType } owner, Immediate { Value: > 0 and <= int.MaxValue } offset] }
                || objectType is PointerTypeAnalysisContext or ByRefTypeAnalysisContext || objectType.HasAnyGenericParameters()) continue;
            var width = element.IsValueType ? (int)TypeSizes.UnboxedSize(element, 8) : 8;
            if (width <= 0 || NestedFieldAccess.FindAddress(objectType, owner, offset.Value, width, method) is not { } field
                || !TrivialConstructorRecovery.SameType(field.Field.FieldType, element)) continue;
            instruction.OpCode = OpCode.Move;
            instruction.SetOperands(destination, new AddressOf(field));
            count++;
        }
        return count;
    }
}
