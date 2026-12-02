using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) A field resolved after the type fixpoint leaves its loaded value untyped, and the IL generator stores an
// untyped local as `object` (verify: stores I4 into a O local). An untyped, non-parameter local whose ONLY definition is
// a plain load of a value-type field (ldfld of the exact field) takes that field's type. Reference-typed loads are left
// alone (object storage verifies; a narrower type could change later choices).
public static class LateFieldLoadTyping
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var count = 0;
        foreach (var group in graph.Instructions.Where(i => i.Destination is LocalVariable { Type: null })
                     .GroupBy(i => (LocalVariable)i.Destination!))
        {
            if (group.Count() != 1 || method.ParameterLocals.Contains(group.Key)) continue;
            if (group.Single() is not { OpCode: OpCode.Move, Operands: [_, FieldReference field] } load
                || field.Field.FieldType is not { IsValueType: true } type || type is GenericParameterTypeAnalysisContext
                || load.NativeReadSize != 0 && load.NativeReadSize != Utils.TypeSizes.UnboxedSize(type.IsEnumType ? type.EnumUnderlyingType! : type, 8)
                || graph.Instructions.Any(i => i.ImplicitDefinition is { } d && d.Number == group.Key.Register.Number && d.Name == group.Key.Register.Name))
                continue;
            group.Key.Type = type;
            count++;
        }
        return count;
    }
}
