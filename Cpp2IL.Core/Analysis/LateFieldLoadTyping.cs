using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) A field resolved after the type fixpoint leaves its loaded value untyped, and the IL generator stores an
// untyped local as `object` (verify: stores I4 into a O local; a reference compared with 0 is `O == I4`). An untyped,
// non-parameter local whose ONLY definition is a load of a field of exactly the field's width (a reference: 8 bytes)
// takes that field's type. It runs only right after a late field resolution.
public static class LateFieldLoadTyping
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var count = 0;
        // (gap-memory r18) a load through a local that is only ever the constant null - the `as` cast's fail edge, `(asset as
        // AdventureNoteData).Data` reading [null + 0x18] (DataManager.<>c.<Load>b__34_0) - throws NullReferenceException before
        // it assigns anything (a later pass makes it that throw): it is no definition of a value
        var nullLocals = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .Where(g => g.Count() == 1 && g.Single() is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 }] }
                && !method.ParameterLocals.Contains(g.Key) && !g.Key.IsThis)
            .Select(g => g.Key).ToHashSet();
        bool NullDeref(Instruction i) => i is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: LocalVariable nullBase }] }
            && nullLocals.Contains(nullBase);
        foreach (var all in graph.Instructions.Where(i => i.Destination is LocalVariable { Type: null })
                     .GroupBy(i => (LocalVariable)i.Destination!))
        {
            var group = all.Where(i => !NullDeref(i)).ToList();
            if (group.Count != 1 || method.ParameterLocals.Contains(all.Key)) continue;
            if (group.Single() is not { OpCode: OpCode.Move, Operands: [_, FieldReference field] } load
                || field.Field.FieldType is not { } type || type is GenericParameterTypeAnalysisContext || type.HasAnyGenericParameters()
                || load.NativeReadSize != 0 && load.NativeReadSize != (type.IsValueType ? Utils.TypeSizes.UnboxedSize(type.IsEnumType ? type.EnumUnderlyingType! : type, 8) : 8)
                || graph.Instructions.Any(i => i.ImplicitDefinition is { } d && d.Number == all.Key.Register.Number && d.Name == all.Key.Register.Name))
                continue;
            all.Key.Type = type;
            count++;
        }
        return count;
    }
}
