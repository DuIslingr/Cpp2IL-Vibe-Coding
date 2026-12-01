using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) A struct whose ONLY storage is one 8-byte field (TimeSpan._ticks, DateTime.dateData, BTL_SICKCONT) is
// copied with one 8-byte store, which resolves to that field: `span._ticks = (long)otherSpan`. When the stored value has the
// struct's own type and the target is that sole field at offset 0, the store is the whole struct: `span = otherSpan`.
public static class WholeStructStoreRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var count = 0;
        foreach (var store in graph.Instructions)
        {
            if (store is not { OpCode: OpCode.Move, Operands: [FieldReference target, var value] }) continue;
            var valueType = value switch
            {
                LocalVariable { Type: { } t } => t,
                FieldReference f => f.Field.FieldType,
                _ => null,
            };
            var owner = target.Field.DeclaringType;
            if (valueType == null || owner == null || !owner.IsValueType || owner.IsEnumType
                || !TrivialConstructorRecovery.SameType(valueType, owner) || TrivialConstructorRecovery.SameType(target.Field.FieldType, owner)) continue;
            var instance = owner.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0).ToArray();
            if (instance is not [var only] || !ReferenceEquals(only, target.Field) || TypeSizes.UnboxedSize(owner, 8) != TypeSizes.UnboxedSize(only.FieldType, 8)) continue;
            if (target.Parent != null)
                store.SetOperand(0, target.Parent);
            else if (target.Local.Type is { } localType && TrivialConstructorRecovery.SameType(localType, owner))
                store.SetOperand(0, target.Local);
            else continue;
            count++;
        }
        return count;
    }
}
