using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-rejects r9) `str xzr, [x20]` with x20 = &this._yesnoResult: one zero store of exactly a struct field's size is that
// field set to default (`_yesnoResult = null` of a Nullable<BtlYesNo>). Field resolution typed the destination as the whole
// struct field and kept the integer 0 (verify: stores I4 into a V:Nullable`1 field). Only when the native store writes the
// struct's whole size (closed generic instances by their proven per-instantiation layout).
public static class WholeZeroStructStoreRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var count = 0;
        foreach (var store in graph.Instructions)
        {
            if (store is not { OpCode: OpCode.Move, Operands: [var target, Immediate { Value: 0 }] } || store.NativeWriteSize <= 0) continue;
            var type = target switch
            {
                FieldReference field => field.Field.FieldType,
                LocalVariable local => local.Type,
                _ => null
            };
            if (type is not { IsValueType: true, IsEnumType: false } || TypeSizes.IsScalarValueType(type) || type.HasAnyGenericParameters()) continue;
            long size = type is GenericInstanceTypeAnalysisContext
                ? ClosedGenericValueLayout.TryGet(type, 8) is { } layout ? layout.Size : -1
                : TypeSizes.UnboxedSize(type, 8);
            if (size <= 0 || store.NativeWriteSize != size) continue;
            store.SetOperand(1, new DefaultStructValue(type));
            count++;
        }
        return count;
    }
}
