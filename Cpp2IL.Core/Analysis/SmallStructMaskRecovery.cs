using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) a small struct returned/passed in a W register is zero-extended natively before its next use:
// `and w0, w0, #0xffff` on a 2-byte PokeTypePair. A mask exactly as wide as the struct keeps every byte of it (the rest is
// register padding, no field): `d = s & mask` is the copy `d = s`. Only when the destination is untyped or the same struct.
public static class SmallStructMaskRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var count = 0;
        foreach (var and in graph.Instructions)
        {
            if (and is not { OpCode: OpCode.And, Operands: [LocalVariable destination, LocalVariable { Type: { } type } source, Immediate { Value: > 0 } mask] }
                || !type.IsValueType || type.IsEnumType || TypeSizes.IsScalarValueType(type)
                || type.HasAnyGenericParameters() || type is GenericInstanceTypeAnalysisContext) continue;
            var size = TypeSizes.UnboxedSize(type, 8);
            if (size is not (1 or 2 or 4) || mask.Value != (1L << (int)(8 * size)) - 1) continue;
            if (destination.Type != null && !TrivialConstructorRecovery.SameType(destination.Type, type)) continue;
            and.OpCode = OpCode.Move;
            and.SetOperands(destination, source);
            and.NativeArithmeticSize = 0;
            destination.Type ??= type;
            count++;
        }
        return count;
    }
}
