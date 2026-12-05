using System;
using System.Linq;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Utils;

// (gap-battleui r4) An open generic method has no code of its own: its body is the code of the closed instantiations registered
// at its address (Mem.DelAry<T>(ref T[]) is DelAry<BtlvPos> / DelAry<Int32Enum>, folded). Within that code a value of the open
// T has the size T has there; when every such instantiation agrees, that is the size of T in the body (an element stride, a
// whole-T load or store) - the IL then names the access through T, which every instantiation runs correctly.
public static class ClosedGenericArgumentSize
{
    [ThreadStatic] public static MethodAnalysisContext? Current;

    public static long Of(MethodAnalysisContext? method, TypeAnalysisContext type)
    {
        if (method == null || type is not GenericParameterTypeAnalysisContext parameter || method is ConcreteGenericMethodAnalysisContext
            || method.UnderlyingPointer == 0 || method.AppContext.Binary.PointerSizeBytes != 8
            || !method.AppContext.MethodsByAddress.TryGetValue(method.UnderlyingPointer, out var aliases)) return 0;
        long agreed = 0;
        foreach (var alias in aliases.OfType<ConcreteGenericMethodAnalysisContext>().Distinct())
        {
            if (!ReferenceEquals(alias.BaseMethodContext, method)) continue;
            var arguments = parameter.Type == Il2CppTypeEnum.IL2CPP_TYPE_MVAR ? alias.MethodGenericParameters : alias.TypeGenericParameters;
            if (parameter.Index < 0 || parameter.Index >= arguments.Count) return 0;
            var argument = arguments[parameter.Index];
            if (argument.HasAnyGenericParameters()) return 0;
            long size = !argument.IsValueType ? 8
                : argument.IsEnumType ? TypeSizes.UnboxedSize(argument.EnumUnderlyingType ?? argument, 8)
                : argument is GenericInstanceTypeAnalysisContext ? ClosedGenericValueLayout.LayoutFields(argument, 8)?.Size ?? 0
                : TypeSizes.UnboxedSize(argument, 8);
            if (size <= 0 || agreed != 0 && agreed != size) return 0;
            agreed = size;
        }
        return agreed;
    }
}
