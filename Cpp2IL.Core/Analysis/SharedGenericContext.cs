using System.Linq;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Analysis;

// (gap-dispatch r3) The native body of a generic definition is one instantiation's code (the first generic-method-table entry);
// when that address is IL2CPP's shared (__Canon) code, every instantiation registered at it has a reference type for each shared
// parameter. A parameter of the method's own context that is a reference type in EVERY instantiation at its address is a pointer
// in the body: passed and returned in X registers, null as default - so a call through the RGCTX MethodInfo that takes or
// returns that T has the plain word ABI (List<T>.get_Item(i) -> X0, Action<T>.Invoke(item) in X1). Anything else: not proven.
internal static class SharedGenericContext
{
    internal static bool IsReferenceShared(MethodAnalysisContext method, TypeAnalysisContext? type)
    {
        if (type is not GenericParameterTypeAnalysisContext parameter || method is ConcreteGenericMethodAnalysisContext
            || method.UnderlyingPointer == 0) return false;
        var isMethodParameter = parameter.Type == Il2CppTypeEnum.IL2CPP_TYPE_MVAR;
        if (isMethodParameter ? !ReferenceEquals(parameter.Owner, method) : !ReferenceEquals(parameter.Owner, method.DeclaringType)) return false;
        if (!method.AppContext.MethodsByAddress.TryGetValue(method.UnderlyingPointer, out var atAddress)) return false;
        var instances = atAddress.OfType<ConcreteGenericMethodAnalysisContext>().Where(c => ReferenceEquals(c.BaseMethodContext, method)).ToList();
        if (instances.Count == 0) return false;
        foreach (var instance in instances)
        {
            var arguments = isMethodParameter ? instance.MethodGenericParameters : instance.TypeGenericParameters;
            if (parameter.Index < 0 || parameter.Index >= arguments.Count) return false;
            var argument = arguments[parameter.Index];
            if (argument.IsValueType || argument is GenericParameterTypeAnalysisContext || argument.IsEnumType) return false;
        }
        return true;
    }

    // (gap-misc r2) the reverse: the body at the method's address is a VALUE-type instantiation's code (LoadBytes<SaveData>), the
    // parameter one and the same non-nullable, non-enum value type in every instantiation registered there - that type (its size,
    // its ABI) is what the code was compiled for. Anything else (no instance, a reference, two types, an open argument): null.
    internal static TypeAnalysisContext? ValueBinding(MethodAnalysisContext method, TypeAnalysisContext? type)
    {
        if (type is not GenericParameterTypeAnalysisContext parameter || method is ConcreteGenericMethodAnalysisContext
            || method.UnderlyingPointer == 0) return null;
        var isMethodParameter = parameter.Type == Il2CppTypeEnum.IL2CPP_TYPE_MVAR;
        if (isMethodParameter ? !ReferenceEquals(parameter.Owner, method) : !ReferenceEquals(parameter.Owner, method.DeclaringType)) return null;
        if (!method.AppContext.MethodsByAddress.TryGetValue(method.UnderlyingPointer, out var atAddress)) return null;
        var instances = atAddress.OfType<ConcreteGenericMethodAnalysisContext>().Where(c => ReferenceEquals(c.BaseMethodContext, method)).ToList();
        if (instances.Count == 0) return null;
        TypeAnalysisContext? bound = null;
        foreach (var instance in instances)
        {
            var arguments = isMethodParameter ? instance.MethodGenericParameters : instance.TypeGenericParameters;
            if (parameter.Index < 0 || parameter.Index >= arguments.Count) return null;
            var argument = arguments[parameter.Index];
            if (!argument.IsValueType || argument.IsEnumType || argument is GenericParameterTypeAnalysisContext || argument.HasAnyGenericParameters()
                || argument is GenericInstanceTypeAnalysisContext { GenericType.FullName: "System.Nullable`1" }) return null;
            if (bound != null && !Cpp2IL.Core.Analysis.TrivialConstructorRecovery.SameType(bound, argument)) return null;
            bound = argument;
        }
        return bound;
    }
}
