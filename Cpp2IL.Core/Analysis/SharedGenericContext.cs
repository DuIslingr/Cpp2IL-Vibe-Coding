using System.Linq;
using Cpp2IL.Core.Model.Contexts;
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
}
