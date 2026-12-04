using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Follows the runtime generic context chain and maps to actual values.
/// </summary>
public static class RgctxResolver
{
    public static bool Run(MethodAnalysisContext method)
        => Run(method, RuntimeMetadataLayout.For(method));

    internal static bool Run(MethodAnalysisContext method, RuntimeMetadataLayout layout)
    {
        var is32Bit = method.AppContext.Binary.is32Bit;
        var klassOffset = layout.MethodClass;
        var rgctxOffset = layout.ClassRgctx;
        var methodRgctxOffset = layout.MethodRgctx;
        var pointerSize = is32Bit ? 4 : 8;

        var changed = false;

        // (gap-memory r21) a phi of the same method's MethodInfo on every way in (UIManager.GetPokemonAssetbundleName: inlined
        // Array.Empty<object>() in a tail shared by two arms, each loading methodof(Array.Empty<object>) itself) is that MethodInfo
        for (var grew = true; grew;)
        {
            grew = false;
            foreach (var phi in method.ControlFlowGraph!.Instructions)
            {
                if (phi is not { OpCode: OpCode.Phi } || phi.Operands.Count < 3 || phi.Operands[0] is not LocalVariable { Type: null } merged) continue;
                RuntimeMethodInfoAnalysisContext? common = null; var same = true;
                foreach (var input in phi.Operands.Skip(1))
                {
                    if (input is LocalVariable l && ReferenceEquals(l, merged)) continue;
                    if (input is not LocalVariable { Type: RuntimeMethodInfoAnalysisContext info }
                        || common != null && !SameMethod(common.RepresentedMethod, info.RepresentedMethod)) { same = false; break; }
                    common ??= info;
                }
                if (!same || common == null) continue;
                merged.Type = common;
                grew = changed = true;
            }
        }

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode != OpCode.Move || instruction.Operands.Count < 2)
                continue;

            if (instruction.Operands[0] is not LocalVariable destination)
                continue;

            if (instruction.Operands[1] is not MemoryOperand { Index: null, Scale: 0, Base: LocalVariable source } memory)
                continue;

            var resolved = source.Type switch
            {
                // MethodInfo::klass - the instance the method belongs to, which is what carries the RGCTX
                RuntimeMethodInfoAnalysisContext info when memory.Addend == klassOffset && info.RepresentedMethod.DeclaringType is { } declaring
                    => new RuntimeClassTypeAnalysisContext(declaring, declaring.DeclaringAssembly),
                
                RuntimeMethodInfoAnalysisContext { RepresentedMethod: { } owningMethod } when memory.Addend == methodRgctxOffset && HasMethodRgctx(owningMethod)
                    => new MethodRgctxTableTypeAnalysisContext(owningMethod, owningMethod.CustomAttributeAssembly),

                RuntimeClassTypeAnalysisContext { RepresentedType: var owner } when memory.Addend == rgctxOffset
                    => new RgctxTableTypeAnalysisContext(owner, owner.DeclaringAssembly),

                RgctxTableTypeAnalysisContext table when memory.Addend % pointerSize == 0
                    => GetOrResolveEntry(table.ResolvedEntries, (int)(memory.Addend / pointerSize), () => ResolveTypeEntry(table.OwnerType, (int)(memory.Addend / pointerSize))),

                MethodRgctxTableTypeAnalysisContext table when memory.Addend % pointerSize == 0
                    => GetOrResolveEntry(table.ResolvedEntries, (int)(memory.Addend / pointerSize), () => ResolveMethodEntry(table.OwnerMethod, (int)(memory.Addend / pointerSize))),

                _ => null,
            };

            if (resolved == null)
                continue;

            // Wrappers are not unique objects, so compare what they contain, not references
            if (!DescribesSameThing(destination.Type, resolved))
                destination.Type = resolved;

            // The address read is meaningless in managed, so replace it. (BDSP 2026-11-30) A class the same way a metadata usage
            // gives one: the local is the Il2CppClass<T> handle, the value plain T. The wrapper as the value made later typing wrap
            // it again (Il2CppClass<Il2CppClass<T>>), so the class-init / static-field recognizers never saw a class: inlined
            // Array.Empty<T>() and other generic statics stayed raw [klass+0x12E] loads.
            instruction.SetOperand(1, resolved is RuntimeClassTypeAnalysisContext runtimeClass ? runtimeClass.RepresentedType : resolved);
            changed = true;
        }

        return changed;
    }

    // one method instantiation: the same context, or the same generic method over the same type arguments
    private static bool SameMethod(MethodAnalysisContext a, MethodAnalysisContext b)
        => ReferenceEquals(a, b) || a is ConcreteGenericMethodAnalysisContext ca && b is ConcreteGenericMethodAnalysisContext cb
            && ReferenceEquals(ca.BaseMethodContext, cb.BaseMethodContext)
            && ca.TypeGenericParameters.Count == cb.TypeGenericParameters.Count && ca.MethodGenericParameters.Count == cb.MethodGenericParameters.Count
            && ca.TypeGenericParameters.Zip(cb.TypeGenericParameters).All(p => TrivialConstructorRecovery.SameType(p.First, p.Second))
            && ca.MethodGenericParameters.Zip(cb.MethodGenericParameters).All(p => TrivialConstructorRecovery.SameType(p.First, p.Second));

    private static bool DescribesSameThing(TypeAnalysisContext? existing, TypeAnalysisContext candidate) =>
        (existing, candidate) switch
        {
            (RuntimeClassTypeAnalysisContext a, RuntimeClassTypeAnalysisContext b) => ReferenceEquals(a.RepresentedType, b.RepresentedType),
            (RgctxTableTypeAnalysisContext a, RgctxTableTypeAnalysisContext b) => ReferenceEquals(a.OwnerType, b.OwnerType),
            (MethodRgctxTableTypeAnalysisContext a, MethodRgctxTableTypeAnalysisContext b) => ReferenceEquals(a.OwnerMethod, b.OwnerMethod),
            _ => ReferenceEquals(existing, candidate),
        };

    private static TypeAnalysisContext? GetOrResolveEntry(Dictionary<int, TypeAnalysisContext?> cache, int index, System.Func<TypeAnalysisContext?> resolve)
    {
        if (cache.TryGetValue(index, out var cached))
            return cached;

        return cache[index] = resolve();
    }

    // (gap-dispatch r3b) for RgctxCallTargetRecovery, before any local is typed
    internal static TypeAnalysisContext? ResolveTypeEntryFor(TypeAnalysisContext owner, int index) => ResolveTypeEntry(owner, index);
    internal static TypeAnalysisContext? ResolveMethodEntryFor(MethodAnalysisContext owner, int index) => ResolveMethodEntry(owner, index);

    private static TypeAnalysisContext? ResolveTypeEntry(TypeAnalysisContext instance, int index)
    {
        var definition = (instance as GenericInstanceTypeAnalysisContext)?.GenericType ?? instance;

        if (definition.Definition is not { } typeDefinition)
            return null;

        var typeArguments = TypeArgumentsForOwner(instance);

        return ResolveEntry(typeDefinition.RgctXs, index, typeArguments, [], instance.AppContext);
    }

    // Shared code on an open type still has real VAR parameters. An empty
    // substitution list makes every such entry fail inflation and cache null.
    // Concrete owners retain their actual arguments; never substitute object
    // or another guessed instantiation for the owner's own parameters.
    internal static IReadOnlyList<TypeAnalysisContext> TypeArgumentsForOwner(TypeAnalysisContext instance)
        => instance is GenericInstanceTypeAnalysisContext concrete ? concrete.GenericArguments : instance.GenericParameters;

    // Only a generic method (or one on a generic type) gets a per-method rgctx table
    private static bool HasMethodRgctx(MethodAnalysisContext method) => method switch
    {
        ConcreteGenericMethodAnalysisContext concrete => concrete.MethodGenericParameters.Count > 0,
        _ => method.GenericParameters.Count > 0 || method.DeclaringType?.GenericParameters.Count > 0,
    };

    private static TypeAnalysisContext? ResolveMethodEntry(MethodAnalysisContext owner, int index)
    {
        // an uninflated definition is shared generic code, so its own parameters stand in for the arguments
        if (owner is not ConcreteGenericMethodAnalysisContext concrete)
        {
            return owner.Definition is not { } ownDefinition
                ? null
                : ResolveEntry(ownDefinition.RgctXs, index, owner.DeclaringType?.GenericParameters ?? [], owner.GenericParameters, owner.AppContext);
        }

        if (concrete.IsPartialInstantiation || concrete.BaseMethodContext.Definition is not { } definition)
            return null;

        return ResolveEntry(definition.RgctXs, index, concrete.TypeGenericParameters, concrete.MethodGenericParameters, concrete.AppContext);
    }

    private static TypeAnalysisContext? ResolveEntry(Il2CppRGCTXDefinition[] entries, int index, IReadOnlyList<TypeAnalysisContext> typeArguments, IReadOnlyList<TypeAnalysisContext> methodArguments, ApplicationAnalysisContext appContext)
    {
        if (index < 0 || index >= entries.Length)
            return null;

        var entry = entries[index];

        // malformed/exotic metadata can make any of the lookups or inflations below throw, treat that as unresolvable
        try
        {
            switch (entry.type)
            {
                case Il2CppRGCTXDataType.IL2CPP_RGCTX_DATA_CLASS or Il2CppRGCTXDataType.IL2CPP_RGCTX_DATA_TYPE:
                {
                    var inflated = GenericInstantiation.Instantiate(appContext.ResolveIl2CppType(entry.Type), typeArguments, methodArguments);
                    return new RuntimeClassTypeAnalysisContext(inflated, inflated.DeclaringAssembly);
                }

                case Il2CppRGCTXDataType.IL2CPP_RGCTX_DATA_METHOD:
                {
                    var spec = entry.MethodSpec;

                    if (spec.MethodDefinition is not { } baseDefinition
                        || appContext.ResolveContextForMethod(baseDefinition) is not { DeclaringType: { } declaringType } baseContext)
                        return null;

                    var specTypeArguments = InflateAll(spec.GenericClassParams, typeArguments, methodArguments, appContext);
                    var specMethodArguments = InflateAll(spec.GenericMethodParams, typeArguments, methodArguments, appContext);

                    var inflatedMethod = specTypeArguments.Length == 0 && specMethodArguments.Length == 0
                        ? baseContext
                        : new ConcreteGenericMethodAnalysisContext(baseContext, specTypeArguments, specMethodArguments);

                    return new RuntimeMethodInfoAnalysisContext(inflatedMethod, declaringType.DeclaringAssembly);
                }

                default:
                    return null;
            }
        }
        catch
        {
            return null;
        }
    }

    private static TypeAnalysisContext[] InflateAll(Il2CppType[] types, IReadOnlyList<TypeAnalysisContext> typeArguments, IReadOnlyList<TypeAnalysisContext> methodArguments, ApplicationAnalysisContext appContext)
    {
        var result = new TypeAnalysisContext[types.Length];

        for (var i = 0; i < types.Length; i++)
        {
            result[i] = GenericInstantiation.Instantiate(appContext.ResolveIl2CppType(types[i]), typeArguments, methodArguments);
        }

        return result;
    }
}
