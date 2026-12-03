using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) A local typed by a USE (passed where `object` is expected) before its load resolved to a field keeps the use's
// type: `X20 = this.<>4__this` (EffectManager) typed System.Object, so [X20 + 0x58] never resolves to EffectManager's field.
// In SSA a local with exactly one definition, a copy of a field / local of a strictly more derived reference type, holds only
// that value: it takes the derived type (its object-typed uses accept it as an implicit upcast). Parameters stay as declared.
public static class SingleDefinitionTypeRefinement
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var defs = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .Where(g => g.Count() == 1).ToDictionary(g => g.Key, g => g.Single());
        var count = 0;
        // (BDSP fork) a call result typed by a later USE as a reference (the value left in X0 became the receiver of a callee
        // that ignores `this` - LTO dropped `mov x0, this`): it is what the call returns. StaleCallArgumentTrim then sees a
        // non-object receiver and restores the caller's `this`.
        foreach (var (local, d) in defs)
            if (d is { OpCode: OpCode.Call, Operands: [MethodAnalysisContext { ReturnType: { IsValueType: true } returned }, ..] }
                && local.Type is { IsValueType: false } wrong && wrong is not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext)
                && !returned.HasAnyGenericParameters() && !method.ParameterLocals.Contains(local))
            {
                local.Type = returned;
                count++;
            }
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var (local, d) in defs)
            {
                if (local.Type is not { IsValueType: false } current || method.ParameterLocals.Contains(local) || local.IsThis) continue;
                if (current is SzArrayTypeAnalysisContext or PointerTypeAnalysisContext or ByRefTypeAnalysisContext
                    or RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext
                    or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext) continue;
                TypeAnalysisContext? source = d switch
                {
                    { OpCode: OpCode.Move, Operands: [_, FieldReference f] } => f.Field.FieldType,
                    // (gap-typetail r5) an element of a typed array, as RunLate does - early, so the type fixpoint still resolves
                    // what is read through it (KairikiPushObject: e = entities[i] typed UnityEngine.Object by op_Equality; the
                    // e.EventParams.NearObject[j] chain needs the array recovery, which does not run late)
                    { OpCode: OpCode.Move, Operands: [_, ArrayAccess { Array.Type: SzArrayTypeAnalysisContext array }] } => array.ElementType,
                    { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, LocalVariable { Type: { } t }] } => t,
                    _ => null,
                };
                if (source is not { IsValueType: false } || source.IsInterface || source.HasAnyGenericParameters()
                    || source is SzArrayTypeAnalysisContext or PointerTypeAnalysisContext or ByRefTypeAnalysisContext
                        or RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext
                        or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext or GenericParameterTypeAnalysisContext
                    || TrivialConstructorRecovery.SameType(source, current) || !StrictlyDerives(source, current)) continue;
                local.Type = source;
                changed = true; count++;
            }
        }
        return count;
    }

    // (BDSP fork) the same refinement late, for what the early run could not see: an element load recovered after the
    // type fixpoint (`p = pokemons[i]` typed UnityEngine.Object by its op_Inequality use, then [p + 0xA8]). Only locals that
    // are still the base of an unresolved [p + offset] are refined (nothing else changes), and their offsets are resolved
    // against the derived type.
    public static int RunLate(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var bases = graph.Instructions.SelectMany(i => i.Operands).OfType<MemoryOperand>()
            .Select(m => m.Base).OfType<LocalVariable>().ToHashSet();
        // (gap-dispatch r11) and the object of a field ADDRESS still left as object + offset into a `ref T` local (the inlined
        // `this.GetComponentThis(ref _cachedTransform)` of a component typed by the call's Component parameter: BtlvSound /
        // CameraFilePlayable), which ObjectFieldAddressRecovery resolves against the refined type afterwards
        foreach (var i in graph.Instructions)
            if (i is { OpCode: OpCode.Add, Operands: [LocalVariable { Type: ByRefTypeAnalysisContext }, LocalVariable owner, Immediate { Value: > 0 }] })
                bases.Add(owner);
        if (bases.Count == 0) return 0;
        var defs = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .Where(g => g.Count() == 1).ToDictionary(g => g.Key, g => g.Single());
        var count = 0;
        // (gap-dispatch r11) a field-address owner with several definitions (phi copies of one object along two paths): every one
        // a copy of a local of one and the same strictly more derived type
        var allDefs = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.ToList());
        foreach (var i in graph.Instructions)
            if (i is { OpCode: OpCode.Add, Operands: [LocalVariable { Type: ByRefTypeAnalysisContext }, LocalVariable { Type: { IsValueType: false } wide } owner, Immediate { Value: > 0 }] }
                && !defs.ContainsKey(owner) && !method.ParameterLocals.Contains(owner) && !owner.IsThis
                && wide is not (SzArrayTypeAnalysisContext or PointerTypeAnalysisContext or ByRefTypeAnalysisContext or GenericParameterTypeAnalysisContext)
                && allDefs.TryGetValue(owner, out var ownerDefs) && ownerDefs.Count > 1
                && ownerDefs.All(od => od is { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, LocalVariable { Type: { IsValueType: false } }] })
                && ownerDefs.Select(od => ((LocalVariable)od.Operands[1]).Type!).ToList() is [var firstType, ..] sources
                && sources.All(t => TrivialConstructorRecovery.SameType(t, firstType)) && !firstType.IsInterface && !firstType.HasAnyGenericParameters()
                && firstType is not (SzArrayTypeAnalysisContext or PointerTypeAnalysisContext or ByRefTypeAnalysisContext or GenericParameterTypeAnalysisContext)
                && StrictlyDerives(firstType, wide)
                && !graph.Instructions.Any(x => x.ImplicitDefinition is { } r && r.Number == owner.Register.Number && r.Name == owner.Register.Name))
            {
                owner.Type = firstType;
                count++;
            }
        foreach (var local in bases)
        {
            if (!defs.TryGetValue(local, out var d) || local.Type is not { IsValueType: false } current
                || method.ParameterLocals.Contains(local) || local.IsThis
                || current is SzArrayTypeAnalysisContext or PointerTypeAnalysisContext or ByRefTypeAnalysisContext
                    or RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext
                    or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext
                || graph.Instructions.Any(i => i.ImplicitDefinition is { } r && r.Number == local.Register.Number && r.Name == local.Register.Name)) continue;
            TypeAnalysisContext? source = d switch
            {
                { OpCode: OpCode.Move, Operands: [_, FieldReference f] } => f.Field.FieldType,
                { OpCode: OpCode.Move, Operands: [_, ArrayAccess { Array.Type: SzArrayTypeAnalysisContext array }] } => array.ElementType,
                { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, LocalVariable { Type: { } t }] } => t,
                _ => null,
            };
            if (source is not { IsValueType: false } || source.IsInterface || source.HasAnyGenericParameters()
                || source is SzArrayTypeAnalysisContext or PointerTypeAnalysisContext or ByRefTypeAnalysisContext
                    or RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext
                    or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext or GenericParameterTypeAnalysisContext
                || TrivialConstructorRecovery.SameType(source, current) || !StrictlyDerives(source, current)) continue;
            local.Type = source;
            count++;
        }
        if (count > 0)
            // (BDSP 2026-12-02) a chain: a field loaded through a refined local types its value, which a further field load
            // reads through (iterator.<>8__2.CS$<>8__locals1.unloadLangId) - resolve again while loads gain types
            for (var round = 0; round < 4; round++)
            {
                MetadataResolver.ResolveFieldOffsets(method);
                if (LateFieldLoadTyping.Run(method) == 0) break;
            }
        return count;
    }

    private static bool StrictlyDerives(TypeAnalysisContext type, TypeAnalysisContext ancestor)
    {
        var seen = new HashSet<TypeAnalysisContext>();
        for (var current = type.BaseType; current != null && seen.Add(current) && seen.Count <= 64; current = current.BaseType)
            if (TrivialConstructorRecovery.SameType(current, ancestor) || current.FullName == ancestor.FullName) return true;
        return false;
    }
}
