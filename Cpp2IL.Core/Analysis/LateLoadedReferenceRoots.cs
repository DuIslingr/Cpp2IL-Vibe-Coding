using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-g1) A reference loaded from a place named only after the type fixpoint - an array element the late array passes
// recovered (EncountTools.GetMonohiroiItem: MonoHiroi[MonoHiroi.Length - 1], then its .Ratios and their Length) or a field a
// late class test exposed (SanpoPairEngi.DoAction: (model as ...).sanpoModel, then its PairModel and the pair's master) -
// leaves the offsets read through it unresolved ([v + 0x18], "Unmanaged memory load"). Such a local, defined once by that load,
// takes the element's / field's reference type and becomes a root for the late typed-element walk, which resolves the fields
// read through it and through the references those reads load in turn. Only offsets read through these roots change.
public static class LateLoadedReferenceRoots
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var definitions = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.ToList());
        var throughBases = graph.Instructions.SelectMany(i => i.Operands).OfType<MemoryOperand>()
            .Where(m => m is { Base: LocalVariable, Index: null }).Select(m => (LocalVariable)m.Base!).ToHashSet();
        var roots = new HashSet<LocalVariable>();
        foreach (var local in throughBases)
        {
            if (method.ParameterLocals.Contains(local) || local.IsThis || !definitions.TryGetValue(local, out var defs)
                || defs is not [{ OpCode: OpCode.Move, Operands: [_, var source] } load] || load.NativeReadSize is not (0 or 8)) continue;
            var loaded = source switch
            {
                ArrayAccess { Array.Type: SzArrayTypeAnalysisContext { ElementType: var element } } => element,
                FieldReference field => field.Field.FieldType,
                _ => null
            };
            if (loaded == null || loaded.IsValueType || loaded is SzArrayTypeAnalysisContext or PointerTypeAnalysisContext
                    or GenericInstanceTypeAnalysisContext or GenericParameterTypeAnalysisContext
                || loaded.HasAnyGenericParameters() || loaded.GenericParameters.Count > 0) continue;
            if (local.Type == null) local.Type = loaded;
            else if (!TrivialConstructorRecovery.SameType(local.Type, loaded)) continue;
            roots.Add(local);
        }
        if (roots.Count == 0) return 0;
        (method.LateTypedElements ??= []).UnionWith(roots);
        InductionArrayAccessRecovery.ResolveThroughTypedElements(method);
        // arrays those reads typed: their Length and elements (constant, or at a scaled index: Ratios[i])
        ArrayRecovery.RecoverLateConstantAccesses(method);
        if (ArrayRecovery.RecoverSplitAccesses(method)) DeadCodeEliminator.Run(method);
        return roots.Count;
    }
}
