using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (BDSP 2026-11-30) A resolved direct call keeps the raw argument registers the native call site left in x0..x7 beyond the callee's
// own parameters (a static getter still "passing" x0). The IL emitter loads only the callee's parameters, but those stale operands
// kept their producers alive: the copy of an int call result into a local coalesced with `this` survived as `stloc` of an I4 into
// an object local (graft verify's largest group, 141 game-run methods). Trim each call to what the emitter will load, then let
// dead-code elimination drop what only fed the stale tail.
public static class StaleCallArgumentTrim
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } cfg) return 0;
        var trimmed = 0;
        LocalVariable? thisLocal = null;
        foreach (var i in cfg.Instructions)
        {
            if (i.OpCode is not (OpCode.Call or OpCode.CallVoid) || i.Operands.Count == 0
                || i.Operands[0] is not MethodAnalysisContext target || target.Parameters.Any(p => p.ParameterType?.Name == "__arglist"))
                continue;
            // the emitter's own layout: Call = [target, result, (this), params...], CallVoid = [target, (this), params...]
            var first = i.OpCode == OpCode.Call ? (target.IsStatic ? 2 : 3) : (target.IsStatic ? 1 : 2);
            // A receiver that cannot be an object at all (an int / enum / float left in x0): link-time optimisation dropped the
            // `mov x0, this` because the callee never reads it (FieldManager.GetMapBgmState calls the instance getter ZoneData,
            // which reads only statics, with the PeriodOfDay result still in x0). In C# the receiver is this caller's `this`.
            var thisIndex = first - 1;
            if (!target.IsStatic && !method.IsStatic && i.Operands.Count > thisIndex
                && i.Operands[thisIndex] is LocalVariable garbage && !garbage.IsThis && NeverAnObject(cfg, garbage)
                && target.DeclaringType is { IsValueType: false } owner && DerivesFrom(method.DeclaringType, owner))
            {
                thisLocal ??= method.ParameterLocals.FirstOrDefault(l => l.IsThis)
                    ?? new LocalVariable("this", new Register(null, "this"), method.DeclaringType) { IsThis = true };
                i.SetOperand(thisIndex, thisLocal);
                trimmed++;
            }
            var keep = first + target.Parameters.Count;
            if (i.Operands.Count <= keep) continue;
            i.SetOperands(i.Operands.Take(keep).ToList());
            trimmed++;
        }
        if (trimmed > 0) DeadCodeEliminator.Run(cfg);
        return trimmed;
    }

    // a value type itself, or (coalesced into a local typed by its use as a receiver) only ever assigned value-typed values
    private static bool NeverAnObject(Graphs.ISILControlFlowGraph cfg, LocalVariable local)
    {
        if (local.Type is { IsValueType: true }) return true;
        var defs = cfg.Instructions.Where(x => ReferenceEquals(x.Destination, local)).ToArray();
        return defs.Length > 0 && defs.All(d => d is { OpCode: OpCode.Move, Operands: [_, LocalVariable { Type: { IsValueType: true } } source] }
            && source.Type is not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext));
    }

    private static bool DerivesFrom(TypeAnalysisContext? type, TypeAnalysisContext owner)
    {
        for (var depth = 0; type != null && depth < 32; depth++, type = type.BaseType)
            if (TrivialConstructorRecovery.SameType(type, owner) || ReferenceEquals(type, owner)) return true;
        return false;
    }
}
