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
                && i.Operands[thisIndex] is LocalVariable garbage && !garbage.IsThis
                && target.DeclaringType is { IsValueType: false } owner && DerivesFrom(method.DeclaringType, owner)
                && (NeverAnObject(cfg, garbage, owner) || UnsetOnSomePath(method, cfg, garbage, target)))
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

    // a value type itself, or (coalesced into a local typed by its use as a receiver) only ever assigned value-typed values - or
    // (gap-classmeta) a class-init's type handle (`typeof(Math)` left in x0 by il2cpp_runtime_class_init: EvDataManager.CanContact2's
    // X0 phi of CheckRockClimbing's bool and Math's class), which as a System.Type is never an instance of a receiver type Type
    // does not derive from
    private static bool NeverAnObject(Graphs.ISILControlFlowGraph cfg, LocalVariable local, TypeAnalysisContext owner)
    {
        if (local.Type is { IsValueType: true }) return true;
        var defs = cfg.Instructions.Where(x => ReferenceEquals(x.Destination, local)).ToArray();
        var typeIsOwner = owner.FullName is "System.Object" or "System.Type" or "System.Reflection.MemberInfo" or "System.Reflection.TypeInfo";
        // (gap-classmeta) a class handle on some paths and the caller's own this on the others (SecretBaseController.OnUpdate ->
        // IsEnableInput: X0 still GameController's class after its class-init check): on the handle paths the callee never read x0
        // (else the native code would have set it), on the others it is this - in C# the receiver is this
        bool ClassHandle(Instruction d) => !typeIsOwner && (d is { OpCode: OpCode.Move, Operands: [_, TypeAnalysisContext] }
            || d is { OpCode: OpCode.Move, Operands: [_, LocalVariable { Type: RuntimeClassTypeAnalysisContext }] });
        bool ThisCopy(Instruction d) => d is { OpCode: OpCode.Move, Operands: [_, LocalVariable { IsThis: true }] }
            || d is { OpCode: OpCode.Move, Operands: [_, LocalVariable copy] } && !ReferenceEquals(copy, local)
               && cfg.Instructions.Where(x => ReferenceEquals(x.Destination, copy)).ToArray() is [{ OpCode: OpCode.Move, Operands: [_, LocalVariable { IsThis: true }] }];
        if (defs.Length > 0 && defs.Any(ClassHandle) && defs.All(d => ClassHandle(d) || ThisCopy(d))) return true;
        return defs.Length > 0 && defs.All(d => d is { OpCode: OpCode.Move, Operands: [_, LocalVariable { Type: { IsValueType: true } } source] }
                && source.Type is not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext)
            || ClassHandle(d));
    }

    // (gap-classmeta r6) a receiver that is this on some paths and never written on the others (SecretBaseController.OnUpdate ->
    // IsEnableInput: on one path x0 is what the write barrier the lifter dropped was handed, a local with no definition left) -
    // taken as this only when the callee natively never reads x0 (DeadArgumentDefaulting's entry walk), so no receiver can matter
    private static bool UnsetOnSomePath(MethodAnalysisContext method, Graphs.ISILControlFlowGraph cfg, LocalVariable local, MethodAnalysisContext target)
    {
        if (target.UnderlyingPointer == 0 || target.IsVirtual || method.AppContext.Binary is not LibCpp2IL.NintendoSwitch.NsoFile nso) return false;
        var defs = cfg.Instructions.Where(x => ReferenceEquals(x.Destination, local)).ToArray();
        bool Unset(LocalVariable l) => !l.IsThis && !method.ParameterLocals.Contains(l) && !cfg.Instructions.Any(x => ReferenceEquals(x.Destination, l));
        bool Garbage(Instruction d) => d is { OpCode: OpCode.Move, Operands: [_, TypeAnalysisContext] }
            || d is { OpCode: OpCode.Move, Operands: [_, LocalVariable { Type: RuntimeClassTypeAnalysisContext or RuntimeMethodInfoAnalysisContext }] }
            || d is { OpCode: OpCode.Move, Operands: [_, LocalVariable source] } && !ReferenceEquals(source, local) && Unset(source)
            // x0 after a call returning a value (FieldManager.GetNowBgmState: get_SystemData's struct went to the hidden buffer x8)
            || d is { OpCode: OpCode.Call, Operands: [MethodAnalysisContext { ReturnType: { IsValueType: true } }, ..] };
        bool ThisCopy(Instruction d) => d is { OpCode: OpCode.Move, Operands: [_, LocalVariable { IsThis: true }] }
            || d is { OpCode: OpCode.Move, Operands: [_, LocalVariable copy] } && !ReferenceEquals(copy, local)
               && cfg.Instructions.Where(x => ReferenceEquals(x.Destination, copy)).ToArray() is [{ OpCode: OpCode.Move, Operands: [_, LocalVariable { IsThis: true }] }];
        if (!(defs.Length == 0 ? Unset(local) : defs.Any(Garbage) && defs.All(d => Garbage(d) || ThisCopy(d)))) return false;
        return DeadArgumentDefaulting.DeadOnEntry(nso, method.AppContext, target.UnderlyingPointer, "X0");
    }

    private static bool DerivesFrom(TypeAnalysisContext? type, TypeAnalysisContext owner)
    {
        for (var depth = 0; type != null && depth < 32; depth++, type = type.BaseType)
            if (TrivialConstructorRecovery.SameType(type, owner) || ReferenceEquals(type, owner)) return true;
        return false;
    }
}
