using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Analysis;

/// <summary>Recover dispatch through MethodInfo.methodPointer, not an arbitrary callback.</summary>
public static class MethodInfoTailRecovery
{
    public static bool Run(MethodAnalysisContext method)
    {
        var app = method.AppContext;
        if (!RuntimeMetadataLayout.IsVerifiedProfile(app.UnityVersion)
            || app.Binary.PointerSizeBytes != 8 || app.InstructionSet is not NewArmV8InstructionSet)
            return false;
        return Recover(method);
    }

    internal static bool Recover(MethodAnalysisContext method)
    {
        var graph = method.ControlFlowGraph!;
        var definitions = graph.Instructions.Where(i => i.OpCode == OpCode.Move && i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!).Where(g => g.Count() == 1)
            .ToDictionary(g => g.Key, g => g.Single());
        var resolver = method.AppContext.InstructionSet.CallingConventionResolver;
        if (resolver is not Arm64CallingConventionResolver) return false;
        var phis = graph.Instructions.Where(i => i.OpCode == OpCode.Phi && i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!).Where(g => g.Count() == 1).ToDictionary(g => g.Key, g => g.Single());
        var changed = false;
        // opt-in diagnostics (CPP2IL_TRACE_RGCTX_RVAS): why a MethodInfo-pointer call stays indirect
        var traceRgctx = System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_RGCTX_RVAS")?.Split(',')
            .Any(r => string.Equals(r.Trim(), method.UnderlyingPointer.ToString("X"), System.StringComparison.OrdinalIgnoreCase)) == true;
        void Trace(Instruction at, string gate) { if (traceRgctx) System.Console.Error.WriteLine($"RGCTX {method.FullName} index={at.Index} gate={gate}: {at}"); }
        foreach (var block in graph.Blocks)
        {
          foreach (var jump in block.Instructions.ToArray())
          {
            var tail = jump.OpCode == OpCode.IndirectJump;
            if (jump.OpCode is not (OpCode.IndirectJump or OpCode.IndirectCall) || jump.Operands.Count != 18
                || tail && !ReferenceEquals(jump, block.Instructions.Last()))
                continue; // target, stale return register, X0-X7, V0-V7
            var pointer = jump.Operands[0];
            if (pointer is LocalVariable local && definitions.TryGetValue(local, out var load))
            {
                // Require a local, preceding SSA definition, not a load from an unrelated branch.
                // (gap-dispatch r3) in SSA the single definition dominates every use: the methodPointer load may sit in an earlier
                // block (hoisted above a class-init check or out of a loop: PlayerPrefsProvider<T>.Save loads get_instance's
                // pointer before the init branch); in the same block it must come first
                if (block.Instructions.Contains(load) && block.Instructions.IndexOf(load) >= block.Instructions.IndexOf(jump)
                    || !graph.Blocks.Any(b => b.Instructions.Contains(load)))
                { Trace(jump, "load-not-before-in-block"); continue; }
                pointer = load.Operands[1];
            }
            // (gap-dispatch r3) a phi of methodPointer loads of the same method (the class-init path reloads it:
            // PlayerPrefsProvider<T>.Save / Load): that method
            else if (pointer is LocalVariable merged && phis.TryGetValue(merged, out var phi)
                     && PhiPointerLoad(phi, definitions, phis) is { } mergedLoad)
                pointer = mergedLoad;
            if (pointer is not MemoryOperand { Addend: 0, Index: null, Scale: 0 } memory
                || Info(memory.Base) is not { RepresentedMethod: { } target } info)
            {
                if (traceRgctx && pointer is MemoryOperand { Base: LocalVariable mb } && definitions.TryGetValue(mb, out var mdef)) Trace(jump, "not-methodinfo-pointer " + pointer + " def " + mdef);
                else Trace(jump, "not-methodinfo-pointer " + pointer);
                continue;
            }
            // Exact return identity makes the tail result ABI identical, including open T.
            // Never invent a conversion, discarded return value, or hidden-buffer remapping.
            // (gap-calls r2) a void method tail-calling a value-returning one (CacheList<T>.Remove(item) => _caches.Remove(item)):
            // the callee's register result goes to a caller that expects none - the call, its result dropped, then return
            var discardedTail = tail && method.IsVoid && !target.IsVoid;
            if (tail && !discardedTail && !TrivialConstructorRecovery.SameType(method.ReturnType, target.ReturnType) || resolver.ReturnsViaHiddenBuffer(target)
                || target.Parameters.Any(p => p.ParameterType is GenericParameterTypeAnalysisContext && !PassThroughGeneric(p)
                    && !SharedGenericContext.IsReferenceShared(method, p.ParameterType)
                    || p.ParameterType.IsValueType && !BaseCallingConventionResolver.IsFloatingPoint(p.ParameterType)
                    && !IsSupportedWordValue(p.ParameterType)))
            { Trace(jump, "signature " + target.FullName); continue; }
            // Unknown indirect calls define X0 only in upstream ISIL. A float,
            // HFA, aggregate or open-T result requires SSA repair of the actual
            // return register, not a rename of that X0 local.
            var oldResult = jump.Destination as LocalVariable;
            if (!tail && (!target.IsVoid && (target.ReturnType is GenericParameterTypeAnalysisContext genericReturn && !HasReferenceOnlyConstraint(genericReturn)
                    && !SharedGenericContext.IsReferenceShared(method, genericReturn)
                    || resolver.ReturnRegister(target).Name != "X0"
                    || target.ReturnType.IsValueType && !IsSupportedWordValue(target.ReturnType)
                    || oldResult?.Register.Name != "X0")
                || target.IsVoid && oldResult != null && graph.Instructions.Any(i => i.Sources.Contains(oldResult))))
            { Trace(jump, "result " + target.FullName); continue; }
            var slots = resolver.ResolveForManaged(target);
            var args = new List<IOperand>();
            var valid = true;
            foreach (var slot in slots)
            {
                if (slot is not Register register || register.Name.Length != 2
                    || register.Name[1] < '0' || register.Name[1] > '7'
                    || register.Name[0] is not ('X' or 'V')) { valid = false; break; }
                var operand = jump.Operands[2 + register.Name[1] - '0' + (register.Name[0] == 'V' ? 8 : 0)];
                // Folding may replace a physical argument by its constant/MethodInfo.
                // Copy propagation changes a value's register identity, not
                // its argument slot. Permit that only when the lifter proved
                // the raw ordered snapshot and all structural edits retained it.
                if (operand is LocalVariable lv && (lv.Register.Name == register.Name
                        || jump.HasArm64IndirectArgumentSnapshot)
                    || register.Name[0] == 'X' && operand is Immediate
                    || register.Name[0] == 'V' && operand is FloatLiteral or DoubleLiteral
                    || Info(operand) is { } hidden && SameMethod(hidden.RepresentedMethod, target))
                    args.Add(operand);
                else { valid = false; Trace(jump, "argument-slot " + register.Name + " " + operand); break; }
            }
            // (gap-calls) an open-T parameter is taken only when the caller passes its OWN parameter of that very type in that
            // very register (VectorHash<TKey,..>.DeleteVector(key) => _elements.Remove(key)): the value is whatever the caller
            // received, so the call is exact for every instantiation, whatever T's ABI
            if (valid)
                foreach (var parameter in target.Parameters)
                {
                    if (parameter.ParameterType is not GenericParameterTypeAnalysisContext) continue;
                    var at = parameter.ParameterIndex + (target.IsStatic ? 0 : 1);
                    if (at >= args.Count || args[at] is not LocalVariable passed
                        || slots[at] is not Register { Name: var slotName } || passed.Register.Name != slotName)
                    { valid = false; break; }
                    // (gap-dispatch r3) a T that is a reference in every instantiation sharing this body: the register is that
                    // pointer, whatever produced it (a get_Item result passed to Action<T>.Invoke / List<T>.Remove)
                    if (SharedGenericContext.IsReferenceShared(method, parameter.ParameterType)) continue;
                    // through register copies (first -> x21 across the base constructor call -> x1)
                    var origin = passed;
                    for (var hop = 0; hop < 8 && !method.ParameterLocals.Contains(origin)
                         && definitions.TryGetValue(origin, out var copy) && copy.Operands is [_, LocalVariable source]; hop++)
                        origin = source;
                    if (!method.ParameterLocals.Contains(origin) || origin.Type == null
                        || !TrivialConstructorRecovery.SameType(origin.Type, parameter.ParameterType))
                    { valid = false; Trace(jump, "open-T-argument " + passed); break; }
                }
            if (!valid || args.Count == 0 || Info(args.Last()) is not { } passedInfo
                || !SameMethod(passedInfo.RepresentedMethod, info.RepresentedMethod)) { if (valid) Trace(jump, "hidden-methodinfo"); continue; }
            LocalVariable? result = null;
            var operands = new List<IOperand> { target };
            if (!target.IsVoid)
            {
                result = tail ? new LocalVariable("methodInfoTailResult_" + jump.Index,
                    new Register(null, "method_info_tail_result_" + jump.Index), target.ReturnType) : oldResult!;
                result.Type = target.ReturnType;
                if (tail) method.Locals.Add(result);
                operands.Add(result);
            }
            operands.AddRange(args);
            Trace(jump, "resolved " + target.FullName);
            jump.SetOperands(operands);
            jump.OpCode = target.IsVoid ? OpCode.CallVoid : OpCode.Call;
            if (tail)
            {
                block.AddInstruction(new Instruction(-1, OpCode.Return,
                    target.IsVoid || discardedTail ? [] : new List<IOperand> { result! }));
                block.CalculateBlockType();
            }
            changed = true;
          }
        }
        return changed;
    }

    // an open-T parameter not constrained to a value type: checked against the caller's own parameter in Recover
    private static bool PassThroughGeneric(ParameterAnalysisContext parameter)
        => parameter.ParameterType is GenericParameterTypeAnalysisContext generic
           && (generic.Attributes & System.Reflection.GenericParameterAttributes.NotNullableValueTypeConstraint) == 0;

    internal static bool IsSupportedWordValue(TypeAnalysisContext type)
    {
        if (type.IsEnumType)
        {
            // Only metadata-proven CLI integer enum storage. Never substitute
            // a guessed int for an enum, recurse through malformed enum types,
            // or treat an arbitrary small struct as a scalar.
            return type.EnumUnderlyingType is { } underlying
                && !ReferenceEquals(type, underlying) && !underlying.IsEnumType
                && underlying.Type is Il2CppTypeEnum.IL2CPP_TYPE_I1 or Il2CppTypeEnum.IL2CPP_TYPE_U1
                    or Il2CppTypeEnum.IL2CPP_TYPE_I2 or Il2CppTypeEnum.IL2CPP_TYPE_U2
                    or Il2CppTypeEnum.IL2CPP_TYPE_I4 or Il2CppTypeEnum.IL2CPP_TYPE_U4
                    or Il2CppTypeEnum.IL2CPP_TYPE_I8 or Il2CppTypeEnum.IL2CPP_TYPE_U8;
        }
        return ReferenceEquals(type, type.AppContext.SystemTypes.SystemIntPtrType)
            || ReferenceEquals(type, type.AppContext.SystemTypes.SystemUIntPtrType)
            || type.Type is Il2CppTypeEnum.IL2CPP_TYPE_BOOLEAN or Il2CppTypeEnum.IL2CPP_TYPE_CHAR
                or Il2CppTypeEnum.IL2CPP_TYPE_I1 or Il2CppTypeEnum.IL2CPP_TYPE_U1
                or Il2CppTypeEnum.IL2CPP_TYPE_I2 or Il2CppTypeEnum.IL2CPP_TYPE_U2
                or Il2CppTypeEnum.IL2CPP_TYPE_I4 or Il2CppTypeEnum.IL2CPP_TYPE_U4
                or Il2CppTypeEnum.IL2CPP_TYPE_I8 or Il2CppTypeEnum.IL2CPP_TYPE_U8
                or Il2CppTypeEnum.IL2CPP_TYPE_I or Il2CppTypeEnum.IL2CPP_TYPE_U;
    }

    internal static bool HasReferenceOnlyConstraint(GenericParameterTypeAnalysisContext parameter)
    {
        var flags = parameter.Attributes;
        if ((flags & System.Reflection.GenericParameterAttributes.NotNullableValueTypeConstraint) != 0) return false;
        if ((flags & System.Reflection.GenericParameterAttributes.ReferenceTypeConstraint) != 0) return true;
        // Interface/new()/Object/ValueType/Enum constraints do not establish an
        // X0 reference return. Retain the original T, not its class bound.
        return parameter.ConstraintTypes.Any(t => !t.IsInterface && !t.IsValueType
            && t.Type is Il2CppTypeEnum.IL2CPP_TYPE_CLASS or Il2CppTypeEnum.IL2CPP_TYPE_STRING or Il2CppTypeEnum.IL2CPP_TYPE_GENERICINST
            && t.FullName is not ("System.Object" or "System.ValueType" or "System.Enum"));
    }

    // (gap-dispatch r3) one method, whichever RGCTX read produced its context: each read inflates a new concrete context
    internal static bool SameMethod(MethodAnalysisContext? a, MethodAnalysisContext? b)
    {
        if (ReferenceEquals(a, b)) return true;
        if (a is not ConcreteGenericMethodAnalysisContext ca || b is not ConcreteGenericMethodAnalysisContext cb) return false;
        return ReferenceEquals(ca.BaseMethodContext, cb.BaseMethodContext)
            && ca.TypeGenericParameters.Count == cb.TypeGenericParameters.Count && ca.MethodGenericParameters.Count == cb.MethodGenericParameters.Count
            && ca.TypeGenericParameters.Zip(cb.TypeGenericParameters).All(p => TrivialConstructorRecovery.SameType(p.First, p.Second))
            && ca.MethodGenericParameters.Zip(cb.MethodGenericParameters).All(p => TrivialConstructorRecovery.SameType(p.First, p.Second));
    }

    // every input of the phi (through phis) a single-definition [mi] load of one MethodInfo: that load's operand
    private static MemoryOperand? PhiPointerLoad(Instruction phi, Dictionary<LocalVariable, Instruction> definitions, Dictionary<LocalVariable, Instruction> phis)
    {
        MemoryOperand? first = null;
        var seen = new HashSet<Instruction>();
        var pending = new Stack<Instruction>(); pending.Push(phi);
        while (pending.TryPop(out var current))
        {
            if (!seen.Add(current) || seen.Count > 16) { if (seen.Count > 16) return null; continue; }
            foreach (var input in current.Operands.Skip(1))
            {
                if (input is not LocalVariable local) return null;
                if (phis.TryGetValue(local, out var inner)) { pending.Push(inner); continue; }
                if (!definitions.TryGetValue(local, out var load) || load.Operands is not [_, MemoryOperand { Addend: 0, Index: null, Scale: 0 } memory]
                    || Info(memory.Base) is not { RepresentedMethod: { } represented }) return null;
                if (first == null) first = memory;
                else if (Info(first.Value.Base) is not { RepresentedMethod: var firstMethod } || !SameMethod(firstMethod, represented)) return null;
            }
        }
        return first;
    }

    private static RuntimeMethodInfoAnalysisContext? Info(IOperand? operand) => operand switch
    {
        RuntimeMethodInfoAnalysisContext info => info,
        LocalVariable { Type: RuntimeMethodInfoAnalysisContext info } => info,
        _ => null
    };
}
