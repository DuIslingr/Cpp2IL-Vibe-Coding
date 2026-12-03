using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// (BDSP gap-classmeta) An inlined virtual call `blr [[recv + 0] + 0x130 + 16 * slot]` whose class read got its type before the
/// receiver was known (an element of a typed array, recovered after the type fixpoint: the class read stays
/// Il2CppClass&lt;UnityEngine.Object&gt; from an op_Equality argument, and slot 5 of Object does not exist). The receiver's
/// static type is taken from its definitions alone - an element of an array of T, a field of type T, a call returning T, a
/// parameter of type T, copies of those - never from the local's inferred type; every definition must give the same class.
/// When the class read's type is that class or one of its base classes, the read is retyped to the receiver's class and
/// ResolveVirtualCalls resolves the slot from metadata (slot k of a class is slot k of every subclass: the override).
/// Only calls whose ABI needs no further proof: no HFA/float/struct parameters or returns, no hidden buffer, no stack
/// arguments, no generic signature; a void call's stale X0 result must be unused.
/// </summary>
public static class LateReceiverVirtualCallRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8
            || !RuntimeMetadataLayout.IsVerifiedProfile(method.AppContext.UnityVersion)
            || method.AppContext.InstructionSet is not Cpp2IL.Core.InstructionSets.NewArmV8InstructionSet) return 0;
        var layout = RuntimeMetadataLayout.For(method);
        if (!layout.IsVerified64) return 0;
        var instructions = graph.Instructions.ToArray();
        var writes = instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.ToArray());
        var calls = new Dictionary<Instruction, (LocalVariable Klass, TypeAnalysisContext Receiver)>();
        var receivers = new Dictionary<Instruction, LocalVariable>();
        Graphs.DominatorInfo? dominance = null;
        foreach (var call in instructions)
        {
            if (call is not { OpCode: OpCode.IndirectCall, Operands: [LocalVariable pointer, LocalVariable, LocalVariable receiver, ..] }
                || !writes.TryGetValue(pointer, out var pointerWrites) || pointerWrites is not [{ OpCode: OpCode.Move, NativeReadSize: 8,
                    Operands: [_, MemoryOperand { Base: LocalVariable klass, Index: null, Scale: 0, Addend: var slotOffset }] } pointerLoad]
                || !writes.TryGetValue(klass, out var klassWrites) || klassWrites is not [{ OpCode: OpCode.Move, NativeReadSize: 8,
                    Operands: [_, MemoryOperand { Base: LocalVariable source, Index: null, Scale: 0, Addend: 0 }] } klassLoad]
                || !SameValue(source, receiver, writes)
                || (slotOffset - layout.VTable) is var offset && (offset < 0 || offset % 16 != 0)) continue;
            // the class read, the slot read and the call in one block, the receiver unchanged between them
            var block = graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(call));
            if (block == null || !block.Instructions.Contains(klassLoad) || !block.Instructions.Contains(pointerLoad)) continue;
            var from = block.Instructions.IndexOf(klassLoad);
            var to = block.Instructions.IndexOf(call);
            if (block.Instructions.IndexOf(pointerLoad) is var p && (p < from || p > to)
                || block.Instructions.Skip(from + 1).Take(to - from - 1).Any(i => ReferenceEquals(i.Destination, receiver)
                    || ReferenceEquals(i.Destination, klass) || !ReferenceEquals(i, pointerLoad) && ReferenceEquals(i.Destination, pointer))) continue;
            var receiverType = StaticType(method, receiver, writes, 0);
            LocalVariable? narrowed = null;
            if (receiverType == null || receiverType.IsValueType || receiverType.IsInterface || receiverType is GenericParameterTypeAnalysisContext
                    or SzArrayTypeAnalysisContext or ArrayTypeAnalysisContext or ByRefTypeAnalysisContext or PointerTypeAnalysisContext
                || receiverType.HasAnyGenericParameters()
                || klass.Type is RuntimeClassTypeAnalysisContext known && !IsSelfOrBase(known.RepresentedType, receiverType)
                || klass.Type != null && klass.Type is not RuntimeClassTypeAnalysisContext)
            {
                // (round 3) no usable static class, but the call sits on the taken arm of an exact class test of the receiver
                // (`if (pViewSystem is BattleViewSystem v) v.GetSetupStatusFlag(..)` with a sealed class: `[x20] == klass`, an
                // IsInst the class-test recovery made): the receiver is exactly that class there - and the IsInst's result is it
                if (ExactClassArm(graph, block, receiver, writes, ref dominance) is not { } proof
                    || klass.Type is not (null or RuntimeClassTypeAnalysisContext)) continue;
                (receiverType, narrowed) = proof;
            }
            var target = MetadataResolver.ResolveVTableSlot(method.AppContext, receiverType, (int)(offset / 16));
            // (gap-typetail r8) a slot past the static class's vtable (an Object-typed receiver calling a Texture2D virtual), on the
            // taken arm of an exact class test of the receiver: the slot is the sealed class's
            if (target == null && narrowed == null && ExactClassArm(graph, block, receiver, writes, ref dominance) is { } exactArm
                && klass.Type is null or RuntimeClassTypeAnalysisContext && IsSelfOrBase(receiverType, exactArm.Type))
            {
                (receiverType, narrowed) = exactArm;
                target = MetadataResolver.ResolveVTableSlot(method.AppContext, receiverType, (int)(offset / 16));
            }
            if (target == null || target.IsStatic || target.GenericParameters.Count != 0 || !SimpleAbi(target)) continue;
            if (target.IsVoid && call.Operands[1] is LocalVariable stale
                && instructions.Any(i => !ReferenceEquals(i, call) && i.Operands.Any(o => Mentions(o, stale)))) continue;
            calls[call] = (klass, receiverType);
            if (narrowed != null) receivers[call] = narrowed;
        }
        if (calls.Count == 0) return 0;
        var previous = calls.ToDictionary(c => c.Key, c => c.Value.Klass.Type);
        foreach (var (_, (klass, receiverType)) in calls)
            klass.Type = new RuntimeClassTypeAnalysisContext(receiverType, receiverType.DeclaringAssembly);
        var originalReceivers = receivers.ToDictionary(r => r.Key, r => call2(r.Key));
        foreach (var (call, narrowedReceiver) in receivers) call.SetOperand(2, narrowedReceiver);
        MetadataResolver.ResolveVirtualCalls(method, layout, calls.Keys.ToHashSet());
        static IOperand call2(Instruction i) => i.Operands[2];
        var count = 0;
        foreach (var (call, (klass, _)) in calls)
        {
            if (call.Operands[0] is not MethodAnalysisContext resolved)
            {
                klass.Type = previous[call];
                if (originalReceivers.TryGetValue(call, out var original)) call.SetOperand(2, original);
                continue;
            }
            if (resolved.IsVoid && call.OpCode == OpCode.Call)
            {
                // the void target's stale X0 "result" (unused, checked above) goes; the arguments stay as remapped
                var operands = call.Operands.ToList();
                operands.RemoveAt(1);
                call.OpCode = OpCode.CallVoid;
                call.SetOperands(operands);
            }
            else if (call.Operands[1] is LocalVariable result) result.Type ??= resolved.ReturnType;
            count++;
        }
        if (count == 0) return 0;
        CallArgumentTrimmer.Run(method);
        DeadCodeEliminator.Run(method);
        return count;
    }

    // the class was read from the receiver itself or from a plain copy of it (`mov x0, x19` between `ldr x8, [x19]` and the blr)
    private static bool SameValue(LocalVariable a, LocalVariable b, Dictionary<LocalVariable, Instruction[]> writes)
    {
        static LocalVariable Root(LocalVariable v, Dictionary<LocalVariable, Instruction[]> writes)
        {
            for (var n = 0; n < 8 && writes.TryGetValue(v, out var w) && w is [{ OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0,
                     Operands: [_, LocalVariable copied] }] && !ReferenceEquals(copied, v); n++)
                v = copied;
            return v;
        }
        return ReferenceEquals(a, b) || ReferenceEquals(Root(a, writes), Root(b, writes));
    }

    // The IsInst `r = receiver as C` (C sealed: the native exact compare) whose block ends `if (r != null) goto T`, T entered only
    // from there and dominating the call's block: the receiver is exactly C at the call, and r is that same object, typed C
    private static (TypeAnalysisContext Type, LocalVariable Result)? ExactClassArm(Graphs.ISILControlFlowGraph graph, Graphs.Block callBlock,
        LocalVariable receiver, Dictionary<LocalVariable, Instruction[]> writes, ref Graphs.DominatorInfo? dominance)
    {
        (TypeAnalysisContext, LocalVariable)? found = null;
        foreach (var block in graph.Blocks)
        {
            if (block.Instructions.Count < 2 || block.Successors.Count != 2) continue;
            var jump = block.Instructions[^1];
            var test = block.Instructions.LastOrDefault(i => i.OpCode is OpCode.CheckEqual or OpCode.CheckNotEqual);
            if (jump is not { OpCode: OpCode.ConditionalJump, Operands: [_, LocalVariable flag] } || test is not { Operands: [LocalVariable tested, LocalVariable result, Immediate { Value: 0 }] }
                || !ReferenceEquals(tested, flag) || jump.Operands[0] is not Graphs.Block taken
                || block.Instructions.FirstOrDefault(i => i.OpCode == OpCode.IsInst && ReferenceEquals(i.Destination, result)) is not
                    { Operands: [_, TypeAnalysisContext type, LocalVariable source] }
                || !type.IsSealed || type.IsInterface || type.IsValueType || type.HasAnyGenericParameters()
                || !SameValue(source, receiver, writes)
                || writes.TryGetValue(result, out var resultWrites) && resultWrites.Length != 1) continue;
            // the non-null arm: the jump target for `r != null`, the fall-through for `r == null`
            var arm = test.OpCode == OpCode.CheckNotEqual ? taken : block.Successors.FirstOrDefault(b => !ReferenceEquals(b, taken));
            if (arm == null || arm.Predecessors.Count != 1) continue;
            dominance ??= new Graphs.DominatorInfo(graph);
            if (!dominance.Dominates(arm, callBlock)) continue;
            if (found != null && !TrivialConstructorRecovery.SameType(found.Value.Item1, type)) return null;
            found = (type, result);
        }
        return found;
    }

    private static bool IsSelfOrBase(TypeAnalysisContext candidate, TypeAnalysisContext type)
    {
        var seen = new HashSet<TypeAnalysisContext>();
        for (var current = type; current != null && seen.Add(current); current = current.BaseType)
            if (TrivialConstructorRecovery.SameType(current, candidate)) return true;
        // (gap-eh round 9) a class read typed by the receiver's declared interface (`ISequenceViewSystem pViewSystem` before the
        // exact class test made it BattleViewSystem): the class implements it
        if (candidate.IsInterface)
        {
            var pending = new Stack<TypeAnalysisContext>(seen);
            var visited = new HashSet<TypeAnalysisContext>();
            while (pending.TryPop(out var t))
            {
                if (!visited.Add(t) || visited.Count > 256) continue;
                foreach (var i in t.InterfaceContexts)
                {
                    if (TrivialConstructorRecovery.SameType(i, candidate)) return true;
                    pending.Push(i);
                }
            }
        }
        return false;
    }

    private static bool SimpleAbi(MethodAnalysisContext target)
    {
        bool Plain(TypeAnalysisContext type) => !type.IsValueType || TypeSizes.IsScalarValueType(type.IsEnumType ? type.EnumUnderlyingType ?? type : type)
            && !BaseCallingConventionResolver.IsFloatingPoint(type);
        if (target.AppContext.InstructionSet.CallingConventionResolver is not { } resolver
            || resolver.ReturnsViaHiddenBuffer(target) || resolver.ResolveForManaged(target).Any(o => o is StackOffset)
            || target.ReturnType is GenericParameterTypeAnalysisContext || target.ReturnType.HasAnyGenericParameters()
            || !target.IsVoid && !Plain(target.ReturnType)) return false;
        return target.Parameters.All(p => p.ParameterType is not GenericParameterTypeAnalysisContext
            && !p.ParameterType.HasAnyGenericParameters() && (p.ParameterType is ByRefTypeAnalysisContext || Plain(p.ParameterType)));
    }

    // the class every definition of the receiver gives it by metadata (null when any definition says nothing or they differ)
    private static TypeAnalysisContext? StaticType(MethodAnalysisContext method, LocalVariable local,
        Dictionary<LocalVariable, Instruction[]> writes, int depth)
    {
        if (depth > 6) return null;
        if (!writes.TryGetValue(local, out var definitions))
        {
            if (!method.ParameterLocals.Contains(local) || local.IsMethodInfo) return null;
            if (local.IsThis) return method.DeclaringType;
            return local.ParameterIndex is int parameterIndex && parameterIndex >= 0 && parameterIndex < method.Parameters.Count
                ? method.Parameters[parameterIndex].ParameterType : null;
        }
        TypeAnalysisContext? found = null;
        var nulls = 0;
        foreach (var definition in definitions)
        {
            if (definition is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 }] }) { nulls++; continue; }
            TypeAnalysisContext? type = definition switch
            {
                { OpCode: OpCode.Move, Operands: [_, ArrayAccess access] }
                    => StaticType(method, access.Array, writes, depth + 1) is SzArrayTypeAnalysisContext array ? array.ElementType : null,
                { OpCode: OpCode.Move, Operands: [_, FieldReference field] } => field.Field.FieldType,
                { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] } when !ReferenceEquals(copied, local) => StaticType(method, copied, writes, depth + 1),
                { OpCode: OpCode.Call, Operands: [MethodAnalysisContext callee, var result, ..] } when ReferenceEquals(result, local) => callee.ReturnType,
                // (gap-eh round 9) an IsInst result is of its class; a null written beside it (the select's other arm) is any class
                { OpCode: OpCode.IsInst, Operands: [_, TypeAnalysisContext tested, ..] } => tested,
                _ => null,
            };

            if (type == null || found != null && !TrivialConstructorRecovery.SameType(found, type)) return null;
            found = type;
        }
        return nulls == definitions.Length ? null : found;
    }


    private static bool Mentions(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        MemoryOperand m => m.Base != null && Mentions(m.Base, local) || m.Index != null && Mentions(m.Index, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Mentions(f.Parent, local),
        AddressOf a => Mentions(a.Target, local),
        ArrayAccess a => ReferenceEquals(a.Array, local) || Mentions(a.Index, local),
        ArrayLength a => ReferenceEquals(a.Array, local),
        _ => false,
    };
}
