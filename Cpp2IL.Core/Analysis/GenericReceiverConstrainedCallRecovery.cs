using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (gap-rejects r9) The body of a method of a generic type/method may come from one instantiation's native code (the method
// definition's pointer is that of its first instantiation: RandomWithWeight.<>c__0<UgPokeLottery.PokeRate>.<Lotto>b__0_0).
// There a call on the T-typed receiver went straight to that instantiation's own implementation
// (PokeRate::Dpr.SubContents.IHaveWeight.get_lotteryWeight on `x`) - right for T = PokeRate only. A receiver typed by the
// generic parameter T can only reach a method of a concrete type S when T = S in that instantiation, so the source called the
// interface method T is constrained to: emit `constrained. T callvirt I::M` (T's own implementation for every T). Only a
// non-generic interface among T's constraints with exactly one method S's method implements (explicitly - named
// "I.M" - or implicitly - same name), same signature.
public static class GenericReceiverConstrainedCallRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var count = 0;
        foreach (var call in graph.Instructions)
        {
            if (!call.IsCall || call.ConstrainedType != null || call.Operands.FirstOrDefault() is not MethodAnalysisContext target
                || target.IsStatic || target.DeclaringType is not { } concrete || concrete is GenericParameterTypeAnalysisContext) continue;
            var receiverSlot = call.OpCode == OpCode.CallVoid ? 1 : 2;
            if (receiverSlot >= call.Operands.Count) continue;
            var receiver = call.Operands[receiverSlot] switch
            {
                LocalVariable { Type: GenericParameterTypeAnalysisContext } local => local,
                AddressOf { Target: LocalVariable { Type: GenericParameterTypeAnalysisContext } local } => local,
                // the receiver copied into a stack local of the concrete type first (x -> stack_-18 (PokeRate); call on &it)
                AddressOf { Target: LocalVariable copy } when CopyOfParameterValue(graph, copy, call, concrete) => copy,
                _ => null
            };
            var parameter = receiver?.Type as GenericParameterTypeAnalysisContext
                ?? (receiver != null ? SourceParameterType(graph, receiver) : null);
            if (receiver == null || parameter == null) continue;
            MethodAnalysisContext? found = null; var ambiguous = false;
            foreach (var constraint in parameter.ConstraintTypes)
            {
                if (!constraint.IsInterface || constraint is GenericInstanceTypeAnalysisContext || constraint.HasAnyGenericParametersSafe()) continue;
                foreach (var candidate in constraint.Methods)
                {
                    if (candidate.IsStatic || candidate.GenericParameters.Count != 0 || !Implements(target, candidate, constraint)) continue;
                    if (found != null && !ReferenceEquals(found, candidate)) ambiguous = true;
                    found = candidate;
                }
            }
            if (found == null || ambiguous) continue;
            call.SetOperand(0, found);
            receiver.Type = parameter;
            call.SetOperand(receiverSlot, receiver);
            call.ConstrainedType = parameter;
            call.NativeVirtualDispatch = false;
            call.NativeNullCheckedCall = false;
            if (!method.Locals.Contains(receiver) && !method.ParameterLocals.Contains(receiver)) method.Locals.Add(receiver);
            count++;
        }
        return count;
    }

    // a local of the concrete type whose only write is a copy of a T-typed value and whose only other use is this call's receiver
    private static bool CopyOfParameterValue(Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, LocalVariable copy, Instruction call, TypeAnalysisContext concrete)
    {
        if (copy.Type == null || !TrivialConstructorRecovery.SameType(copy.Type, concrete) || SourceParameterType(graph, copy) == null) return false;
        foreach (var instruction in graph.Instructions)
        {
            if (ReferenceEquals(instruction, call)) { if (instruction.Operands.Skip(1).Count(o => Mentions(o, copy)) != 1) return false; continue; }
            if (ReferenceEquals(instruction.Destination, copy)) continue;
            if (instruction.Operands.Any(o => Mentions(o, copy))) return false;
        }
        return true;
    }

    private static GenericParameterTypeAnalysisContext? SourceParameterType(Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, LocalVariable copy)
    {
        var writes = graph.Instructions.Where(i => ReferenceEquals(i.Destination, copy)).ToList();
        return writes is [{ OpCode: OpCode.Move, Operands: [_, LocalVariable { Type: GenericParameterTypeAnalysisContext t }] }] ? t : null;
    }

    private static bool Mentions(IOperand o, LocalVariable l) => o switch
    {
        LocalVariable v => ReferenceEquals(v, l),
        AddressOf a => Mentions(a.Target, l),
        MemoryOperand m => m.Base != null && Mentions(m.Base, l) || m.Index != null && Mentions(m.Index, l),
        FieldReference f => ReferenceEquals(f.Local, l) || f.Parent != null && Mentions(f.Parent, l),
        ArrayAccess a => ReferenceEquals(a.Array, l) || Mentions(a.Index, l),
        ArrayLength a => ReferenceEquals(a.Array, l),
        _ => false
    };

    private static bool HasAnyGenericParametersSafe(this TypeAnalysisContext type)
    {
        try { return Cpp2IL.Core.Utils.GenericInstantiation.HasAnyGenericParameters(type); }
        catch { return true; }
    }

    private static bool Implements(MethodAnalysisContext implementation, MethodAnalysisContext interfaceMethod, TypeAnalysisContext owner)
    {
        var explicitName = owner.FullName.Replace('/', '.').Replace('+', '.') + "." + interfaceMethod.Name;
        if (implementation.Name != interfaceMethod.Name && implementation.Name != explicitName) return false;
        if (implementation.Parameters.Count != interfaceMethod.Parameters.Count
            || implementation.ReturnType?.FullName != interfaceMethod.ReturnType?.FullName) return false;
        for (var p = 0; p < implementation.Parameters.Count; p++)
            if (implementation.Parameters[p].ParameterType.FullName != interfaceMethod.Parameters[p].ParameterType.FullName) return false;
        // the concrete type must declare that interface (directly or through a base)
        for (var current = implementation.DeclaringType; current != null; current = current.BaseType)
            if (current.InterfaceContexts.Any(i => TrivialConstructorRecovery.SameType(i, owner))) return true;
        return false;
    }
}
