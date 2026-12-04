using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// An optimized nonvirtual instance callee can ignore its incoming X0 entirely.
// Do not generate a throwing cross-type cast for that dead argument. Only the
// caller's existing, metadata-compatible non-null `this` is an authorized
// substitute, including an exact nongeneric class ancestor.
public static class UnusedInstanceReceiverRecovery
{
    private sealed record Proof(bool Unused);
    private static readonly ConditionalWeakTable<MethodAnalysisContext,Proof> Proofs=new();

    public static bool EntryX0Unused(ISILControlFlowGraph graph)
    {
        var pending=new Queue<Block>();var visited=new HashSet<Block>();
        pending.Enqueue(graph.EntryBlock);
        while(pending.Count>0)
        {
            var block=pending.Dequeue();if(!visited.Add(block))continue;
            var killed=false;
            foreach(var instruction in block.Instructions)
            {
                if(instruction.OpCode==OpCode.Invalid)return false;
                var destinationIndex=instruction.OpCode is OpCode.Call or OpCode.IndirectCall ? 1 : 0;
                for(var i=0;i<instruction.Operands.Count;i++)
                {
                    if(i==destinationIndex && instruction.Destination is Register
                        && instruction.Operands[i] is Register)continue;
                    if(ReadsX0(instruction.Operands[i]))return false;
                }
                if(instruction.Destination is Register {Name:"X0"}
                    || instruction.ImplicitDefinition is {Name:"X0"})
                {killed=true;break;}
            }
            if(!killed)foreach(var successor in block.Successors)pending.Enqueue(successor);
        }
        return true;
    }

    private static bool ReadsX0(IOperand? operand)=>operand switch
    {
        Register {Name:"X0"}=>true,
        MemoryOperand memory=>ReadsX0(memory.Base)||ReadsX0(memory.Index),
        AddressOf address=>ReadsX0(address.Target),
        _=>false
    };

    private static bool Prove(MethodAnalysisContext target)
    {
        if(target.UnderlyingPointer==0 || target.IsStatic || target.IsVirtual
            || target.Name is ".ctor" or ".cctor" || target.DeclaringType?.IsValueType!=false
            || target.DeclaringType.HasAnyGenericParameters() || target.GenericParameters.Count!=0
            || target.AppContext.InstructionSet is not NewArmV8InstructionSet
            || target.AppContext.Binary.PointerSizeBytes!=8)return false;
        try
        {
            // Raw lifted registers, BEFORE SSA, type inference, copy folding,
            // dead-code deletion or call argument trimming. Every read of the
            // entry value rejects, including saving it in another register.
            var raw=target.AppContext.InstructionSet.GetIsilFromMethod(target);
            return raw.Count>0 && EntryX0Unused(new ISILControlFlowGraph(raw));
        }
        catch(Exception){return false;}
    }

    public static int Run(MethodAnalysisContext caller)
        => Recover(caller,target=>Proofs.GetValue(target,t=>new Proof(Prove(t))).Unused);

    private static bool CompatibleOwner(TypeAnalysisContext caller,TypeAnalysisContext target)
    {
        var seen=new HashSet<TypeAnalysisContext>();
        for(var current=caller;current!=null && seen.Add(current) && seen.Count<=32;current=current.BaseType)
        {
            if(current.IsValueType || current.IsGenericInstance || current.GenericParameters.Count!=0)return false;
            if(TrivialConstructorRecovery.SameType(current,target))return true;
        }
        return false;
    }

    // false only when the local provably holds a VALUE at times (an int result left in X0, copied into the receiver slot's
    // local): such a body is not even valid IL. A receiver of some other class (a `this`, a loaded reference) is left alone.
    private static bool HoldsOnly(ISILControlFlowGraph graph,LocalVariable local,TypeAnalysisContext owner)
    {
        if(local.IsThis)return true;
        if(local.Type is {IsValueType:true})return false;
        foreach(var definition in graph.Instructions.Where(i=>ReferenceEquals(i.Destination,local)))
        {
            var value=definition switch
            {
                {OpCode:OpCode.Move,Operands:[_,LocalVariable{Type:{IsValueType:true}}]}=>true,
                {OpCode:OpCode.Move,Operands:[_,Immediate{Value:not 0}]}=>true,
                {OpCode:OpCode.Call,Operands:[MethodAnalysisContext{ReturnType.IsValueType:true},..]}=>true,
                _=>false,
            };
            if(value)return false;
        }
        return true;
    }

    // the value's type is the owner or derives from it (an untyped or other-typed leftover is not)
    private static bool AssignableTo(TypeAnalysisContext? type,TypeAnalysisContext owner)
    {
        var seen=new HashSet<TypeAnalysisContext>();
        for(var current=type;current!=null && seen.Add(current) && seen.Count<=32;current=current.BaseType)
            if(TrivialConstructorRecovery.SameType(current,owner))return true;
        return false;
    }

    internal static int Recover(MethodAnalysisContext caller,Func<MethodAnalysisContext,bool> receiverUnused)
    {
        if(caller.ControlFlowGraph==null || caller.DeclaringType==null)return 0;
        var selves=caller.ParameterLocals.Where(l=>l.IsThis).ToArray();
        // the caller's own `this` is a substitute only for a nongeneric class caller; a dead receiver needs none
        var selfUsable=!caller.IsStatic && !caller.DeclaringType.IsValueType && !caller.DeclaringType.HasAnyGenericParameters()
            && selves.Length==1 && TrivialConstructorRecovery.SameType(selves[0].Type,caller.DeclaringType);
        var self=selfUsable ? selves[0] : null;
        var count=0;
        var deadReceivers=0;
        foreach(var call in caller.ControlFlowGraph.Instructions)
        {
            // (BDSP fork 2026-12-02) a dead receiver the caller cannot supply as `this`: the native code passes whatever X0
            // holds (Section_Root_Cover.sortPokeActionOrder tail-calls SortActionOrder.sort with calcActionPriority's result
            // left in X0) to a callee proven not to read it. Pass exactly that - nothing (ldnull to a plain `call`, which
            // does not null-check) - instead of the ill-typed leftover; no receiver is invented.
            if(call.IsCall && !call.NativeVirtualDispatch && !call.NativeNullCheckedCall && call.Operands[0] is MethodAnalysisContext deadTarget
                && !deadTarget.IsStatic && !deadTarget.IsVirtual && deadTarget.Name is not (".ctor" or ".cctor")
                && deadTarget.DeclaringType is {IsValueType:false} deadOwner
                && (call.OpCode==OpCode.Call ? 2 : 1) is var deadIndex && call.Operands.Count>deadIndex
                && call.Operands[deadIndex] is LocalVariable leftover && !HoldsOnly(caller.ControlFlowGraph,leftover,deadOwner)
                && !(self!=null && CompatibleOwner(caller.DeclaringType,deadOwner)) && receiverUnused(deadTarget))
            {
                call.SetOperand(deadIndex,new Immediate(0));
                count++;
                deadReceivers++;
                continue;
            }
            if(self==null || !call.IsCall || call.NativeVirtualDispatch || call.Operands[0] is not MethodAnalysisContext target
                || target.IsStatic || target.IsVirtual || target.Name is ".ctor" or ".cctor"
                || target.DeclaringType is not {} owner || !CompatibleOwner(caller.DeclaringType,owner))continue;
            if(!TrivialConstructorRecovery.SameType(owner,caller.DeclaringType)
                && target.Visibility is not (System.Reflection.MethodAttributes.Public or System.Reflection.MethodAttributes.Family
                    or System.Reflection.MethodAttributes.FamORAssem))continue;
            var receiverIndex=call.OpCode==OpCode.Call ? 2 : 1;
            if(call.Operands.Count<=receiverIndex || ReferenceEquals(call.Operands[receiverIndex],self)
                || !receiverUnused(target))continue;
            call.SetOperand(receiverIndex,self);
            if(!caller.Locals.Contains(self))caller.Locals.Add(self);
            count++;
        }
        // the leftover the receiver slot kept alive (a coalesced copy of other values) is dead now
        // (gap-memory r19) also when `this` replaced it: FieldManager.update's X0 merge of the waza action, Invoke's bool and the X0
        // a barrier call left undefined was read only as IsDemoReqestStop's receiver (diffscan: unassigned local)
        if(deadReceivers>0 || count>0)DeadCodeEliminator.Run(caller);
        return count;
    }
}
