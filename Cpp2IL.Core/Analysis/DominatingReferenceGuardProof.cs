using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// Proves only that this existing consumer is reached on a non-null edge.
// Never removes or moves the earlier guard, its null branch, or its effects.
internal static class DominatingReferenceGuardProof
{
    internal static bool NonNullAt(MethodAnalysisContext method,LocalVariable source,Block consumer)
    {
        if(method.ControlFlowGraph is not {} graph || !graph.Blocks.Contains(consumer))return false;
        var defs=graph.Instructions.Where(i=>i.Destination is LocalVariable)
            .GroupBy(i=>(LocalVariable)i.Destination!).Where(g=>g.Count()==1).ToDictionary(g=>g.Key,g=>g.Single());
        // (gap-battleui r4) x written on several ways in (a select of sources: EvDataManager.EvCmd_OJIGI's
        // `Find_fieldObjectEntity(..)` / `GetFieldObject(..)` each null-tested, the non-null edges meeting at the cast): every edge
        // into the consumer is the non-null side of a test of x, or of the local x was just copied from there; the consumer
        // itself writes x only after its own instructions read it (never, for a test block)
        // (fixpass, 4b952b9) only for a bound source - a parameter or a local written somewhere: one defined nowhere is no value the
        // IL can read at the consumer (the same refusal as StableSource's below), whatever its tests say
        if(source.Type is {IsValueType:false} && consumer.Predecessors.Count>0
           && !consumer.Instructions.Any(i=>ReferenceEquals(i.Destination,source))
           && consumer.Predecessors.All(p=>NonNullEdge(graph,source,p,consumer,defs) || NonNullThroughCopy(graph,source,p,consumer,defs)))
        {
            if(method.ParameterLocals.Contains(source) || graph.Instructions.Any(i=>ReferenceEquals(i.Destination,source)))return true;
            if(System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_UNIFORM_COPY")=="1")
                System.Console.Error.WriteLine($"nonnull-unbound\t{method.DeclaringType?.FullName}::{method.Name}\t0x{method.Definition?.MethodPointer ?? 0:X}\t{source.Name}");
        }
        if(!InlineClassTestRecovery.StableSource(method,source,consumer))return false;
        var dominance=new DominatorInfo(graph);
        foreach(var guard in graph.Blocks) {
            if(ReferenceEquals(guard,consumer)||guard.Successors.Count!=2||guard.Successors.Distinct().Count()!=2
                || !dominance.Dominates(guard,consumer)
                || guard.Instructions.LastOrDefault() is not
                    {OpCode:OpCode.ConditionalJump,Operands:[Block target,LocalVariable flag]}
                || !guard.Successors.Contains(target))continue;
            var inverted=false;var seen=new HashSet<LocalVariable>();var condition=flag;
            while(seen.Count<8 && seen.Add(condition) && condition.Type?.FullName=="System.Boolean"
                && defs.TryGetValue(condition,out var predicate) && guard.Instructions.Contains(predicate)) {
                if(predicate is {OpCode:OpCode.Not,Operands:[_,LocalVariable previous]}) {
                    inverted=!inverted;condition=previous;continue;
                }
                if(predicate is not {OpCode:OpCode.CheckEqual or OpCode.CheckNotEqual,Operands:[_,var a,var b]})break;
                if(!((ReferenceEquals(a,source)&&b is Immediate {Value:0})
                    ||(ReferenceEquals(b,source)&&a is Immediate {Value:0})))break;
                if(defs.TryGetValue(source,out var sourceWrite)
                    && !ForwardNullCheckRecovery.DefinitionDominates(graph,sourceWrite,predicate))break;
                var jumpsOnNull=(predicate.OpCode==OpCode.CheckEqual)!=inverted;
                var nonnull=jumpsOnNull?guard.Successors.Single(b=>!ReferenceEquals(b,target)):target;
                if(dominance.Dominates(nonnull,consumer))return true;
                break;
            }
        }
        // (gap-eh round 7) or something before it dereferences source (a field access, a load/store through it, a virtual call
        // on it): a null source threw there (native fault / IL NullReferenceException) and never reaches the consumer
        if(source.Type is {IsValueType:false} && graph.Blocks.Any(b=>!ReferenceEquals(b,consumer) && dominance.Dominates(b,consumer)
               && b.Instructions.Any(i=>Dereferences(i,source))))return true;
        return EveryPath(graph,source,consumer,defs);
    }

    private static bool Dereferences(Instruction instruction,LocalVariable source)
    {
        if(instruction.OpCode is OpCode.Call or OpCode.CallVoid && instruction.NativeVirtualDispatch
           && instruction.Operands.Count>(instruction.OpCode==OpCode.Call?2:1)
           && instruction.Operands[0] is MethodAnalysisContext {IsStatic:false}
           && ReferenceEquals(instruction.Operands[instruction.OpCode==OpCode.Call?2:1],source))return true;
        if(instruction.OpCode!=OpCode.Move)return false;
        return instruction.Operands.Any(o=>o is MemoryOperand {Base:LocalVariable b} && ReferenceEquals(b,source)
            || o is FieldReference {Parent:null,Field.IsStatic:false} f && ReferenceEquals(f.Local,source));
    }

    // (BDSP gap-eh round 4) no single dominating guard, but every way in passes one: clang threads the non-null outcome of
    // one test (`a = x as A`) straight into the next one's kernel (`b = x as B`) and keeps the null check only on the other
    // way in. Greatest fixed point over the blocks reaching the consumer: a block is non-null on entry when each incoming
    // edge is the non-null edge of a null test of source, or comes from a block that is non-null on entry (and does not write
    // source); the entry block never is.
    private static bool EveryPath(ISILControlFlowGraph graph,LocalVariable source,Block consumer,Dictionary<LocalVariable,Instruction> defs)
    {
        var writer=defs.TryGetValue(source,out var write)?graph.Blocks.FirstOrDefault(b=>b.Instructions.Contains(write)):null;
        var region=new HashSet<Block>();var pending=new Queue<Block>();pending.Enqueue(consumer);
        while(pending.TryDequeue(out var block))
        {
            if(!region.Add(block))continue;
            if(region.Count>64 || ReferenceEquals(block,graph.EntryBlock))return false;
            foreach(var p in block.Predecessors)
                if(!NonNullEdge(graph,source,p,block,defs) && !ReferenceEquals(p,writer))pending.Enqueue(p);
        }
        var nonNull=region.ToDictionary(b=>b,b=>b.Predecessors.Count>0);
        for(var changed=true;changed;)
        {
            changed=false;
            foreach(var block in region)
            {
                if(!nonNull[block])continue;
                if(block.Predecessors.All(p=>NonNullEdge(graph,source,p,block,defs)
                       || !ReferenceEquals(p,writer) && nonNull.TryGetValue(p,out var known) && known))continue;
                nonNull[block]=false;changed=true;
            }
        }
        return nonNull[consumer];
    }

    // the guard's last write of source copies y, the edge to `to` is the non-null side of y's test, and nothing writes y after the copy
    private static bool NonNullThroughCopy(ISILControlFlowGraph graph,LocalVariable source,Block guard,Block to,Dictionary<LocalVariable,Instruction> defs)
    {
        var at=guard.Instructions.FindLastIndex(i=>ReferenceEquals(i.Destination,source));
        if(at<0 || guard.Instructions[at] is not {OpCode:OpCode.Move,Operands:[_,LocalVariable y]} || ReferenceEquals(y,source)
           || guard.Instructions.Skip(at+1).Any(i=>ReferenceEquals(i.Destination,y)))return false;
        return NonNullEdge(graph,y,guard,to,defs);
    }

    internal static bool NonNullEdge(ISILControlFlowGraph graph,LocalVariable source,Block guard,Block to,Dictionary<LocalVariable,Instruction> defs)
    {
        if(guard.Successors.Count!=2||guard.Successors.Distinct().Count()!=2
            || guard.Instructions.LastOrDefault() is not {OpCode:OpCode.ConditionalJump,Operands:[Block target,LocalVariable flag]}
            || !guard.Successors.Contains(target))return false;
        var inverted=false;var seen=new HashSet<LocalVariable>();var condition=flag;
        while(seen.Count<8 && seen.Add(condition) && condition.Type?.FullName=="System.Boolean"
              && defs.TryGetValue(condition,out var predicate) && guard.Instructions.Contains(predicate))
        {
            if(predicate is {OpCode:OpCode.Not,Operands:[_,LocalVariable previous]}){inverted=!inverted;condition=previous;continue;}
            if(predicate is not {OpCode:OpCode.CheckEqual or OpCode.CheckNotEqual,Operands:[_,var a,var b]})return false;
            if(!((ReferenceEquals(a,source)&&b is Immediate {Value:0})||(ReferenceEquals(b,source)&&a is Immediate {Value:0})))return false;
            if(defs.TryGetValue(source,out var sourceWrite) && !ForwardNullCheckRecovery.DefinitionDominates(graph,sourceWrite,predicate))return false;
            // nothing after the test writes source
            var at=guard.Instructions.IndexOf(predicate);
            if(guard.Instructions.Skip(at+1).Any(i=>ReferenceEquals(i.Destination,source)))return false;
            var jumpsOnNull=(predicate.OpCode==OpCode.CheckEqual)!=inverted;
            var nonnull=jumpsOnNull?guard.Successors.Single(b=>!ReferenceEquals(b,target)):target;
            return ReferenceEquals(nonnull,to);
        }
        return false;
    }
}
