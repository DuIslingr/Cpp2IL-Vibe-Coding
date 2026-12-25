using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.InstructionSets;

namespace Cpp2IL.Core.Analysis;

// Same inspected Unity2018 ARM64 class hierarchy kernel as checked casts,
// but BOTH application outcomes remain intact. An isinst is not castclass.
public static class InlineClassTestRecovery
{
    public static int Run(MethodAnalysisContext method)
        => method.AppContext.InstructionSet is NewArmV8InstructionSet
            && RuntimeMetadataLayout.IsVerifiedProfile(method.AppContext.UnityVersion)
            && method.AppContext.Binary.PointerSizeBytes==8 ? Rounds(method):0;

    // (gap-eh round 5) a type switch's `is` test shares its class/depth loads with the `as` select in the case it enters: the
    // outer kernel is free only once the inner one is gone (later in block order) - go again while a round recovers something
    private static int Rounds(MethodAnalysisContext method)
    {
        var total=0;
        SwapHoistedGuards(method);
        UnifyDepthFailures(method);
        for(var round=0;round<4;round++)
        {
            var count=Recover(method)+ValueTests(method);
            total+=count;
            if(count==0)break;
        }
        if(total>0 && NarrowAsResults(method)>0)
            // a field read through the retyped result types its own destination, whose field reads resolve next
            for(var level=0;level<3;level++)
            {
                MetadataResolver.ResolveFieldOffsets(method);
                LateFieldLoadTyping.Run(method);
            }
        return total;
    }

    // (gap-memory r20) an `as T` result joined with null (`c = x as T` merged into one local with the `x == null` exit and the
    // mismatch arm's null) keeps the type its other copies gave it (UnityEngine.Object), so its field reads stay raw. (1) A copy
    // `L = x` made in a block that ends by branching on `x == null`, with L dead on the non-null successor (written before any
    // read there), copies null: it becomes `L = null`. (2) A reference local whose every definition is null or a copy of an
    // isinst result / a local of one class T (at least one isinst), T strictly derived from the local's type, is typed T.
    private static int NarrowAsResults(MethodAnalysisContext method)
    {
        if(method.ControlFlowGraph is not { } cfg)return 0;
        var changed=0;
        foreach(var block in cfg.Blocks)
        {
            if(block.Successors.Count!=2 || block.Instructions.LastOrDefault() is not {OpCode:OpCode.ConditionalJump,Operands:[Block target,LocalVariable flag]})continue;
            var test=block.Instructions.LastOrDefault(i=>ReferenceEquals(i.Destination,flag));
            if(test is not {OpCode:OpCode.CheckEqual,Operands:[_,LocalVariable tested,Immediate {Value:0}]} || tested.Type is not {IsValueType:false})continue;
            var testAt=block.Instructions.IndexOf(test);
            var nonNull=block.Successors.First(b=>!ReferenceEquals(b,target));
            for(var k=testAt+1;k<block.Instructions.Count-1;k++)
            {
                var copy=block.Instructions[k];
                if(copy is not {OpCode:OpCode.Move,Operands:[LocalVariable copyTo,LocalVariable copyFrom]} || !ReferenceEquals(copyFrom,tested)
                   || ReferenceEquals(copyTo,tested) || block.Instructions.Skip(k+1).Any(i=>i.Operands.Any(o=>Contains(o,copyTo)))
                   || !DeadAtEntry(cfg,nonNull,copyTo))continue;
                copy.SetOperand(1,new Immediate(0));
                changed++;
            }
        }
        var defs=cfg.Instructions.Where(i=>i.Destination is LocalVariable).GroupBy(i=>(LocalVariable)i.Destination!).ToDictionary(g=>g.Key,g=>g.ToList());
        // locals holding only isinst results (all definitions IsInst, or null / copies of such locals)
        var asLocals=defs.Where(kv=>kv.Value.All(d=>d.OpCode==OpCode.IsInst)).Select(kv=>kv.Key).ToHashSet();
        for(var pass=0;pass<4;pass++)
        {
            var narrowed=0;
            foreach(var (local,localDefs) in defs)
            {
                if(asLocals.Contains(local))continue;
                if(local.Type is not {IsValueType:false} declared || local.Type is RuntimeClassTypeAnalysisContext or PointerTypeAnalysisContext or ByRefTypeAnalysisContext)continue;
                TypeAnalysisContext? common=null;var fromTest=false;var ok=true;
                foreach(var d in localDefs)
                {
                    if(d is {OpCode:OpCode.Move,Operands:[_,Immediate {Value:0}]})continue;
                    if(d is not {OpCode:OpCode.Move,Operands:[_,LocalVariable source]} || source.Type is not {IsValueType:false} sourceType){ok=false;break;}
                    if(!asLocals.Contains(source)){ok=false;break;}
                    fromTest=true;
                    if(common==null)common=sourceType;
                    else if(!ReferenceEquals(common,sourceType)){ok=false;break;}
                }
                if(!ok || !fromTest || common==null || ReferenceEquals(common,declared) || !StrictlyDerives(common,declared))continue;
                local.Type=common;asLocals.Add(local);narrowed++;
            }
            changed+=narrowed;
            if(narrowed==0)break;
        }
        return changed;
    }

    private static bool StrictlyDerives(TypeAnalysisContext type,TypeAnalysisContext ancestor)
    {
        for(var t=type.BaseType;t!=null;t=t.BaseType)if(ReferenceEquals(t,ancestor))return true;
        return false;
    }

    // every path from the block's start writes `local` before reading it (or never reads it)
    private static bool DeadAtEntry(ISILControlFlowGraph cfg,Block start,LocalVariable local)
    {
        var seen=new HashSet<Block>();var work=new Stack<Block>();work.Push(start);
        while(work.TryPop(out var block))
        {
            if(!seen.Add(block))continue;
            var written=false;
            foreach(var i in block.Instructions)
            {
                if(i.Operands.Where((o,n)=>!(n==0 && ReferenceEquals(o,i.Destination))).Any(o=>Contains(o,local)))return false;
                if(ReferenceEquals(i.Destination,local)){written=true;break;}
            }
            if(!written)foreach(var next in block.Successors)work.Push(next);
        }
        return true;
    }

    public static int Recover(MethodAnalysisContext method)
    {
        if(method.ControlFlowGraph is not { } cfg)return 0;
        if(!cfg.Instructions.Any(i=>i is {OpCode:OpCode.Move,NativeReadSize:1,
            Operands:[_,MemoryOperand {Addend:var depthAddend}]} && depthAddend==RuntimeMetadataLayout.HierarchyDepthOf(method)))return 0;
        var count=0;
        foreach(var depth in cfg.Blocks.ToArray())
        {
            if(!cfg.Blocks.Contains(depth) || depth.Successors.Count!=2
                || depth.Instructions.LastOrDefault()?.OpCode!=OpCode.ConditionalJump)continue;
            var defs=cfg.Instructions.Where(i=>i.Destination is LocalVariable)
                .GroupBy(i=>(LocalVariable)i.Destination!).Where(g=>g.Count()==1)
                .ToDictionary(g=>g.Key,g=>g.Single());
            var match=InlineClassCastRecovery.TryMatch(depth,defs,RuntimeMetadataLayout.HierarchyDepthOf(method));
            if(match==null){Trace(method,depth,"no kernel match L"+InlineClassCastRecovery.MissLine+(InlineClassCastRecovery.MissLine==383?" "+InlineClassCastRecovery.MissDetail:""));continue;}
            if(match.Object is not LocalVariable {Type.IsValueType:false} source
                || source.Type is PointerTypeAnalysisContext or ByRefTypeAnalysisContext or RuntimeClassTypeAnalysisContext){Trace(method,depth,"source");continue;}
            // (BDSP fork) `this` of an instance method needs no null bypass: callers reach it through callvirt (null-checked),
            // and the native kernel loads [this] unconditionally anyway. Departure only for a null `this` (never in C#).
            var thisSource=!method.IsStatic && source.IsThis && !cfg.Instructions.Any(i=>ReferenceEquals(i.Destination,source));
            // (BDSP fork) or proven non-null where the test runs (a dominating guard): native dropped its null check, isinst
            // of a non-null object is the same test
            // (gap-eh round 5) or x null makes no difference: its failure is the select's null arm (R = 0) and what follows
            // dereferences R first - isinst's null there faults as the native kernel's [x] does (extras must be pure then)
            var nullFaultsFirst=false;
            if(!thisSource && !InlineClassCastRecovery.HasNullBypass(match,defs)
                && !DominatingReferenceGuardProof.NonNullAt(method,source,depth)
                && !(nullFaultsFirst=NullArmFaultsFirst(match,source) || FailureFaultsOnSource(match,source))){Trace(method,depth,$"no null bypass: failure b{match.Failure.ID} [{string.Join("; ",match.Failure.Instructions.Take(3))}] success b{match.Success.ID} [{string.Join("; ",match.Success.Instructions.Take(3))}] -> b{string.Join(",",match.Success.Successors.Select(b=>b.ID))} [{string.Join("; ",match.Success.Successors.FirstOrDefault()?.Instructions.Take(2) ?? [])}]");continue;}
            // (gap-battleui r4) a castclass whose match joins other ways in (EvCmd_OJIGI: the null bypasses of each source meet the
            // cast's match at `entity == null`): the slot block's copies of x for that join (r = x, the join's phi copy) get an
            // edge block of their own, the match's own success, where they read the cast's result
            if(match.Success.Predecessors.Count>1 && SplitMatchCopies(cfg,match,source))
            {
                defs=cfg.Instructions.Where(i=>i.Destination is LocalVariable).GroupBy(i=>(LocalVariable)i.Destination!).Where(g=>g.Count()==1)
                    .ToDictionary(g=>g.Key,g=>g.Single());
                if(InlineClassCastRecovery.TryMatch(depth,defs,RuntimeMetadataLayout.HierarchyDepthOf(method)) is not { } rematched){Trace(method,depth,"rematch");continue;}
                match=rematched;
            }
            var insertion=CheckInsertionBlock(method,match,source);
            if(insertion==null){Trace(method,depth,"insertion");continue;}
            SinkEdgeCopies(match,source);
            DropRepeatedConstantCopies(depth,match.Ancestor);
            var kernel=new HashSet<Block>{depth,match.Ancestor};
            // (BDSP fork) clang may schedule unrelated work into the depth block (`x._entity = this` before the test): the
            // kernel is the backward slice of the two conditional jumps; the rest stays in place, independent of it
            var slice=Slice(depth,match.Ancestor,out var extras,source);
            if(slice==null){Trace(method,depth,"extras depend on the kernel");continue;}
            if(nullFaultsFirst && extras.Any(i=>!UncheckedDepthClassTestRecovery.Pure(i))){Trace(method,depth,"effects before the null fault");continue;}
            var instructions=slice.Concat(match.Ancestor.Instructions).ToArray();
            if(instructions.Any(i=>ReferenceEquals(i.Destination,source)) || !PureKernelOf(instructions,RuntimeMetadataLayout.HierarchyDepthOf(method),shared:true)
                || match.Success.Instructions.Any(i=>i.OpCode==OpCode.Phi)
                || match.Failure.Instructions.Any(i=>i.OpCode==OpCode.Phi)){Trace(method,depth,"impure kernel or phi: "+string.Join("; ",instructions.Where(i=>i.OpCode is not (OpCode.Nop or OpCode.Move or OpCode.Add or OpCode.ShiftLeft or OpCode.CheckLess or OpCode.CheckGreaterOrEqual or OpCode.CheckEqual or OpCode.CheckNotEqual or OpCode.Not or OpCode.ConditionalJump)).Take(2))+" loads "+string.Join(",",instructions.Where(i=>i.OpCode==OpCode.Move && i.Operands.Count==2 && i.Operands[1] is MemoryOperand).Select(i=>((MemoryOperand)i.Operands[1]).Addend.ToString("X")+"/"+i.NativeReadSize))+" succphi "+match.Success.Instructions.Any(i=>i.OpCode==OpCode.Phi));continue;}
            var defined=instructions.Select(i=>i.Destination).OfType<LocalVariable>().ToArray();
            // (BDSP fork) the object's klass pointer (k = [source], 8 bytes) may be shared with a later sealed-type test
            // (k == typeof(X)): that one load stays in place for it; the rest of the kernel goes
            var klassLoad=slice.FirstOrDefault(i=>i is {OpCode:OpCode.Move,NativeReadSize:8,
                Operands:[LocalVariable,MemoryOperand {Addend:0,Index:null,Scale:0,Base:var klassBase}]} && ReferenceEquals(klassBase,source));
            // (gap-eh round 4) a type switch (`if (o is A) ... else if (o is B) ...`) loads o's class and its depth once for all
            // the tests: that depth load stays too (with the class load) when a later test reads it
            var depthLoad=klassLoad==null?null:slice.FirstOrDefault(i=>i is {OpCode:OpCode.Move,NativeReadSize:1,
                Operands:[LocalVariable,MemoryOperand {Addend:var depthAddend,Index:null,Scale:0,Base:var depthBase}]}
                && depthAddend==RuntimeMetadataLayout.HierarchyDepthOf(method) && ReferenceEquals(depthBase,klassLoad.Destination));
            var keepDepth=depthLoad!=null && cfg.Blocks.Where(b=>!kernel.Contains(b)).SelectMany(b=>b.Instructions)
                .Any(i=>i.Operands.Any(o=>Contains(o,(LocalVariable)depthLoad.Destination!)));
            if(klassLoad!=null && (keepDepth || cfg.Blocks.Where(b=>!kernel.Contains(b)).SelectMany(b=>b.Instructions)
                    .Any(i=>i.Operands.Any(o=>Contains(o,(LocalVariable)klassLoad.Destination!)))))
            {
                defined=defined.Where(l=>!ReferenceEquals(l,klassLoad.Destination)).ToArray();
                extras.Insert(0,klassLoad);
                if(keepDepth)
                {
                    defined=defined.Where(l=>!ReferenceEquals(l,depthLoad!.Destination)).ToArray();
                    extras.Insert(1,depthLoad!);
                }
            }
            // (gap-battleui r4) T's class handle (`k_T = typeof(T)`) shared with a later test of the same type (two castclass kernels
            // in a row: ReturnState.StateUpdate's inlined `model` getters): a constant, its load stays in place for the other test
            foreach(var handle in slice.Concat(match.Ancestor.Instructions).Where(i=>i is {OpCode:OpCode.Move,Operands:[LocalVariable {Type:RuntimeClassTypeAnalysisContext},TypeAnalysisContext]}).ToArray())
            {
                var local=(LocalVariable)handle.Destination!;
                if(!cfg.Blocks.Where(b=>!kernel.Contains(b)).SelectMany(b=>b.Instructions).Any(i=>i.Operands.Any(o=>Contains(o,local))))continue;
                if(!slice.Contains(handle))continue;
                defined=defined.Where(l=>!ReferenceEquals(l,local)).ToArray();
                extras.Insert(0,handle);
            }
            if(cfg.Blocks.Where(b=>!kernel.Contains(b)).SelectMany(b=>b.Instructions).Concat(extras).SelectMany(i=>i.Operands)
                .Any(o=>defined.Any(l=>Contains(o,l))))
            {
                if(System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_CLASSTEST") is { } f && method.FullName.Contains(f))
                    foreach(var u in cfg.Blocks.Where(b=>!kernel.Contains(b)).SelectMany(b=>b.Instructions).Concat(extras)
                        .Where(i=>i.Operands.Any(o=>defined.Any(l=>Contains(o,l)))).Take(3))
                        Trace(method,depth,"kernel value used outside: "+u);
                else Trace(method,depth,"kernel value used outside");
                continue;
            }
            var bypass=new HashSet<Block>();var pending=new Queue<Block>();pending.Enqueue(cfg.EntryBlock);
            while(pending.TryDequeue(out var block))
            {
                if(ReferenceEquals(block,match.Success) || !bypass.Add(block))continue;
                foreach(var next in block.Successors)pending.Enqueue(next);
            }
            var result=new LocalVariable("isinst_"+depth.ID,new(null,"isinst_"+depth.ID),match.Target);
            var flag=new LocalVariable("isinst_null_"+depth.ID,new(null,"isinst_null_"+depth.ID),method.AppContext.SystemTypes.SystemBooleanType);
            method.Locals.Add(result);method.Locals.Add(flag);
            var index=depth.Instructions.Last().Index;
            var managedCheck=new Instruction(index,OpCode.IsInst,result,match.Target,source);
            depth.Instructions=[..extras,new(index,OpCode.CheckEqual,flag,result,new Immediate(0)),
                new(index,OpCode.ConditionalJump,match.Failure,flag)];
            if(ReferenceEquals(insertion,depth))depth.Instructions.Insert(extras.Count,managedCheck);
            else insertion.Instructions.Insert(insertion.Instructions.Count-1,managedCheck);
            cfg.RemoveEdge(depth,match.Ancestor);
            foreach(var next in match.Ancestor.Successors.ToArray())cfg.RemoveEdge(match.Ancestor,next);
            depth.Successors.Add(match.Success);match.Success.Predecessors.Add(depth);
            cfg.RemoveUnreachableBlocks();
            foreach(var block in cfg.Blocks.Where(b=>!bypass.Contains(b)))
                foreach(var instruction in block.Instructions)
                    for(var n=0;n<instruction.Operands.Count;n++)
                        if(!(instruction.Operands[n] is LocalVariable && ReferenceEquals(instruction.Operands[n],instruction.Destination)))
                            instruction.SetOperand(n,InlineClassCastRecovery.Replace(instruction.Operands[n],source,result));
            depth.CalculateBlockType();count++;
        }
        if(count>0)
        {
            // (BDSP fork) as InlineClassCastRecovery / SelectClassTestRecovery do: the tested result's member accesses
            // ([isinst + 0x30]) resolve against the tested type only now; their loaded values take the field types
            MetadataResolver.ResolveFieldOffsets(method);
            LateFieldLoadTyping.Run(method);
            DeadCodeEliminator.Run(cfg);
        }
        return count;
    }

    // (gap-memory r20) `x as T` whose depth failure clang gave its own copy of the null arm's tail (EvDataManager.ScriptStartCheck:
    // depth: if (k.depth < T.depth) goto F; ancestor: csel R = slot == T ? x : null (arms S / N joining J); F: R = null and the
    // copies J makes, on to J's successor). When F's path and N's path - blocks of plain local/constant moves, one successor each -
    // end at the same block with every local they write holding the same value, F is N: the depth failure goes to N (the
    // kernel then has both "not an instance" edges on one block)
    private static void UnifyDepthFailures(MethodAnalysisContext method)
    {
        if(method.ControlFlowGraph is not { } cfg)return;
        foreach(var depth in cfg.Blocks.ToArray())
        {
            if(depth.Successors.Count!=2 || depth.Successors.Distinct().Count()!=2
               || depth.Instructions.LastOrDefault() is not {OpCode:OpCode.ConditionalJump,Operands:[Block jumpTarget,LocalVariable condition]})continue;
            var defs=depth.Instructions.Where(i=>i.Destination is LocalVariable).GroupBy(i=>(LocalVariable)i.Destination!).ToDictionary(g=>g.Key,g=>g.Last());
            var inverted=false;IOperand current=condition;Instruction? compare=null;
            for(var n=0;n<8 && current is LocalVariable c && defs.TryGetValue(c,out var d);n++)
            {
                if(d is {OpCode:OpCode.Not,Operands:[_,LocalVariable inner]}){inverted=!inverted;current=inner;continue;}
                compare=d;break;
            }
            if(compare is not {OpCode:OpCode.CheckLess or OpCode.CheckGreaterOrEqual,Operands:[_,LocalVariable first,LocalVariable second]}
               || !defs.TryGetValue(first,out var firstLoad) || !defs.TryGetValue(second,out var secondLoad)
               || firstLoad is not {OpCode:OpCode.Move,NativeReadSize:1,Operands:[_,MemoryOperand {Addend:var a1}]} || a1!=RuntimeMetadataLayout.HierarchyDepthOf(method)
               || secondLoad is not {OpCode:OpCode.Move,NativeReadSize:1,Operands:[_,MemoryOperand {Addend:var a2}]} || a2!=RuntimeMetadataLayout.HierarchyDepthOf(method))continue;
            var failure=(compare.OpCode==OpCode.CheckLess)!=inverted?jumpTarget:depth.Successors.Single(b=>!ReferenceEquals(b,jumpTarget));
            var ancestor=depth.Successors.Single(b=>!ReferenceEquals(b,failure));
            if(ancestor.Predecessors.Count!=1 || ancestor.Successors.Count!=2 || ancestor.Successors.Contains(failure)
               || ancestor.Instructions.LastOrDefault() is not {OpCode:OpCode.ConditionalJump,Operands:[Block ancestorTarget,LocalVariable ancestorCondition]})continue;
            // the ancestor's mismatch arm: slot != T jumps there, slot == T falls elsewhere (through Nots)
            var adefs=ancestor.Instructions.Where(i=>i.Destination is LocalVariable).GroupBy(i=>(LocalVariable)i.Destination!).ToDictionary(g=>g.Key,g=>g.Last());
            var ainverted=false;current=ancestorCondition;Instruction? equality=null;
            for(var n=0;n<8 && current is LocalVariable c && adefs.TryGetValue(c,out var d);n++)
            {
                if(d is {OpCode:OpCode.Not,Operands:[_,LocalVariable inner]}){ainverted=!ainverted;current=inner;continue;}
                equality=d;break;
            }
            if(equality is not {OpCode:OpCode.CheckEqual or OpCode.CheckNotEqual,Operands:[_,LocalVariable slot,_]}
               || !adefs.TryGetValue(slot,out var slotLoad) || slotLoad is not {OpCode:OpCode.Move,Operands:[_,MemoryOperand {Addend:-8}]})continue;
            var mismatch=(equality.OpCode==OpCode.CheckNotEqual)!=ainverted?ancestorTarget:ancestor.Successors.Single(b=>!ReferenceEquals(b,ancestorTarget));
            if(ReferenceEquals(mismatch,failure) || !SamePlainPath(failure,mismatch,depth))continue;
            // redirect the failure edge (in place: the successor's position is the fall-through's)
            var at=depth.Successors.IndexOf(failure);
            depth.Successors[at]=mismatch;
            failure.Predecessors.Remove(depth);mismatch.Predecessors.Add(depth);
            if(ReferenceEquals(jumpTarget,failure))depth.Instructions[^1].SetOperand(0,mismatch);
            Trace(method,depth,$"depth failure b{failure.ID} unified with the mismatch arm b{mismatch.ID}");
        }
        cfg.RemoveUnreachableBlocks();
    }

    // the two paths of plain moves (local <- local / constant; a block with one successor each) end at the same block, every
    // local written on either holding the same value (a constant, or a local's value from before both paths); neither path may
    // pass through `avoid`
    private static bool SamePlainPath(Block a,Block b,Block avoid)
    {
        static (Block End,Dictionary<LocalVariable,IOperand> Env)? Run(Block start,Block avoid)
        {
            var env=new Dictionary<LocalVariable,IOperand>();var block=start;var seen=new HashSet<Block>();
            while(true)
            {
                if(!seen.Add(block) || ReferenceEquals(block,avoid))return null;
                var plain=block.Successors.Count==1 && block.Instructions.All(i=>i.OpCode is OpCode.Nop or OpCode.Jump
                    || i is {OpCode:OpCode.Move,Operands:[LocalVariable,LocalVariable or Immediate]});
                if(!plain)return (block,env);
                foreach(var i in block.Instructions.Where(i=>i.OpCode==OpCode.Move))
                {
                    var to=(LocalVariable)i.Operands[0];
                    var value=i.Operands[1] is LocalVariable from && env.TryGetValue(from,out var known)?known:i.Operands[1];
                    env[to]=value;
                }
                block=block.Successors[0];
            }
        }
        if(Run(a,avoid) is not var (endA,envA) || Run(b,avoid) is not var (endB,envB) || !ReferenceEquals(endA,endB))return false;
        static bool Same(IOperand x,IOperand y)=>x switch
        {
            Immediate ix=>y is Immediate iy && ix.Value==iy.Value,
            _=>ReferenceEquals(x,y),
        };
        foreach(var local in envA.Keys.Concat(envB.Keys).Distinct())
        {
            var va=envA.TryGetValue(local,out var x)?x:local;
            var vb=envB.TryGetValue(local,out var y)?y:local;
            if(!Same(va,vb))return false;
        }
        return true;
    }

    // (gap-memory r20) `n -= x is T ? 1 : 0` (UIManager.IsFieldOpenMenu: `if (w is A || w is B) count--`, the B test lowered to a
    // value): the hierarchy-slot compare is not a branch but a flag (cset) consumed by `n = n - z` / `n = n + z`:
    //
    //   D: if (klass(x).depth < T.depth) goto F
    //   A: z = klass(x).hierarchy[T.depth-1] == T; n -= z; <rest>          (A's only predecessor is D)
    //
    // x proven non-null at D. `z = x isinst T != null` is the whole test; it is false on the depth failure too, so D can go to A
    // unconditionally (z computed in D) when A with z = 0 does exactly what F does: A's instructions without the kernel and
    // without the `n -= z` updates (identities at z = 0) equal F's, one for one (block-local temporaries matched up, a
    // compare-and-branch pair may be the negated one with its targets swapped), and A and F have the same successors.
    private static int ValueTests(MethodAnalysisContext method)
    {
        if(method.ControlFlowGraph is not { } cfg)return 0;
        var count=0;
        foreach(var depth in cfg.Blocks.ToArray())
        {
            if(!cfg.Blocks.Contains(depth) || depth.Successors.Count!=2 || depth.Successors.Distinct().Count()!=2
               || depth.Instructions.LastOrDefault() is not {OpCode:OpCode.ConditionalJump,Operands:[Block jumpTarget,LocalVariable condition]})continue;
            var defs=cfg.Instructions.Where(i=>i.Destination is LocalVariable)
                .GroupBy(i=>(LocalVariable)i.Destination!).Where(g=>g.Count()==1).ToDictionary(g=>g.Key,g=>g.Single());
            IOperand Resolve(IOperand value)
            {
                var seen=new HashSet<LocalVariable>();
                while(value is LocalVariable local && seen.Add(local) && defs.TryGetValue(local,out var d)
                      && d is {OpCode:OpCode.Move,Operands:[_,var source]})value=source;
                return value;
            }
            // the branch condition through Not chains to a depth compare in D
            var inverted=false;IOperand current=condition;Instruction? compare=null;
            for(var n=0;n<8 && current is LocalVariable c && defs.TryGetValue(c,out var d) && depth.Instructions.Contains(d);n++)
            {
                if(d is {OpCode:OpCode.Not,Operands:[_,LocalVariable inner]}){inverted=!inverted;current=inner;continue;}
                if(d is {OpCode:OpCode.Move,Operands:[_,LocalVariable copy]}){current=copy;continue;}
                compare=d;break;
            }
            if(compare is not {OpCode:OpCode.CheckLess or OpCode.CheckGreaterOrEqual,Operands:[_,var first,var second]})continue;
            var failure=(compare.OpCode==OpCode.CheckLess)!=inverted?jumpTarget:depth.Successors.Single(b=>!ReferenceEquals(b,jumpTarget));
            var ancestor=depth.Successors.Single(b=>!ReferenceEquals(b,failure));
            if(Resolve(first) is not MemoryOperand {Addend:var objectDepth,Index:null,Base:LocalVariable klass}
               || Resolve(second) is not MemoryOperand {Addend:var targetDepth,Index:null,Base:{ } targetClass}
               || objectDepth!=RuntimeMetadataLayout.HierarchyDepthOf(method) || targetDepth!=RuntimeMetadataLayout.HierarchyDepthOf(method)
               || Resolve(klass) is not MemoryOperand {Addend:0,Index:null,Base:LocalVariable source}
               || source.Type is not {IsValueType:false} || source.Type is PointerTypeAnalysisContext or ByRefTypeAnalysisContext or RuntimeClassTypeAnalysisContext)continue;
            var target=ClassOf(targetClass) ?? ClassOf(Resolve(targetClass));
            if(target==null || target.IsValueType || target.IsInterface)continue;
            if(ancestor.Predecessors.Count!=1 || ReferenceEquals(ancestor,depth) || ReferenceEquals(failure,depth) || ReferenceEquals(failure,ancestor)
               || ancestor.Instructions.Any(i=>i.OpCode==OpCode.Phi) || failure.Instructions.Any(i=>i.OpCode==OpCode.Phi))continue;
            // the hierarchy-slot kernel in A: h = [k + C8]; p = h + (dT << 3) (any order); slot = [p - 8]; z = slot == T
            var depthLocal=second as LocalVariable;
            Instruction? equality=null;
            foreach(var i in ancestor.Instructions)
            {
                if(i is not {OpCode:OpCode.CheckEqual,Destination:LocalVariable,Operands:[_,LocalVariable slotValue,var expected]})continue;
                if(!ReferenceEquals(ClassOf(expected) ?? ClassOf(Resolve(expected)),target))continue;
                if(!defs.TryGetValue(slotValue,out var slotLoad) || slotLoad is not {OpCode:OpCode.Move,NativeReadSize:8,Operands:[_,MemoryOperand {Addend:-8,Index:null,Base:LocalVariable slotAddress}]}
                   || !defs.TryGetValue(slotAddress,out var add) || add is not {OpCode:OpCode.Add,Operands:[_,LocalVariable addA,LocalVariable addB]})continue;
                bool IsHierarchy(LocalVariable l)=>defs.TryGetValue(l,out var h) && h is {OpCode:OpCode.Move,NativeReadSize:8,Operands:[_,MemoryOperand {Addend:0xC8,Index:null,Base:LocalVariable hb}]}
                    && ReferenceEquals(hb,klass);
                bool IsScaledDepth(LocalVariable l)=>defs.TryGetValue(l,out var sh) && sh is {OpCode:OpCode.ShiftLeft,Operands:[_,LocalVariable shifted,Immediate {Value:3}]}
                    && (ReferenceEquals(shifted,depthLocal) || Resolve(shifted) is MemoryOperand {Addend:var a,Base:{ } b} && a==RuntimeMetadataLayout.HierarchyDepthOf(method)
                        && ReferenceEquals(ClassOf(b) ?? ClassOf(Resolve(b)),target));
                if(!(IsHierarchy(addA) && IsScaledDepth(addB) || IsHierarchy(addB) && IsScaledDepth(addA)))continue;
                equality=i;break;
            }
            if(equality==null){Trace(method,depth,"value test: no hierarchy compare in b"+ancestor.ID);continue;}
            var flag=(LocalVariable)equality.Destination!;
            // the kernel: the compare's backward slice inside A (only pure loads / arithmetic, used by nothing else)
            var kernel=new HashSet<Instruction>{equality};var work=new Stack<Instruction>();work.Push(equality);
            while(work.TryPop(out var k))
                foreach(var o in k.Operands.Skip(1))
                    foreach(var l in o switch {LocalVariable lv=>[lv],MemoryOperand {Base:var mb,Index:var mi}=>new[]{mb,mi}.OfType<LocalVariable>().ToArray(),_=>[]})
                        if(defs.TryGetValue(l,out var def) && ancestor.Instructions.Contains(def) && kernel.Add(def))work.Push(def);
            var kernelLocals=kernel.Select(i=>i.Destination).OfType<LocalVariable>().ToHashSet();
            if(kernel.Any(i=>i.OpCode is not (OpCode.Move or OpCode.Add or OpCode.ShiftLeft or OpCode.CheckEqual or OpCode.NumericConvert)))continue;
            static bool ReadsLocal(Instruction i,LocalVariable l)=>i.Operands.Where((o,n)=>!(n==0 && ReferenceEquals(o,i.Destination))).Any(o=>Contains(o,l));
            if(cfg.Instructions.Where(i=>!kernel.Contains(i)).Any(i=>kernelLocals.Any(l=>!ReferenceEquals(l,flag) && ReadsLocal(i,l))))continue;
            // the flag's uses: n = n - z / n = n + z / n = z + n in A only (identities at z = 0)
            var updates=new HashSet<Instruction>();var bad=false;
            // (gap-memory r23) or `return z` closing A (`return x is T` lowered to cset: KinomiWork's Where lambda), `return 0` at z = 0
            var returns=new HashSet<Instruction>();
            foreach(var i in cfg.Instructions.Where(i=>!kernel.Contains(i) && ReadsLocal(i,flag)))
            {
                if(ancestor.Instructions.Contains(i) && i is {OpCode:OpCode.Return,Operands:[LocalVariable returned]} && ReferenceEquals(returned,flag)
                   && ReferenceEquals(ancestor.Instructions.Last(),i))
                {returns.Add(i);continue;}
                if(ancestor.Instructions.Contains(i) && i is {OpCode:OpCode.Subtract,Destination:LocalVariable sd,Operands:[_,LocalVariable sa,LocalVariable sz]}
                   && ReferenceEquals(sd,sa) && ReferenceEquals(sz,flag)
                   || ancestor.Instructions.Contains(i) && i is {OpCode:OpCode.Add,Destination:LocalVariable ad,Operands:[_,LocalVariable a1,LocalVariable a2]}
                   && (ReferenceEquals(ad,a1) && ReferenceEquals(a2,flag) || ReferenceEquals(ad,a2) && ReferenceEquals(a1,flag)))
                    updates.Add(i);
                else {bad=true;break;}
            }
            if(bad || updates.Count==0 && returns.Count==0){Trace(method,depth,"value test: flag used otherwise");continue;}
            var rest=ancestor.Instructions.Where(i=>!kernel.Contains(i) && !updates.Contains(i) && i.OpCode!=OpCode.Nop)
                .Select(i=>returns.Contains(i)?new Instruction(i.Index,OpCode.Return,new Immediate(0)):i).ToList();
            var other=failure.Instructions.Where(i=>i.OpCode!=OpCode.Nop).ToList();
            if(!SameTail(cfg,rest,ancestor,other,failure)){Trace(method,depth,$"value test: b{ancestor.ID} at z = 0 is not b{failure.ID}: [{string.Join("; ",rest)}] -> {string.Join(",",ancestor.Successors.Select(x=>x.ID))} vs [{string.Join("; ",other)}] -> {string.Join(",",failure.Successors.Select(x=>x.ID))}");continue;}
            if(!DominatingReferenceGuardProof.NonNullAt(method,source,depth)){Trace(method,depth,"value test: source not proven non-null");continue;}
            // rewrite: z' = (x isinst T) != null in D, D -> A always, the kernel goes
            var result=new LocalVariable("isinst_v"+depth.ID,new(null,"isinst_v"+depth.ID),target);
            var test=new LocalVariable("isinst_flag_"+depth.ID,new(null,"isinst_flag_"+depth.ID),method.AppContext.SystemTypes.SystemBooleanType);
            method.Locals.Add(result);method.Locals.Add(test);
            var jump=depth.Instructions.Last();var index=jump.Index;
            depth.Instructions.RemoveAt(depth.Instructions.Count-1);
            depth.Instructions.Add(new Instruction(index,OpCode.IsInst,result,target,source));
            depth.Instructions.Add(new Instruction(index,OpCode.CheckNotEqual,test,result,new Immediate(0)));
            depth.Instructions.Add(new Instruction(index,OpCode.Jump,ancestor));
            cfg.RemoveEdge(depth,failure);
            ancestor.Instructions.RemoveAll(i=>kernel.Contains(i));
            foreach(var u in updates)
                for(var n=1;n<u.Operands.Count;n++)
                    if(ReferenceEquals(u.Operands[n],flag))u.SetOperand(n,test);
            foreach(var r in returns)r.SetOperand(0,test);
            depth.CalculateBlockType();
            count++;
        }
        if(count>0)DeadCodeEliminator.Run(cfg);
        return count;
    }

    private static TypeAnalysisContext? ClassOf(IOperand value)=>value switch
    {
        LocalVariable {Type:RuntimeClassTypeAnalysisContext runtime}=>runtime.RepresentedType,
        RuntimeClassTypeAnalysisContext runtime=>runtime.RepresentedType,
        TypeAnalysisContext type when type is not (RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext)=>type,
        _=>null
    };

    // two instruction runs that do the same: same opcodes and operands, a local written in one run and read nowhere outside
    // its block matched to the other run's local at the same position; the closing branches the same (or one compare negated
    // with the branch targets swapped); same successors
    private static bool SameTail(ISILControlFlowGraph cfg,List<Instruction> a,Block aBlock,List<Instruction> b,Block bBlock)
    {
        if(a.Count!=b.Count || a.Count==0 || aBlock.Successors.Distinct().Count()!=bBlock.Successors.Distinct().Count()
           || aBlock.Successors.Any(s=>!bBlock.Successors.Contains(s)))return false;
        bool LocalTemp(LocalVariable l,Block home)=>cfg.Blocks.Where(x=>!ReferenceEquals(x,home)).SelectMany(x=>x.Instructions)
            .All(i=>!ReferenceEquals(i.Destination,l) && !i.Operands.Any(o=>Contains(o,l)));
        var map=new Dictionary<LocalVariable,LocalVariable>();var negated=new HashSet<LocalVariable>();
        bool SameOperand(IOperand x,IOperand y)
        {
            switch(x,y)
            {
                case (LocalVariable lx,LocalVariable ly):
                    return map.TryGetValue(lx,out var m)?ReferenceEquals(m,ly):ReferenceEquals(lx,ly);
                case (Immediate ix,Immediate iy):return ix.Value==iy.Value;
                case (MemoryOperand mx,MemoryOperand my):
                    return mx.Addend==my.Addend && mx.Scale==my.Scale && (mx.Base==null)==(my.Base==null) && (mx.Index==null)==(my.Index==null)
                        && (mx.Base==null || SameOperand(mx.Base,my.Base!)) && (mx.Index==null || SameOperand(mx.Index,my.Index!));
                case (Block bx,Block by):return ReferenceEquals(bx,by);
                default:return ReferenceEquals(x,y) || x is not (LocalVariable or MemoryOperand or FieldReference or ArrayAccess or ArrayLength or AddressOf) && Equals(x,y);
            }
        }
        static OpCode? Negation(OpCode op)=>op switch
        {
            OpCode.CheckEqual=>OpCode.CheckNotEqual, OpCode.CheckNotEqual=>OpCode.CheckEqual,
            OpCode.CheckLess=>OpCode.CheckGreaterOrEqual, OpCode.CheckGreaterOrEqual=>OpCode.CheckLess,
            OpCode.CheckGreater=>OpCode.CheckLessOrEqual, OpCode.CheckLessOrEqual=>OpCode.CheckGreater, _=>null
        };
        for(var n=0;n<a.Count;n++)
        {
            var x=a[n];var y=b[n];
            var last=n==a.Count-1;
            if(last && x.OpCode==OpCode.ConditionalJump && y.OpCode==OpCode.ConditionalJump)
            {
                if(x.Operands is not [Block xt,LocalVariable xc] || y.Operands is not [Block yt,LocalVariable yc])return false;
                var xf=aBlock.Successors.FirstOrDefault(s=>!ReferenceEquals(s,xt));var yf=bBlock.Successors.FirstOrDefault(s=>!ReferenceEquals(s,yt));
                if(xf==null || yf==null)return false;
                if(map.TryGetValue(xc,out var mc) && ReferenceEquals(mc,yc))
                    return negated.Contains(xc)?ReferenceEquals(xt,yf) && ReferenceEquals(xf,yt):ReferenceEquals(xt,yt) && ReferenceEquals(xf,yf);
                return ReferenceEquals(xc,yc) && ReferenceEquals(xt,yt) && ReferenceEquals(xf,yf);
            }
            var negate=false;
            if(x.OpCode!=y.OpCode)
            {
                if(Negation(x.OpCode)!=y.OpCode || x.Destination is not LocalVariable)return false;
                negate=true;
            }
            if(x.Operands.Count!=y.Operands.Count)return false;
            var start=0;
            if(x.Destination is LocalVariable dx && y.Destination is LocalVariable dy && x.Operands.Count>0 && ReferenceEquals(x.Operands[0],dx) && ReferenceEquals(y.Operands[0],dy))
            {
                start=1;
                if(!ReferenceEquals(dx,dy))
                {
                    if(!LocalTemp(dx,aBlock) || !LocalTemp(dy,bBlock) || map.ContainsKey(dx))return false;
                    map[dx]=dy;
                    if(negate)negated.Add(dx);
                }
                else if(negate)return false;
            }
            else if(negate)return false;
            for(var o=start;o<x.Operands.Count;o++)
                if(!SameOperand(x.Operands[o],y.Operands[o]))return false;
            // a negated flag may only feed the closing branch
            if(negate && a.Skip(n+1).Take(a.Count-n-2).Any(i=>i.Operands.Any(op=>Contains(op,(LocalVariable)x.Destination!))))return false;
            if(last)return x.OpCode is OpCode.Jump or OpCode.Return && true;
        }
        return a.Last().OpCode is not (OpCode.ConditionalJump);
    }

    // (gap-eh round 7) `if (x is T && y != null)`: clang puts the second test (y != null, no memory access) between the depth
    // test and the hierarchy-slot test, all three failing to one block. Both are pure and conjoined, so their order does not
    // matter: the slot test moves up next to the depth test (the kernel the matcher wants), the guard after it.
    private static void SwapHoistedGuards(MethodAnalysisContext method)
    {
        if(method.ControlFlowGraph is not { } cfg)return;
        static bool PureNoMemory(Instruction i)=>i.OpCode is OpCode.Nop or OpCode.Move or OpCode.Not or OpCode.CheckEqual or OpCode.CheckNotEqual
            or OpCode.CheckLess or OpCode.CheckGreater or OpCode.CheckLessOrEqual or OpCode.CheckGreaterOrEqual or OpCode.ConditionalJump or OpCode.Jump
            && i.Operands.All(o=>o is not (MemoryOperand or FieldReference or ArrayAccess)) && i.Destination is null or LocalVariable;
        static bool Pure(Instruction i)=>i.OpCode is OpCode.Nop or OpCode.Move or OpCode.Not or OpCode.Add or OpCode.ShiftLeft or OpCode.NumericConvert
            or OpCode.CheckEqual or OpCode.CheckNotEqual or OpCode.ConditionalJump or OpCode.Jump && i.Destination is null or LocalVariable;
        static IEnumerable<LocalVariable> Written(Block b)=>b.Instructions.Select(i=>i.Destination).OfType<LocalVariable>();
        static bool ReadsAny(Block b,HashSet<LocalVariable> locals)=>b.Instructions.Any(i=>i.Operands.Where((o,n)=>!(n==0 && ReferenceEquals(o,i.Destination)))
            .Any(o=>locals.Any(l=>Contains(o,l))));
        foreach(var depth in cfg.Blocks.ToArray())
        {
            if(depth.Successors.Count!=2 || depth.Instructions.LastOrDefault()?.OpCode!=OpCode.ConditionalJump
               || !depth.Instructions.Any(i=>i is {OpCode:OpCode.Move,NativeReadSize:1,Operands:[_,MemoryOperand {Addend:var a}]} && a==RuntimeMetadataLayout.HierarchyDepthOf(method)))continue;
            foreach(var guard in depth.Successors.ToArray())
            {
                var fail=depth.Successors.First(b=>!ReferenceEquals(b,guard));
                if(guard.Predecessors.Count!=1 || guard.Successors.Count!=2 || !guard.Successors.Contains(fail)
                   || guard.Instructions.LastOrDefault() is not {OpCode:OpCode.ConditionalJump} || !guard.Instructions.All(PureNoMemory))continue;
                var slot=guard.Successors.First(b=>!ReferenceEquals(b,fail));
                if(ReferenceEquals(slot,fail) || slot.Predecessors.Count!=1 || slot.Successors.Count!=2 || !slot.Successors.Contains(fail)
                   || slot.Instructions.LastOrDefault() is not {OpCode:OpCode.ConditionalJump} || !slot.Instructions.All(Pure)
                   || !slot.Instructions.Any(i=>i is {OpCode:OpCode.Move,Operands:[_,MemoryOperand {Addend:-8}]})
                   || !slot.Instructions.Any(i=>i is {OpCode:OpCode.Move,Operands:[_,MemoryOperand {Addend:0xC8}]}))continue;
                var match=slot.Successors.First(b=>!ReferenceEquals(b,fail));
                if(ReferenceEquals(match,guard) || ReferenceEquals(match,slot) || ReferenceEquals(match,depth))continue;
                // independent: neither reads what the other writes
                var guardWrites=Written(guard).ToHashSet();var slotWrites=Written(slot).ToHashSet();
                if(ReadsAny(slot,guardWrites) || ReadsAny(guard,slotWrites))continue;
                // the shared failure sees the same values either way: it reads neither's temporaries
                var both=guardWrites.Concat(slotWrites).ToHashSet();
                if(ReadsAny(fail,both))continue;
                var slotInstructions=slot.Instructions;var guardInstructions=guard.Instructions;
                guard.Instructions=slotInstructions;slot.Instructions=guardInstructions;
                // now `guard` holds the slot test (fail / match -> slot), `slot` the null guard (fail / guard -> match)
                foreach(var i in guard.Instructions)for(var n=0;n<i.Operands.Count;n++)if(ReferenceEquals(i.Operands[n],match))i.SetOperand(n,slot);
                foreach(var i in slot.Instructions)for(var n=0;n<i.Operands.Count;n++)if(ReferenceEquals(i.Operands[n],slot))i.SetOperand(n,match);
                guard.CalculateBlockType();slot.CalculateBlockType();
                break;
            }
        }
    }

    // (gap-eh round 9) or the failure path's first operation (through plain jumps) dereferences x itself: isinst's null goes
    // there and faults there, as the native kernel's [x] does (Timeup: `if (w is UIWindow u) u.onClosed = null; w.CloseWindow()`)
    private static bool FailureFaultsOnSource(InlineClassCastRecovery.Match match,LocalVariable source)
    {
        var block=match.Failure;var seen=new HashSet<Block>();
        while(seen.Add(block) && seen.Count<8)
        {
            foreach(var i in block.Instructions)
            {
                if(i.OpCode==OpCode.Nop)continue;
                if(i.OpCode==OpCode.Jump && block.Successors.Count==1)break;
                if(i.OpCode is OpCode.Call or OpCode.CallVoid)
                {
                    var receiver=i.OpCode==OpCode.Call?2:1;
                    return i.NativeVirtualDispatch && i.Operands.Count>receiver && i.Operands[0] is MethodAnalysisContext {IsStatic:false}
                        && ReferenceEquals(i.Operands[receiver],source);
                }
                if(i.OpCode!=OpCode.Move)return false;
                return i.Operands.Any(o=>o is MemoryOperand {Base:LocalVariable b} && ReferenceEquals(b,source)
                    || o is FieldReference {Parent:null,Field.IsStatic:false} f && ReferenceEquals(f.Local,source));
            }
            if(block.Successors.Count!=1)return false;
            block=block.Successors[0];
        }
        return false;
    }

    // the failure is `R = 0` straight to a join the success arm (`R = x`) also goes to, and the join dereferences R first
    private static bool NullArmFaultsFirst(InlineClassCastRecovery.Match match,LocalVariable source)
    {
        static (LocalVariable R,IOperand V,Block To)? Arm(Block arm)
        {
            if(arm.Successors.Count!=1)return null;
            var real=arm.Instructions.Where(i=>i.OpCode!=OpCode.Nop).ToList();
            if(real.Count==2 && real[1].OpCode==OpCode.Jump)real.RemoveAt(1);
            return real is [{OpCode:OpCode.Move,Operands:[LocalVariable r,var v]}] ? (r,v,arm.Successors[0]) : null;
        }
        return Arm(match.Failure) is {V:Immediate{Value:0}} zero && Arm(match.Success) is {} value
            && ReferenceEquals(zero.R,value.R) && ReferenceEquals(value.V,source) && ReferenceEquals(zero.To,value.To)
            && match.Failure.Predecessors.All(p=>ReferenceEquals(p,match.Depth)||ReferenceEquals(p,match.Ancestor))
            && UncheckedDepthClassTestRecovery.DereferencesFirst(zero.To,zero.R);
    }

    // A check result must be defined on EVERY incoming success path. A direct
    // null bypass may share success with the ancestor check: evaluate isinst/
    // castclass before that null branch (both preserve null), not just in the
    // non-null depth block. No arbitrary extra predecessor/phi is accepted.
    // (gap-memory r26) SSA destruction's phi copy `r = x` placed in the hierarchy-slot block (ReturnState.StateUpdate: the join
    // after `model as AIFureaiModel` reads r, which the null edge's copy block sets to x as well): the copy belongs to the edge into
    // success, so it moves to success's start when the failure blocks never read r, nothing after it in the slot block reads or
    // writes r or x, and every other way into success ends with the same copy (r = x, neither written after it) - then success
    // sets r to the value it already had on those ways, and the slot block holds only the kernel.
    // the slot block's trailing copies `r = x` (after its compare, read by no kernel instruction) when the failure only throws (the copy
    // is dead there): moved into a new block on the match edge
    private static bool SplitMatchCopies(ISILControlFlowGraph cfg,InlineClassCastRecovery.Match match,LocalVariable source)
    {
        var slot=match.Ancestor;
        if(match.Failure.Instructions.Where(i=>i.OpCode is not (OpCode.Nop or OpCode.Jump)).LastOrDefault() is not {OpCode:OpCode.Throw}
           || match.Failure.Instructions.Any(i=>i.IsCall) || slot.Successors.Count!=2 || !slot.Successors.Contains(match.Success)
           || slot.Instructions.LastOrDefault() is not {OpCode:OpCode.ConditionalJump} jump)return false;
        var copies=new List<Instruction>();
        for(var n=slot.Instructions.Count-2;n>=0;n--)
        {
            var i=slot.Instructions[n];
            if(i is not {OpCode:OpCode.Move,Operands:[LocalVariable r,LocalVariable x]} || !ReferenceEquals(x,source) || ReferenceEquals(r,source))break;
            if(slot.Instructions.Any(other=>!ReferenceEquals(other,i) && other.Operands.Any(o=>Contains(o,r))))break;
            copies.Insert(0,i);
        }
        if(copies.Count==0)return false;
        var edge=new Block{ID=cfg.Blocks.Max(b=>b.ID)+1,BlockType=BlockType.Fall};
        foreach(var c in copies)slot.Instructions.Remove(c);
        edge.Instructions.AddRange(copies);
        var success=match.Success;
        for(var k=0;k<slot.Successors.Count;k++)if(ReferenceEquals(slot.Successors[k],success))slot.Successors[k]=edge;
        var at=success.Predecessors.IndexOf(slot);success.Predecessors[at]=edge;
        edge.Predecessors.Add(slot);edge.Successors.Add(success);
        if(ReferenceEquals(jump.Operands[0],success))
        {
            jump.SetOperand(0,edge);
            edge.Instructions.Add(new Instruction(copies[^1].Index,OpCode.Jump,success));
        }
        else edge.Instructions.Add(new Instruction(copies[^1].Index,OpCode.Jump,success));
        cfg.Blocks.Add(edge);
        return true;
    }

    // (gap-battleui r4) a csel's constant copy repeated in the hierarchy-slot block: both test blocks set `r = c` for the shared failure
    // edge (BoxWindow.SetCursor: `v = 4f` before the depth branch and again before the slot branch). The slot block, entered only from
    // the depth block, sets r to the value it already holds when nothing between writes r: the repeat goes, and the depth block's copy
    // stays an extra beside the kernel
    private static void DropRepeatedConstantCopies(Block depth,Block slot)
    {
        if(slot.Predecessors is not [var only] || !ReferenceEquals(only,depth))return;
        for(var n=slot.Instructions.Count-2;n>=0;n--)
        {
            var repeat=slot.Instructions[n];
            if(repeat is not {OpCode:OpCode.Move,Destination:LocalVariable r,Operands:[_,var value]}
                || value is not (Immediate or FloatLiteral or DoubleLiteral or StringLiteral))continue;
            if(slot.Instructions.Take(n).Any(i=>ReferenceEquals(i.Destination,r)))continue;
            var last=depth.Instructions.FindLastIndex(i=>ReferenceEquals(i.Destination,r));
            if(last<0 || depth.Instructions[last] is not {OpCode:OpCode.Move,Operands:[_,var earlier]} || !earlier.Equals(value))continue;
            slot.Instructions.RemoveAt(n);
        }
    }

    private static void SinkEdgeCopies(InlineClassCastRecovery.Match match,LocalVariable source)
    {
        var ancestor=match.Ancestor.Instructions;
        if(match.Success.Instructions.Any(i=>i.OpCode==OpCode.Phi) || ReferenceEquals(match.Success,match.Ancestor)
            || ReferenceEquals(match.Success,match.Failure))return;
        foreach(var copy in ancestor.ToArray())
        {
            if(copy is not {OpCode:OpCode.Move,Operands:[LocalVariable r,LocalVariable from]} || !ReferenceEquals(from,source)
                || ReferenceEquals(r,source))continue;
            var at=ancestor.IndexOf(copy);
            if(ancestor.Skip(at+1).Any(i=>i.Operands.Any(o=>Contains(o,r)) || ReferenceEquals(i.Destination,source))
                || match.Failure.Instructions.Any(i=>i.Operands.Any(o=>Contains(o,r))))continue;
            var others=match.Success.Predecessors.Where(p=>!ReferenceEquals(p,match.Ancestor)).ToArray();
            if(others.Any(p=>p.Instructions.FindLastIndex(i=>i is {OpCode:OpCode.Move,Operands:[LocalVariable r2,LocalVariable f2]}
                    && ReferenceEquals(r2,r) && ReferenceEquals(f2,source)) is var k
                && (k<0 || p.Instructions.Skip(k+1).Any(i=>ReferenceEquals(i.Destination,r) || ReferenceEquals(i.Destination,source)))))continue;
            ancestor.Remove(copy);
            match.Success.Instructions.Insert(0,copy);
        }
    }

    internal static Block? CheckInsertionBlock(MethodAnalysisContext method,InlineClassCastRecovery.Match match,LocalVariable source)
    {
        if(match.Success.Predecessors.Count==1)
            return StableSource(method,source,match.Depth) || ReloadedAfter(method,match,source) || SettledBefore(method,source,match.Depth)?match.Depth:null;
        if(match.Depth.Predecessors.Count!=1 || match.Success.Predecessors.Count!=2)return null;
        var guard=match.Depth.Predecessors[0];
        // (gap-memory r26) the null edge may reach success through a block of copies of x only (SSA destruction's phi copy
        // `r = x` on that edge: ReturnState.StateUpdate's `model` cast) - x is null there, as the check's result would be
        var bypass=match.Success.Predecessors.FirstOrDefault(p=>!ReferenceEquals(p,match.Ancestor));
        if(!(bypass!=null && !ReferenceEquals(bypass,guard) && bypass.Predecessors.Count==1 && ReferenceEquals(bypass.Predecessors[0],guard)
            && bypass.Successors.Count==1 && ReferenceEquals(bypass.Successors[0],match.Success) && guard.Successors.Contains(bypass)
            && bypass.Instructions.All(i=>i.OpCode is OpCode.Nop or OpCode.Jump
                || i is {OpCode:OpCode.Move,Operands:[LocalVariable copy,LocalVariable from]} && ReferenceEquals(from,source) && !ReferenceEquals(copy,source))))
            bypass=guard;
        if(!match.Success.Predecessors.Contains(bypass) || !match.Success.Predecessors.Contains(match.Ancestor)
            || !guard.Successors.Contains(ReferenceEquals(bypass,guard)?match.Success:bypass) || !PureKernel(match,RuntimeMetadataLayout.HierarchyDepthOf(method))
            || !StableSource(method,source,guard))return null;
        return guard;
    }

    // (gap-eh r4, 2026-12-03) x with several definitions, none of them reachable from the test (a select merged before it:
    // `obj = asset as ScriptableObject; ... obj as SearchIndexData` - the first test's R = x / null / isinst arms all write x):
    // from the depth block on, x holds the one value the test reads, so isinst there and its result on the match side agree
    internal static bool SettledBefore(MethodAnalysisContext method,LocalVariable source,Block consumer)
    {
        if(method.ControlFlowGraph is not { } cfg || source.Type is not {IsValueType:false}
            || source.Type is PointerTypeAnalysisContext or ByRefTypeAnalysisContext or RuntimeClassTypeAnalysisContext)return false;
        var homes=cfg.Blocks.Where(b=>b.Instructions.Any(i=>ReferenceEquals(i.Destination,source))).ToHashSet();
        if(homes.Count==0 || homes.Contains(consumer))return false;
        var seen=new HashSet<Block>();var walk=new Queue<Block>(consumer.Successors);
        while(walk.TryDequeue(out var b))
        {
            if(!seen.Add(b))continue;
            if(homes.Contains(b) || ReferenceEquals(b,consumer))return false;
            foreach(var n in b.Successors)walk.Enqueue(n);
        }
        return true;
    }

    // (gap-eh round 9) x loaded in the depth block itself (`x = this.f` right before the test) and loaded again later on the
    // match side (Timeup reloads nowOpenWindow after `u.onClosed = null`): the test reads the depth block's value, and no read the
    // rewrite redirects to the isinst result can see a later load - after each other load, nothing only the match reaches reads x
    private static bool ReloadedAfter(MethodAnalysisContext method,InlineClassCastRecovery.Match match,LocalVariable source)
    {
        if(method.ControlFlowGraph is not { } cfg || method.ParameterLocals.Contains(source) || source.Type is not {IsValueType:false})return false;
        static bool Reads(Instruction i,LocalVariable l)=>i.Operands.Where((o,n)=>!(n==0 && ReferenceEquals(o,i.Destination))).Any(o=>Contains(o,l));
        var depth=match.Depth.Instructions;
        var local=depth.FindIndex(i=>ReferenceEquals(i.Destination,source));
        if(local<0 || depth.Skip(local+1).Any(i=>ReferenceEquals(i.Destination,source))
           || depth.FindIndex(i=>Reads(i,source)) is var firstRead && (firstRead>=0 && firstRead<local))return false;
        var bypass=new HashSet<Block>();var pending=new Queue<Block>();pending.Enqueue(cfg.EntryBlock);
        while(pending.TryDequeue(out var b)){ if(ReferenceEquals(b,match.Success) || !bypass.Add(b))continue; foreach(var n in b.Successors)pending.Enqueue(n); }
        foreach(var block in cfg.Blocks)
        {
            if(ReferenceEquals(block,match.Depth))continue;
            var at=block.Instructions.FindIndex(i=>ReferenceEquals(i.Destination,source));
            if(at<0)continue;
            // every other load sits where only the match goes, and what follows it there never reads x
            if(bypass.Contains(block) || block.Instructions.Skip(at+1).Any(i=>Reads(i,source)))return false;
            var seen=new HashSet<Block>();var walk=new Queue<Block>(block.Successors);
            while(walk.TryDequeue(out var b))
            {
                if(bypass.Contains(b) || !seen.Add(b))continue;
                if(b.Instructions.Any(i=>Reads(i,source)))return false;
                foreach(var n in b.Successors)walk.Enqueue(n);
            }
        }
        // the depth block's load dominates the test, so on the match side before any reload x is that value
        return true;
    }

    internal static bool StableSource(MethodAnalysisContext method,LocalVariable source,Block consumer,GraphSnapshot? snapshot=null)
    {
        if(source.Type is not {IsValueType:false}
            || source.Type is PointerTypeAnalysisContext or ByRefTypeAnalysisContext or RuntimeClassTypeAnalysisContext
            || method.ControlFlowGraph is not { } cfg)return false;
        // (BDSP 2026-12-02) the same answers from a snapshot of the unchanged graph (a pass proving many candidates)
        if(snapshot!=null)
        {
            var known=snapshot.DefinitionsOf(source);
            if(method.ParameterLocals.Contains(source))return known.Count==0;
            if(known.Count!=1 || !snapshot.SingleHome(known[0],out var home,out var at))return false;
            if(ReferenceEquals(home,consumer))return at<consumer.Instructions.Count-1;
            return snapshot.Dominance.Dominates(home,consumer);
        }
        var writes=cfg.Instructions.Where(i=>ReferenceEquals(i.Destination,source)).ToArray();
        if(method.ParameterLocals.Contains(source))return writes.Length==0;
        if(writes.Length!=1)return false;
        var blocks=cfg.Blocks.Where(b=>b.Instructions.Contains(writes[0])).ToArray();
        if(blocks.Length!=1)return false;
        if(ReferenceEquals(blocks[0],consumer))
            return consumer.Instructions.IndexOf(writes[0])<consumer.Instructions.Count-1;
        return new DominatorInfo(cfg).Dominates(blocks[0],consumer);
    }

    private static void Trace(MethodAnalysisContext method,Block depth,string why)
    {
        if(System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_CLASSTEST") is { } filter && method.FullName.Contains(filter))
            System.Console.Error.WriteLine($"classtest {method.FullName} b{depth.ID}: {why}");
    }

    // The depth block's instructions the two jumps depend on (plus its jump); the others come back in extras. Null when
    // an extra reads a slice value or the slice reads an extra's (they could not stay put independently).
    // (gap-eh round 9) keep: the tested object's own load in the depth block stays in place (before the isinst), not kernel
    private static List<Instruction>? Slice(Block depth,Block ancestor,out List<Instruction> extras,LocalVariable? keep=null)
    {
        extras=[];
        var needed=new HashSet<LocalVariable>();
        void Reads(Instruction i){foreach(var o in i.Sources)Collect(o);}
        void Collect(IOperand o)
        {
            switch(o)
            {
                case LocalVariable l: needed.Add(l); break;
                case MemoryOperand m: if(m.Base!=null)Collect(m.Base); if(m.Index!=null)Collect(m.Index); break;
            }
        }
        foreach(var i in ancestor.Instructions)Reads(i);
        var slice=new List<Instruction>();
        for(var n=depth.Instructions.Count-1;n>=0;n--)
        {
            var i=depth.Instructions[n];
            if(keep!=null && ReferenceEquals(i.Destination,keep) && n!=depth.Instructions.Count-1){extras.Insert(0,i);continue;}
            if(n==depth.Instructions.Count-1 || i.Destination is LocalVariable d && needed.Contains(d)){slice.Insert(0,i);Reads(i);}
            else extras.Insert(0,i);
        }
        var sliceDefined=slice.Select(i=>i.Destination).OfType<LocalVariable>().ToHashSet();
        var extraDefined=extras.Select(i=>i.Destination).OfType<LocalVariable>().ToHashSet();
        if(extras.Any(i=>i.OpCode==OpCode.Phi || i.Operands.Any(o=>!(o is LocalVariable && ReferenceEquals(o,i.Destination))
                && sliceDefined.Any(l=>Contains(o,l))))
            || extraDefined.Where(l=>!ReferenceEquals(l,keep)).Any(needed.Contains))return null;
        return slice;
    }

    internal static bool PureKernel(InlineClassCastRecovery.Match match,long hierarchyDepth)
        => PureKernelOf(match.Depth.Instructions.Concat(match.Ancestor.Instructions).ToArray(),hierarchyDepth);

    internal static bool PureKernelOf(Instruction[] instructions,long hierarchyDepth,bool shared=false)
    {
        if(instructions.Any(i=>i.OpCode is not (OpCode.Nop or OpCode.Move or OpCode.Add
                or OpCode.ShiftLeft or OpCode.CheckLess or OpCode.CheckGreaterOrEqual or OpCode.NumericConvert
                or OpCode.CheckEqual or OpCode.CheckNotEqual or OpCode.Not or OpCode.ConditionalJump)
                || i.Destination is MemoryOperand or FieldReference
                || i is {OpCode:OpCode.NumericConvert} && !(i.Operands is [LocalVariable,TypeAnalysisContext to,TypeAnalysisContext from,LocalVariable]
                    && InlineClassCastRecovery.IntegerWidth(to)>=4 && InlineClassCastRecovery.IntegerWidth(from)>=4))
            || instructions.Any(i=>i.Operands.Any(o=>o is not
                (LocalVariable or Immediate or TypeAnalysisContext or MemoryOperand or Block)
                || o is MemoryOperand && i.OpCode!=OpCode.Move)))return false;
        var loads=instructions.Where(i=>i.OpCode==OpCode.Move && i.Operands.Count==2 && i.Operands[1] is MemoryOperand).ToArray();
        // shared (a type switch): the object's class and depth may come from the first test's block (TryMatch resolved them)
        var klassLoads=loads.Count(i=>((MemoryOperand)i.Operands[1]).Addend==0 && i.NativeReadSize==8);
        var depthLoads=loads.Count(i=>((MemoryOperand)i.Operands[1]).Addend==hierarchyDepth && i.NativeReadSize==1);
        return loads.All(i=>i.Operands[1] is MemoryOperand {Index:null,Scale:0})
            && (shared ? klassLoads<=1 && depthLoads<=2 && depthLoads>=klassLoads && loads.Length==klassLoads+depthLoads+2
                : loads.Length==5 && klassLoads==1 && depthLoads==2)
            && loads.Count(i=>((MemoryOperand)i.Operands[1]).Addend==0xC8 && i.NativeReadSize==8)==1
            && loads.Count(i=>((MemoryOperand)i.Operands[1]).Addend==-8 && i.NativeReadSize==8)==1;
    }

    private static bool Contains(IOperand operand,LocalVariable local)=>operand switch
    {
        LocalVariable candidate=>ReferenceEquals(candidate,local),
        MemoryOperand m=>(m.Base!=null && Contains(m.Base,local)) || (m.Index!=null && Contains(m.Index,local)),
        FieldReference f=>ReferenceEquals(f.Local,local) || f.Parent!=null && Contains(f.Parent,local),
        AddressOf a=>Contains(a.Target,local),ArrayAccess a=>ReferenceEquals(a.Array,local) || Contains(a.Index,local),
        ArrayLength a=>ReferenceEquals(a.Array,local),_=>false
    };
}
