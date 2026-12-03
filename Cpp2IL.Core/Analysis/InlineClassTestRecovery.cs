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
        for(var round=0;round<4;round++)
        {
            var count=Recover(method);
            total+=count;
            if(count==0)break;
        }
        return total;
    }

    public static int Recover(MethodAnalysisContext method)
    {
        if(method.ControlFlowGraph is not { } cfg)return 0;
        if(!cfg.Instructions.Any(i=>i is {OpCode:OpCode.Move,NativeReadSize:1,
            Operands:[_,MemoryOperand {Addend:var depthAddend}]} && depthAddend==RuntimeMetadataLayout.HierarchyDepth))return 0;
        var count=0;
        foreach(var depth in cfg.Blocks.ToArray())
        {
            if(!cfg.Blocks.Contains(depth) || depth.Successors.Count!=2
                || depth.Instructions.LastOrDefault()?.OpCode!=OpCode.ConditionalJump)continue;
            var defs=cfg.Instructions.Where(i=>i.Destination is LocalVariable)
                .GroupBy(i=>(LocalVariable)i.Destination!).Where(g=>g.Count()==1)
                .ToDictionary(g=>g.Key,g=>g.Single());
            var match=InlineClassCastRecovery.TryMatch(depth,defs);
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
            var insertion=CheckInsertionBlock(method,match,source);
            if(insertion==null){Trace(method,depth,"insertion");continue;}
            var kernel=new HashSet<Block>{depth,match.Ancestor};
            // (BDSP fork) clang may schedule unrelated work into the depth block (`x._entity = this` before the test): the
            // kernel is the backward slice of the two conditional jumps; the rest stays in place, independent of it
            var slice=Slice(depth,match.Ancestor,out var extras,source);
            if(slice==null){Trace(method,depth,"extras depend on the kernel");continue;}
            if(nullFaultsFirst && extras.Any(i=>!UncheckedDepthClassTestRecovery.Pure(i))){Trace(method,depth,"effects before the null fault");continue;}
            var instructions=slice.Concat(match.Ancestor.Instructions).ToArray();
            if(instructions.Any(i=>ReferenceEquals(i.Destination,source)) || !PureKernelOf(instructions,shared:true)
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
                && depthAddend==RuntimeMetadataLayout.HierarchyDepth && ReferenceEquals(depthBase,klassLoad.Destination));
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
               || !depth.Instructions.Any(i=>i is {OpCode:OpCode.Move,NativeReadSize:1,Operands:[_,MemoryOperand {Addend:var a}]} && a==RuntimeMetadataLayout.HierarchyDepth))continue;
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
    internal static Block? CheckInsertionBlock(MethodAnalysisContext method,InlineClassCastRecovery.Match match,LocalVariable source)
    {
        if(match.Success.Predecessors.Count==1)
            return StableSource(method,source,match.Depth) || ReloadedAfter(method,match,source) || SettledBefore(method,source,match.Depth)?match.Depth:null;
        if(match.Depth.Predecessors.Count!=1 || match.Success.Predecessors.Count!=2)return null;
        var guard=match.Depth.Predecessors[0];
        if(!match.Success.Predecessors.Contains(guard) || !match.Success.Predecessors.Contains(match.Ancestor)
            || !guard.Successors.Contains(match.Success) || !PureKernel(match)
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

    internal static bool PureKernel(InlineClassCastRecovery.Match match)
        => PureKernelOf(match.Depth.Instructions.Concat(match.Ancestor.Instructions).ToArray());

    internal static bool PureKernelOf(Instruction[] instructions,bool shared=false)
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
        var depthLoads=loads.Count(i=>((MemoryOperand)i.Operands[1]).Addend==RuntimeMetadataLayout.HierarchyDepth && i.NativeReadSize==1);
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
