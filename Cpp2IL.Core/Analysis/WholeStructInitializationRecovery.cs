using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

public static class WholeStructInitializationRecovery
{
    public static bool Run(MethodAnalysisContext method)
    {
        if(method.AppContext.InstructionSet is not NewArmV8InstructionSet) return false;
        var graph=method.ControlFlowGraph!;
        MarkZeroExtents(graph);
        var trace=System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_STRUCT_INIT_RVAS")?.Split(',')
            .Any(r=>string.Equals(r.Trim(),method.UnderlyingPointer.ToString("X"),System.StringComparison.OrdinalIgnoreCase))==true;
        if(trace)
        {
            System.Console.Error.WriteLine("Raw struct initialization: "+method.FullName);
            foreach(var block in graph.Blocks)
            {
                System.Console.Error.WriteLine(block+"Predecessors: "+string.Join(",",block.Predecessors.Select(b=>b.ID)));
                foreach(var i in block.Instructions)System.Console.Error.WriteLine("writeWidth="+i.NativeWriteSize+" readWidth="+i.NativeReadSize+" "+i);
            }
        }
        var targets=new List<(Register Storage,TypeAnalysisContext Type,Block Block,Instruction Call)>();
        var byValue=new List<(Register Storage,TypeAnalysisContext Type,Block Block,Instruction Call)>();
        var mergedByValue=new List<(Register Pointer,TypeAnalysisContext Type,Block Block,Instruction Call,List<(Block Predecessor,Register Slot)> Copies)>();
        // (gap-typetail r8) frame-slot occupancies: boxes of a frame struct, the consumers that only write the slot (value
        // constructors, out arguments), and frame addresses that reach a call from every predecessor alike
        var boxes=new List<(Register Storage,TypeAnalysisContext Type,Block Block,Instruction Call)>();
        var writeOnly=new HashSet<Instruction>();
        var joinedAddresses=new List<(Block Block,Instruction Call,Register Pointer,Register Slot)>();
        var boxHelpers=FrameSlotOccupancy.BoxHelpers(method);
        foreach(var block in graph.Blocks)
        foreach(var call in block.Instructions)
        {
            if(FrameSlotOccupancy.Box(method,graph,block,call,boxHelpers) is { } boxed){boxes.Add((boxed.Storage,boxed.Type,block,call));continue;}
            // (gap-calls r11) a call site an earlier attempt resolved late (virtual / shared generic): its target, as a direct call
            MethodAnalysisContext? hinted=null;
            if(call.NativeAddress!=0 && method.ByValueCallHints is {} hints && hints.TryGetValue(call.NativeAddress,out var hint)
                && (call.OpCode==OpCode.IndirectCall || call.IsCall))
                hinted=hint;
            if(hinted==null && (!call.IsCall || call.Operands[0] is not Immediate address
                || !method.AppContext.MethodsByAddress.TryGetValue(address.UnsignedValue,out var callees)
                || callees.Count!=1)) continue;
            var callee=hinted ?? method.AppContext.MethodsByAddress[((Immediate)call.Operands[0]).UnsignedValue][0];
            var first=call.OpCode==OpCode.CallVoid?1:2;
            var resolver=method.AppContext.InstructionSet.CallingConventionResolver!;
            var raw=resolver.HasRawArgumentLayout(call,method.AppContext);
            var managed=raw?resolver.ResolveForManaged(callee):null;
            void AddTarget(int index,TypeAnalysisContext type,bool value=false)
            {
                if(!type.IsValueType) return;
                IOperand? operand=null;
                var viaJoin=false;
                if(raw)
                {
                    // Raw layouts have independent integer/floating registers;
                    // metadata ordinal is not an index into that raw register list.
                    if(index<managed!.Length && managed[index] is Register expected)
                        operand=call.Operands.Skip(first).OfType<Register>().FirstOrDefault(r=>r.Name==expected.Name);
                }
                else if(first+index<call.Operands.Count) operand=call.Operands[first+index];
                var storage=operand switch
                {
                    AddressOf {Target:Register direct}=>direct,
                    Register pointer=>HiddenStructReturnRecovery.ResolveStackAddress(block,block.Instructions.IndexOf(call),pointer,value,out viaJoin),
                    _=>(Register?)null
                };
                // (2026-12-04 gap-boot) an address every predecessor of a join left (through a copy into the argument register):
                // named again right before the call, like the joined addresses below, so the argument passes see the slot
                if(storage is { } joinedStorage && viaJoin && operand is Register viaPointer && Offset(joinedStorage,out _))
                    joinedAddresses.Add((block,call,viaPointer,joinedStorage));
                // (gap-typetail r8) the same frame address left in the register by every predecessor (tail-merged calls)
                if(storage==null && operand is Register joined && !type.IsEnumType && !TypeSizes.IsScalarValueType(type)
                    && FrameSlotOccupancy.SameSlotAtJoin(block,call,joined) is { } joinedSlot)
                {
                    storage=joinedSlot;
                    joinedAddresses.Add((block,call,joined,joinedSlot));
                }
                if(storage is { } slot && Offset(slot,out _))
                {
                    if(value) byValue.Add((slot,type,block,call));
                    else targets.Add((slot,type,block,call));
                }
                // (gap-calls r6) a by-value copy whose paths were tail-merged into the call: each predecessor made its own
                // copy and left its address in the register (X1 = &copy_a on one path, &copy_b on the other)
                else if(value && operand is Register merged && TailMergedCopies(block,call,merged) is { } copies)
                    mergedByValue.Add((merged,type,block,call,copies));
            }
            var targetCount=targets.Count;
            if(!callee.IsStatic && callee.DeclaringType is {IsValueType:true} receiver) AddTarget(0,receiver);
            if(callee.Name==".ctor" && targets.Count>targetCount) writeOnly.Add(call);
            for(var p=0;p<callee.Parameters.Count;p++)
                if(callee.Parameters[p].ParameterType is ByRefTypeAnalysisContext {ElementType:{IsValueType:true} referenced})
                {
                    targetCount=targets.Count;
                    AddTarget(p+(callee.IsStatic?0:1),referenced);
                    if((callee.Parameters[p].Attributes&(System.Reflection.ParameterAttributes.In|System.Reflection.ParameterAttributes.Out))
                        ==System.Reflection.ParameterAttributes.Out && targets.Count>targetCount) writeOnly.Add(call);
                }
                // (BDSP fork) a struct of more than 16 bytes passed by value goes through the address of the caller's copy
                // (AAPCS64 B.4): that copy is storage of the parameter's type too (TvWork.AddTvWatchCount: memcpy of 136 bytes
                // into the copy, then stores of its tail fields - independent slots, dropped as dead, without this)
                else if(NativeIndirectValueArgumentRecovery.IsIndirectAggregate(callee.Parameters[p].ParameterType))
                    AddTarget(p+(callee.IsStatic?0:1),callee.Parameters[p].ParameterType,true);
                // (gap-memory r22) a struct of at most 8 bytes passed by value travels packed in ONE X register; read WHOLE from a frame
                // slot right before the call (`ldr x1, [sp, #0x20]; bl List<LearnWazaResult>.Add`), that slot is storage of the
                // parameter's type like a `ref` argument's referent: its zero run is default(T), its inner slots its fields
                // (LevelUpPokemonPanel.<AddExpCoroutine>: new LearnWazaResult() at sp+0x20, .Result stored at +4)
                else if(!raw && callee.Parameters[p].ParameterType is {IsValueType:true,IsEnumType:false} packed && !TypeSizes.IsScalarValueType(packed)
                    && !packed.HasAnyGenericParameters() && packed is not GenericInstanceTypeAnalysisContext
                    && TypeSizes.UnboxedSize(packed,8) is var packedSize and >0 and <=8 && Arm64HfaLayout.Fields(packed)==null
                    && first+p+(callee.IsStatic?0:1)<call.Operands.Count && call.Operands[first+p+(callee.IsStatic?0:1)] is Register argument
                    && WholeSlotRead(block,block.Instructions.IndexOf(call),argument,(int)packedSize) is { } packedSlot)
                    targets.Add((packedSlot,packed,block,call));
        }
        // (gap-memory r22) a slot that is such a packed struct AND the referent of a `ref` to its first field's own type (&s.WazaNo
        // handed to LearnNewWazaOnCurrentLevel): the struct, not the field's enum / scalar, is the slot's type
        targets.RemoveAll(t=>(t.Type.IsEnumType || TypeSizes.IsScalarValueType(t.Type)) && targets.Any(o=>o.Storage.Name==t.Storage.Name
            && o.Type is {IsValueType:true,IsEnumType:false} wider && !TypeSizes.IsScalarValueType(wider)
            && wider.Fields.Any(f=>!f.IsStatic && f.Offset==0 && TrivialConstructorRecovery.SameType(f.FieldType,t.Type))));
        foreach(var (joinBlock,joinCall,pointer,slot) in joinedAddresses)
            if(joinBlock.Instructions.IndexOf(joinCall) is var at and >=0
                && !(at>0 && joinBlock.Instructions[at-1] is {OpCode:OpCode.Move,Operands:[Register {Name:var already},AddressOf {Target:Register {Name:var same}}]}
                    && already==pointer.Name && same==slot.Name))
                joinBlock.Instructions.Insert(at,new Instruction(-1,OpCode.Move,new Register(null,pointer.Name),new AddressOf(slot)));
        if(trace)foreach(var target in targets)System.Console.Error.WriteLine("Typed struct target: "+target.Storage+" "+target.Type.FullName);
        if(trace)foreach(var target in boxes)System.Console.Error.WriteLine("Boxed struct target: "+target.Storage+" "+target.Type.FullName);
        if(trace)foreach(var target in byValue)System.Console.Error.WriteLine("By-value copy target: "+target.Storage+" "+target.Type.FullName+" at "+target.Call);
        DominatorInfo? dominance=null;
        var changed=false;
        // (BDSP 2026-12-02) RecoverGroup succeeds only from a store whose first instruction writes a stack slot inside the
        // target's bytes (or from a nop still carrying a write width, which it skips): index those positions by slot offset
        // once and visit, per target, only the ones in its range - in the same block/instruction order. Every target scanning
        // every instruction was quadratic on static constructors with a thousand struct temporaries.
        var positions=new List<(int Offset,int Order,Block Block,int Start)>();
        var wild=new List<(int Order,Block Block,int Start)>();
        var order=0;
        foreach(var block in graph.Blocks)
        for(var start=0;start<block.Instructions.Count;start++,order++)
        {
            var instruction=block.Instructions[start];
            if(instruction.NativeWriteSize==0) continue;
            if(instruction.OpCode==OpCode.Nop) wild.Add((order,block,start));
            else if(instruction is {OpCode:OpCode.Move,Operands:[Register slot,_]} && Offset(slot,out var slotOffset))
                positions.Add((slotOffset,order,block,start));
        }
        positions.Sort((a,b)=>a.Offset!=b.Offset?a.Offset.CompareTo(b.Offset):a.Order.CompareTo(b.Order));
        foreach(var group in targets.GroupBy(t=>t.Storage.Name))
        {
            var types=group.Select(t=>t.Type).Distinct().ToArray();
            // reused storage with ambiguous type: (gap-typetail r8) each zero run takes the type of the consumers it reaches first
            if(types.Length!=1){changed |= FrameSlotOccupancy.RecoverZeroRuns(method,graph,group.Select(t=>(t.Type,t.Block,t.Call)).ToList(),group.First().Storage,positions,wild)>0;continue;}
            var target=group.First();
            var size=TypeSizes.UnboxedSize(target.Type,method.AppContext.Binary.PointerSizeBytes);
            if(size<=0 || size>int.MaxValue) continue;
            if(!Offset(target.Storage,out var basis)) continue;   // RecoverGroup refuses every start
            var low=LowerBound(positions,basis);
            var candidates=new List<(int Order,Block Block,int Start)>(wild);
            for(var n=low;n<positions.Count && positions[n].Offset<(long)basis+size;n++)
                candidates.Add((positions[n].Order,positions[n].Block,positions[n].Start));
            candidates.Sort((a,b)=>a.Order.CompareTo(b.Order));
            foreach(var (_,block,start) in candidates)
            {
                if(block.Instructions[start].NativeWriteSize==0) continue;
                if(!group.Any(t=>block==t.Block
                    ? start<block.Instructions.IndexOf(t.Call)
                    : (dominance??=new DominatorInfo(graph)).Dominates(block,t.Block))) continue;
                changed |= RecoverGroup(block,start,target.Storage,target.Type,(int)size);
            }
        }
        // (BDSP fork) a `ref` argument's referent assembled from pieces of other values (an SROA slice of a struct field)
        foreach(var target in targets.Where(t=>t.Call.Operands[0] is Immediate a && method.AppContext.MethodsByAddress.TryGetValue(a.UnsignedValue,out var cs)
                    && cs.Count==1 && cs[0].Parameters.Any(p=>p.ParameterType is ByRefTypeAnalysisContext {ElementType:var e} && ReferenceEquals(e,t.Type)
                        && (p.Attributes&System.Reflection.ParameterAttributes.Out)==0)).ToList())
            changed |= ArgumentAggregateAssembly.Run(method,target.Block,target.Call,target.Storage,target.Type);
        changed |= AddressedStackFieldStoreRecovery.Recover(graph,targets.Select(t=>(t.Storage,t.Type)))>0;
        // (gap-typetail r8) a frame struct read whole by a box, or by a consumer of a slot reused for other struct types, built
        // lane by lane right before it: those lanes are its fields (the slot's type at that point is what is stored there)
        foreach(var target in boxes)
            changed |= FrameSlotOccupancy.Assemble(method,target.Block,target.Call,target.Storage,target.Type);
        foreach(var group in targets.GroupBy(t=>t.Storage.Name).Where(g=>g.Select(t=>t.Type).Distinct().Count()>1))
            foreach(var target in group.Where(t=>!writeOnly.Contains(t.Call)))
                changed |= FrameSlotOccupancy.Assemble(method,target.Block,target.Call,target.Storage,target.Type);
        foreach(var target in byValue)
        {
            // pieces of other stack values (SROA slices, a ref argument's referent) reassembled first
            changed |= ArgumentAggregateAssembly.Run(method,target.Block,target.Call,target.Storage,target.Type);
            changed |= TypeArgumentCopy(method,target.Block,target.Call,target.Storage,target.Type);
        }
        // (gap-calls r12) by-value struct parameters copied lane by lane into frame slots
        changed |= ArgumentAggregateAssembly.ParameterCopies(method);
        // a tail-merged copy: proven (or assembled) at the end of every predecessor, then one value handed to the call
        foreach(var (pointer,type,block,call,copies) in mergedByValue)
        {
            if(trace)System.Console.Error.WriteLine("Tail-merged by-value copy: "+call+" "+pointer+" <- "+string.Join(", ",copies.Select(c=>c.Predecessor.ID+":"+c.Slot)));
            var position=-1;
            for(var k=call.OpCode==OpCode.CallVoid?1:2;k<call.Operands.Count;k++)
                if(call.Operands[k] is Register {Name:var operandName} && operandName==pointer.Name) {position=k;break;}
            if(position<0) continue;
            // (2026-12-04 gap-boot) a predecessor that is itself a small join (each of its predecessors leading only to it) whose
            // copy is not one value at its end: its straight-line code is appended to each of its predecessors, which then make
            // their own copies (PlayerWork.<SetWarp>g__GetLocationWork: the teleport / ananuke arms store 16 bytes each, the join
            // stores the last 4 and sets x1 = &copy before Nullable<LOCATION_WORK>..ctor)
            var assembled=true;
            foreach(var copy in copies.ToList())
            {
                if(ArgumentAggregateAssembly.AssembleAtEnd(method,copy.Predecessor,copy.Slot,type)) continue;
                if(SplitJoin(graph,copy.Predecessor,block) is not { } arms
                    || !arms.All(arm=>ArgumentAggregateAssembly.AssembleAtEnd(method,arm,copy.Slot,type))){assembled=false;break;}
                copies.Remove(copy);
                copies.AddRange(arms.Select(arm=>(arm,copy.Slot)));
            }
            if(!assembled) continue;
            var value=new Register(null,"merged_argument_"+method.UnderlyingPointer.ToString("X")+"_"+block.Instructions.IndexOf(call)+"_"+pointer.Name);
            foreach(var (predecessor,slot) in copies)
            {
                var end=predecessor.Instructions.Count;
                while(end>0 && predecessor.Instructions[end-1].OpCode is OpCode.Jump or OpCode.ConditionalJump or OpCode.Nop) end--;
                predecessor.Instructions.Insert(end,new Instruction(-1,OpCode.Move,value,slot));
            }
            call.SetOperand(position,value);
            changed=true;
        }
        return changed;
    }

    // (2026-12-04 gap-boot) the join block `join` (2..4 predecessors, each leading only to it; no call, phi or computed jump; at most
    // 12 instructions; its only successor `next`) folded into its predecessors: its instructions appended to each (a copy per
    // predecessor), each then leading to `next`; the join leaves the graph. Its predecessors, or null when not that shape.
    private static List<Block>? SplitJoin(ISILControlFlowGraph graph,Block join,Block next)
    {
        if(join==graph.EntryBlock || join.Predecessors.Count is <2 or >4 || join.Predecessors.Distinct().Count()!=join.Predecessors.Count
            || join.Successors is not [var only] || only!=next || join.Instructions.Count>12
            || join.Instructions.Any(i=>i.IsCall || i.OpCode is OpCode.Phi or OpCode.IndirectJump or OpCode.IndirectCall or OpCode.ConditionalJump or OpCode.Return))
            return null;
        foreach(var arm in join.Predecessors)
            if(arm.Successors is not [var armNext] || armNext!=join || arm==join
               || arm.Instructions.LastOrDefault() is { } armLast && (armLast.IsCall || armLast.OpCode is OpCode.ConditionalJump or OpCode.IndirectJump or OpCode.Return
                   || armLast.OpCode==OpCode.Jump && !(armLast.Operands.Count>0 && armLast.Operands[0]==join)))
                return null;
        var nextIndex=graph.Instructions.Select(i=>i.Index).DefaultIfEmpty(0).Max()+1;
        var arms=join.Predecessors.ToList();
        foreach(var arm in arms)
        {
            if(arm.Instructions.LastOrDefault() is {OpCode:OpCode.Jump}) arm.Instructions.RemoveAt(arm.Instructions.Count-1);
            foreach(var instruction in join.Instructions)
            {
                var clone=instruction.CloneWithIndex(nextIndex++);
                if(clone.OpCode==OpCode.Jump && clone.Operands.Count>0 && clone.Operands[0]==join) continue;
                arm.Instructions.Add(clone);
            }
            if(arm.Instructions.LastOrDefault()?.OpCode!=OpCode.Jump)
                arm.Instructions.Add(new Instruction(nextIndex++,OpCode.Jump,next){NativeAddress=join.Instructions.LastOrDefault()?.NativeAddress??0});
            arm.Successors=[next];
            next.Predecessors.Add(arm);
            arm.CalculateBlockType();
        }
        next.Predecessors.Remove(join);
        join.Predecessors.Clear();join.Successors.Clear();
        graph.Blocks.Remove(join);
        return arms;
    }

    // (gap-memory r22) the frame slot an argument register was loaded from WHOLE (width bytes) earlier in the call's block, the register
    // not written again before the call
    private static Register? WholeSlotRead(Block block,int callAt,Register argument,int width)
    {
        for(var k=callAt-1;k>=0;k--)
        {
            var i=block.Instructions[k];
            if(i.Destination is Register d && d.Name==argument.Name)
                return i is {OpCode:OpCode.Move,Operands:[_,Register slot]} && i.NativeReadSize==width && Offset(slot,out _) ? slot : null;
            if(i.IsCall) return null;
        }
        return null;
    }

    // the predecessors' own copies behind a call's by-value argument register: the call's block does not write the register,
    // the stack or anything else before the call, and each of 2-4 predecessors leaves the address of a stack slot in it
    private static List<(Block Predecessor,Register Slot)>? TailMergedCopies(Block block,Instruction call,Register pointer)
    {
        if(block.Predecessors.Count is < 2 or > 4) return null;
        var index=block.Instructions.IndexOf(call);
        for(var i=0;i<index;i++)
        {
            var instruction=block.Instructions[i];
            if(instruction.IsCall || instruction.OpCode is OpCode.IndirectCall or OpCode.NotImplemented or OpCode.Invalid or OpCode.Interrupt) return null;
            if(instruction.Destination is MemoryOperand || instruction.Destination is Register {Name:var written}
                && (written==pointer.Name || written.StartsWith("stack_",System.StringComparison.Ordinal))) return null;
        }
        var copies=new List<(Block,Register)>();
        foreach(var predecessor in block.Predecessors)
        {
            if(predecessor.Successors.Count!=1 || HiddenStructReturnRecovery.ResolveStackAddress(predecessor,predecessor.Instructions.Count,pointer) is not { } slot
                || !Offset(slot,out _)) return null;
            copies.Add((predecessor,slot));
        }
        return copies.Select(c=>c.Item2.Name).Distinct().Count()==copies.Count ? copies : null;
    }

    private static int LowerBound(List<(int Offset,int Order,Block Block,int Start)> positions,int offset)
    {
        int lo=0,hi=positions.Count;
        while(lo<hi){var mid=(lo+hi)/2;if(positions[mid].Offset<offset)lo=mid+1;else hi=mid;}
        return lo;
    }

    // (BDSP fork) The caller's copy of a by-value struct argument, built in the call's block by field stores ([slot+off] after
    // AddressedStackFieldStoreRecovery), memcpy of a leading run and/or a whole-value move, is a local of the parameter's type:
    // `slot = default(T)` before its first write types it, so the field stores bind and the copy is passed by value. Only when
    // those writes cover every scalar leaf of T and nothing else touches the slot's bytes there (a store left unconverted - an
    // unaligned piece - would otherwise be lost silently).
    private static bool TypeArgumentCopy(MethodAnalysisContext method,Block block,Instruction call,Register storage,TypeAnalysisContext type)
    {
        if(!Offset(storage,out var basis) || type.HasAnyGenericParameters()) return false;
        var size=(int)TypeSizes.UnboxedSize(type,8);
        if(size is <=16 or >4096) return false;
        var proof=new LocalVariable("layout-proof",storage,type);
        if(NativeStructCopyRecovery.Leaves(type,proof,0,size,method) is not { } leaves) return false;
        var copies=NativeStructCopyRecovery.CopyAddresses();
        var covered=new bool[size];
        var at=block.Instructions.IndexOf(call);
        var earliest=-1;Block? earliestBlock=null;
        bool Inside(Register r)=>Offset(r,out var o) && o>=basis && o<basis+size;
        bool Complete()=>leaves.All(l=>Enumerable.Range((int)l.Offset,l.Width).All(k=>covered[k]));
        // back through the call's block and its straight-line predecessors (a call ends its block: memcpy, then the stores)
        var current=block;
        for(var hop=0;hop<8;hop++)
        {
        for(var i=(hop==0?at:current.Instructions.Count)-1;i>=0 && !Complete();i--)
        {
            var instruction=current.Instructions[i];
            var block_=current;
            if(instruction.OpCode is OpCode.Nop or OpCode.Jump) continue;
            if(instruction.IsCall)
            {
                if(instruction.Operands[0] is Immediate target && copies.Contains(target.UnsignedValue)
                    && HiddenStructReturnRecovery.ResolveStackAddress(block_,i,new Register(null,"X0")) is { } destination && destination.Name==storage.Name
                    && ConstantBefore(block_,i,"X2") is { } n && n>0 && n<=size)
                {
                    for(var k=0;k<n;k++) covered[k]=true;
                    earliest=i;earliestBlock=current; continue;
                }
                // any other call must not see the copy (its address goes to the consumer only)
                if(instruction.Operands.Any(o=>o is AddressOf {Target:Register r} && Inside(r))) return false;
                continue;
            }
            if(instruction.Destination is MemoryOperand {Base:Register b,Index:null} store && b.Name==storage.Name)
            {
                var w=instruction.NativeWriteSize;
                if(w<=0 || store.Addend<0 || store.Addend+w>size) return false;
                for(var k=0;k<w;k++) covered[store.Addend+k]=true;
                earliest=i;earliestBlock=current; continue;
            }
            // a store AddressedStackFieldStoreRecovery will tie to the copy's fields once it is typed
            if(instruction.Destination is Register piece0 && Inside(piece0) && piece0.Name!=storage.Name
                && AddressedStackFieldStoreRecovery.Pieces(current,i,storage,type) is { } pieces)
            {
                foreach(var p in pieces) for(var k=0;k<p.Width;k++) covered[p.Offset+k]=true;
                earliest=i;earliestBlock=current; continue;
            }
            if(instruction.Destination is Register written && Inside(written))
            {
                // the whole value at once, a store into padding only (clang copies the tail padding too), or a piece
                // AddressedStackFieldStoreRecovery could not tie to a field
                if(written.Name!=storage.Name && Offset(written,out var piece) && instruction.NativeWriteSize>0
                    && !leaves.Any(l=>l.Offset<piece-basis+instruction.NativeWriteSize && piece-basis<l.Offset+l.Width)) continue;
                if(written.Name!=storage.Name || instruction.NativeWriteSize!=0 && instruction.NativeWriteSize!=size) return false;
                // a whole value written last: the copy has its type already (no redundant default before it)
                if(covered.All(c=>!c) || instruction.Operands.Count>1 && instruction.Operands[1] is not DefaultStructValue) return false;
                for(var k=0;k<size;k++) covered[k]=true;
                earliest=i;earliestBlock=current; continue;
            }
            if(instruction.Sources.Any(o=>o is Register r && Inside(r) || o is AddressOf {Target:Register a} && Inside(a) && a.Name!=storage.Name
                    || o is MemoryOperand {Base:Register mb} && Inside(mb))) return false;
        }
        if(Complete() || current.Predecessors.Count!=1 || current.Predecessors[0].Successors.Count!=1) break;
        current=current.Predecessors[0];
        }

        if(earliest<0 || leaves.Any(l=>Enumerable.Range((int)l.Offset,l.Width).Any(k=>!covered[k]))) return false;
        // the copy's bytes are read nowhere else (they would be independent slots no longer written)
        foreach(var other in method.ControlFlowGraph!.Blocks)
        foreach(var instruction in other.Instructions)
            if(instruction.Sources.Any(o=>o is Register r && Inside(r) && r.Name!=storage.Name)) return false;
        earliestBlock!.Instructions.Insert(earliest,new Instruction(-1,OpCode.Move,storage,new DefaultStructValue(type)));
        AddressedStackFieldStoreRecovery.Recover(method.ControlFlowGraph!,[(storage,type)]);
        return true;
    }

    private static long? ConstantBefore(Block block,int before,string name)
    {
        for(var i=before-1;i>=0;i--)
            if(block.Instructions[i].Destination is Register r && r.Name==name)
                return block.Instructions[i] is {OpCode:OpCode.Move,Operands:[_,Immediate value]} ? value.Value : null;
        return null;
    }

    // Keep byte coverage even if a shared generic return's managed type can
    // only be resolved later from MethodInfo. DCE may remove unused sibling
    // scalar slots before then. This annotates evidence, not a guessed type.
    internal static void MarkZeroExtents(ISILControlFlowGraph graph)
    {
        foreach(var block in graph.Blocks)
        {
            var group=new List<(Instruction Store,int Offset,int Width)>();
            void Flush()
            {
                foreach(var item in group)
                {
                    long cursor=item.Offset;
                    while(true)
                    {
                        var next=group.Where(x=>x.Offset<=cursor && (long)x.Offset+x.Width>cursor)
                            .Select(x=>(long)x.Offset+x.Width).DefaultIfEmpty(cursor).Max();
                        if(next==cursor || next-item.Offset>256)break;
                        cursor=next;
                    }
                    item.Store.NativeZeroSize=System.Math.Max(item.Store.NativeZeroSize,(int)(cursor-item.Offset));
                }
                group.Clear();
            }
            for(var index=0;index<block.Instructions.Count;index++)
            {
                var instruction=block.Instructions[index];
                if(instruction is {OpCode:OpCode.Move,Operands:[Register slot,var value],NativeWriteSize:1 or 2 or 4 or 8 or 16}
                    && Offset(slot,out var offset) && ZeroAt(block,index,value,instruction.NativeWriteSize))
                    group.Add((instruction,offset,instruction.NativeWriteSize));
                else Flush(); // No read, call, unknown write or control flow may be crossed.
            }
            Flush();
        }
    }

    public static bool RecoverGroup(Block block,int start,Register storage,TypeAnalysisContext type,int size)
    {
        if(!type.IsValueType || size<=0 || !Offset(storage,out var basis)) return false;
        var bytes=new HashSet<long>();var stores=new List<Instruction>();
        for(var i=start;i<block.Instructions.Count;i++)
        {
            var instruction=block.Instructions[i];
            if(instruction.OpCode==OpCode.Nop) continue;
            if(instruction is not {OpCode:OpCode.Move,Operands:[Register slot,var value]}
                || instruction.NativeWriteSize is not (1 or 2 or 4 or 8 or 16)
                || !ZeroAt(block,start,value,instruction.NativeWriteSize)
                || !Offset(slot,out var offset)) return false;
            var delta=(long)offset-basis;
            if(delta<0 || delta+instruction.NativeWriteSize>size) return false;
            for(var b=0;b<instruction.NativeWriteSize;b++)
                if(!bytes.Add(delta+b)) return false; // overlap is not proof of more bytes
            stores.Add(instruction);
            if(bytes.Count!=size) continue;
            stores[0].SetOperands(storage,new DefaultStructValue(type));
            stores[0].NativeWriteSize=0;
            // The first chronological store can be only a 4-byte tail. Carry
            // the FULL independently checked byte union, not that tail's old
            // extent (and not any larger neighboring raw zero extent).
            stores[0].NativeZeroSize=size;
            foreach(var other in stores.Skip(1))
            {other.OpCode=OpCode.Nop;other.SetOperands();other.NativeWriteSize=0;other.NativeZeroSize=0;}
            return true;
        }
        return false;
    }

    private static bool ZeroAt(Block block,int before,IOperand value,int size)
    {
        if(value is Immediate {Value:0}) return true;
        if(value is not Register source) return false;
        for(var i=before-1;i>=0;i--)
        {
            var instruction=block.Instructions[i];
            if(instruction.Destination is Register written && written.Name==source.Name)
                return instruction is {OpCode:OpCode.Move,Operands:[_,Immediate {Value:0}]}
                    && instruction.NativeZeroSize>=size;
            if(instruction.IsCall || instruction.OpCode is OpCode.IndirectCall or OpCode.NotImplemented or OpCode.Invalid) return false;
        }
        return false;
    }

    private static bool Offset(Register register,out int offset)
    {
        offset=0;var name=register.Name;
        if(!name.StartsWith("stack_",System.StringComparison.Ordinal)) return false;
        var text=name.Substring(6);var negative=text.StartsWith("-",System.StringComparison.Ordinal);
        if(negative) text=text.Substring(1);
        if(!int.TryParse(text,NumberStyles.AllowHexSpecifier,CultureInfo.InvariantCulture,out var value)||value<0) return false;
        offset=negative?-value:value;return true;
    }
}
