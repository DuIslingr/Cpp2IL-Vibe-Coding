using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// Before SSA: preserve each native SIMD lane while exposing one managed struct.
public static class Arm64HfaRecovery
{
    public static bool Run(MethodAnalysisContext method)
    {
        if(method.AppContext.InstructionSet is not NewArmV8InstructionSet) return false;
        var graph=method.ControlFlowGraph!;
        var resolver=method.AppContext.InstructionSet.CallingConventionResolver!;
        var serial=graph.Instructions.Select(i=>i.Index).DefaultIfEmpty(0).Max()+1;
        Instruction Move(IOperand to,IOperand from)=>new(serial++,OpCode.Move,to,from);
        Instruction LaneMove(IOperand to,IOperand from,Arm64HfaLayout.Lane lane)
        {
            var width=lane.FieldType==method.AppContext.SystemTypes.SystemSingleType?4:8;
            return new(serial++,OpCode.Move,to,from)
            {NativeReadSize=from is MemoryOperand?width:0,NativeWriteSize=to is MemoryOperand?width:0};
        }
        var changed=false;
        var entry=new List<Instruction>();
        // (gap-e2e) this method's own parameters: closed generic pairs included
        var incoming=resolver is Arm64CallingConventionResolver arm64Own?arm64Own.ResolveForOwnParameters(method):resolver.ResolveForManaged(method);
        changed |= RecoverIncomingStackHfas(method, incoming);
        // (gap-calls r15) a pair parameter stored or spilled as its two register halves: one whole store, before the halves are projected
        changed |= PairParameterStoreRecovery.Run(method, incoming);
        foreach(var item in Parameters(method,incoming))
            for(var lane=0;lane<item.Fields.Length;lane++)
                entry.Add(LaneMove(new Register(null,"V"+(item.FirstLane+lane)),new MemoryOperand(item.Storage,addend:item.Fields[lane].Offset),item.Fields[lane]));
        foreach(var pair in Pairs(method,incoming,generic:true))
        {
            // (gap-classmeta r7) the packed halves of a laned pair parameter are its entry registers too (gap-calls' EntryHalves):
            // Xoroshiro128PlusRNG(decimal) hands `bits` on whole to new Xoroshiro128Plus(bits) through x21/x20
            var packed=PackPair(method,pair,ref serial).ToList();
            foreach(var instruction in packed)
                if(instruction is {OpCode:OpCode.Move,Operands:[Register {Name:var half},_]}
                    && (half=="X"+pair.FirstRegister || half=="X"+(pair.FirstRegister+1)))
                    EntryHalves.AddOrUpdate(instruction,half);
            entry.AddRange(packed);
        }
        // (gap-calls r15) a pair parameter with nested struct fields (KeyValuePair<TypeAndSize, int>: TypeAndSize's three ints and
        // the int value): a half the body reads as a value (not only hands on whole to a call) is projected from its leaves - X[n+1]
        // read raw was never assigned (UgPokeLottery.<GetFilteredListWithTypeAndSize>b__1: x2 >> 32 = x.Value lost, list[0] added).
        // Only leaves the method may read (no framework type's non-public field: Mono's, not .NET's - KeyValuePair.key, so that
        // lambda stays refused); the projections count as the entry registers for EntryCopyOf
        foreach(var (storage,first) in UnlanedPairs(method,incoming,generic:true).ToList())
        {
            TypeAnalysisContext? type=null;
            for(var p=0;p<method.Parameters.Count;p++)
                if(incoming.Length>p+(method.IsStatic?0:1) && incoming[p+(method.IsStatic?0:1)] is Register {Name:var own} && own==storage.Name) type=method.Parameters[p].ParameterType;
            if(type==null || NestedPairLeaves(type,method) is not { } leaves) continue;
            for(var half=0;half<2;half++)
            {
                if(!EntryHalfRead(graph,"X"+(first+half))) continue;
                var mine=leaves.Where(l=>l.Offset/8==half).ToList();
                if(mine.Any(l=>!l.Accessible)) continue;
                var packed=PackPair(method,new Pair(storage,type,first,leaves.Select(l=>(l.Field,l.Offset,l.Size,l.Type)).ToArray()),ref serial,onlyHalf:half).ToList();
                foreach(var instruction in packed)
                    if(instruction is {OpCode:OpCode.Move,Operands:[Register {Name:var projectedHalf},_]} && projectedHalf=="X"+(first+half))
                        EntryHalves.AddOrUpdate(instruction,projectedHalf);
                entry.AddRange(packed);
            }
        }
        if(entry.Count>0)
        {
            // Synthetic Entry is omitted by CIL emission. Project arguments
            // on a real once-only edge, outside all native loop backedges.
            var prologue=new Block {ID=graph.Blocks.Max(b=>b.ID)+1,BlockType=BlockType.Fall,Instructions=entry,
                Successors=graph.EntryBlock.Successors};
            Prologues.AddOrUpdate(prologue,prologue);
            prologue.Predecessors.Add(graph.EntryBlock);
            foreach(var successor in prologue.Successors)
                for(var p=0;p<successor.Predecessors.Count;p++)
                    if(successor.Predecessors[p]==graph.EntryBlock)successor.Predecessors[p]=prologue;
            graph.EntryBlock.Successors=[prologue];
            graph.Blocks.Insert(graph.Blocks.IndexOf(graph.EntryBlock)+1,prologue);changed=true;
        }
        foreach(var block in graph.Blocks.ToArray())
        for(var index=0;index<block.Instructions.Count;index++)
        {
            var instruction=block.Instructions[index];
            // (gap-calls r6) a call lifted with its managed method as the target (an out-of-line `_inline` copy, a P/Invoke whose
            // wrapper was inlined) has that method's ABI as well (SimpleCamera.Pan: FastMath.RotationAxis's Quaternion in V0-V3)
            if(instruction.IsCall && (instruction.Operands[0] is Immediate address
                    && method.AppContext.MethodsByAddress.TryGetValue(address.UnsignedValue,out var targets) && targets.Count>=1
                    ? Cpp2IL.Core.InstructionSets.NewArmV8InstructionSet.RepresentativeCallee(targets)
                    : instruction.Operands[0] as MethodAnalysisContext) is { } target)
            {
                // (BDSP fork) folded bodies: the representative the call was lifted with (one ABI for all of them)
                var arguments=resolver.ResolveForManaged(target);
                // (BDSP fork) one name per call site: ResolveForManaged names a pair argument "pair_arg_<parameter index>" for EVERY
                // call, so a pair this pass cannot define silently took the previous call's definition in SSA (AnimationPlayer
                // .get_currentPlayable: op_Explicit received GetInput's argument, the mixer, instead of GetInput's result)
                var renamed=false;
                for(var k=0;k<arguments.Length;k++)
                    if(arguments[k] is Register {Name:var pairName} && pairName.StartsWith("pair_arg_"))
                    {arguments[k]=new Register(null,pairName+"_c"+serial++);renamed=true;}
                // (gap-calls r6) stack-passed arguments (V0-V7 used up by Vector3s: CollisionUtility.CollideObstacle(Vector3, Single,
                // Vector3, ...)): the lifted call's own operand there, which the stack analysis already named after its outgoing slot -
                // a fresh StackOffset from ResolveForManaged stayed 'stack[0]' (unknown operand) in the IL
                {
                    var argumentBase=instruction.OpCode==OpCode.CallVoid?1:2;
                    for(var k=0;k<arguments.Length;k++)
                        if(arguments[k] is StackOffset && argumentBase+k<instruction.Operands.Count
                            && instruction.Operands[argumentBase+k] is not StackOffset && instruction.Operands[argumentBase+k] is Register {Name:var slotName}
                            && slotName.StartsWith("stack_"))
                            arguments[k]=instruction.Operands[argumentBase+k];
                }
                var prefix=new List<Instruction>();
                // (gap-calls r6) an HFA AAPCS64 passed wholly on the stack (V0-V7 full): its lanes were stored to the outgoing
                // slots one by one (str s0, [sp]; str s1, [sp, #4] ...), so the struct is assembled from exactly those slot
                // writes; a lane slot this method never writes at the lane's width leaves the single-slot operand (refused)
                foreach(var (ordinal,type,lanes,slot) in StackParameters(target,arguments))
                {
                    // (2026-12-04 gap-boot) the outgoing area copied from one contiguous run of memory by stores of any width
                    // (EnvironmentController.SetLight: farColor = `ldr s16, [x22, #0xcc]; ldr x8, [x22, #0xd0]; ldr s17, [x22,
                    // #0xd8]; str s17, [sp, #0xc]; stur x8, [sp, #4]; str s16, [sp]` - g and b moved as one 8-byte lane pair):
                    // the argument is that memory read whole, as for a pair argument loaded by one ldp
                    if(StackAreaFromMemory(block,index,slot,TypeSizes.UnboxedSize(type,8)) is { } copied)
                    {
                        var whole=new Register(null,"hfa_stack_out_"+serial++);
                        prefix.Add(new Instruction(-1,OpCode.Move,whole,copied){NativeReadSize=(int)TypeSizes.UnboxedSize(type,8)});
                        arguments[ordinal]=whole;
                        continue;
                    }
                    // (2026-12-04 gap-boot r2) or copied from one contiguous run of OTHER frame bytes (OpLoadPokemonModel b__1: Item4
                    // of a returned tuple, `ldur x8, [sp, #0x2c]; str x8, [sp]; ldr s7, [sp, #0x34]; str s7, [sp, #8]`): that frame
                    // slot read whole - a field of what it holds, else FrameSlotAggregateArgument.Check refuses the body
                    if(StackAreaFromSlots(block,index,slot,TypeSizes.UnboxedSize(type,8)) is { } copiedSlot)
                    {
                        var whole=new Register(null,"hfa_stack_out_"+serial++);
                        var read=new Instruction(-1,OpCode.Move,whole,new Register(null,copiedSlot));
                        FrameSlotAggregateArgument.Register(read,type);
                        prefix.Add(read);
                        arguments[ordinal]=whole;
                        continue;
                    }
                    if(!lanes.All(field=>WritesSlot(graph,SlotName(slot+field.Offset),LaneWidth(field)))) continue;
                    var storage=new Register(null,"hfa_stack_out_"+serial++);
                    prefix.Add(Move(storage,new DefaultStructValue(type)));
                    foreach(var field in lanes)
                        prefix.Add(LaneMove(new MemoryOperand(storage,addend:field.Offset),new Register(null,SlotName(slot+field.Offset)),field));
                    arguments[ordinal]=storage;
                }
                foreach(var item in Parameters(target,arguments))
                {
                    // (gap-classmeta r7) every lane last set by a read of frame slot S + its offset, S one value (built in place by
                    // a constructor through its address: `ldp s0, s1, [sp]; ldr s2, [sp, #8]` after Vector3..ctor(&sp, ..)): the whole slot
                    if(FrameHfaSlot(graph,block,index,item.FirstLane,item.Fields,TypeSizes.UnboxedSize(item.Type,8)) is { } hfaSlot)
                    {
                        var whole=new Instruction(-1,OpCode.Move,item.Storage,new Register(null,hfaSlot));
                        FrameSlotAggregateArgument.Register(whole,item.Type);
                        prefix.Add(whole);
                        continue;
                    }
                    prefix.Add(Move(item.Storage,new DefaultStructValue(item.Type)));
                    for(var lane=0;lane<item.Fields.Length;lane++)
                        prefix.Add(LaneMove(new MemoryOperand(item.Storage,addend:item.Fields[lane].Offset),new Register(null,"V"+(item.FirstLane+lane)),item.Fields[lane]));
                }
                // a pair argument that is one whole struct value: both halves loaded from one struct in memory (ldp x0, x1,
                // [x19, #0x20]), the previous call's struct result still in X0:X1, the method's own pair parameter passed on, or
                // X0:X1 set per predecessor. (gap-calls r12) tried for every pair first, also one whose fields are all scalars: a
                // whole value instead of field stores rebuilding it from the registers (PlayableHandle, RenderBuffer: their fields
                // are not public - the rebuilt copy failed on CoreCLR); the lanes are unpacked only when no whole value is proven
                bool WholePair(Register storage,int first,bool laned)
                {
                    // (gap-memory r10) both halves read from one stack struct that only a callee wrote (decimal.TryParse(.., out
                    // num); ExecuteCalc(num, ..)): that struct is the argument - unpacking the halves wrote decimal's private fields
                    // and read the upper half from a slot SSA never saw written
                    if(AdjacentStackPairLoad(method,graph,block,index,first) is { } stackWhole)
                    {
                        prefix.Add(new Instruction(-1,OpCode.Move,storage,stackWhole){NativeReadSize=16});
                        return true;
                    }
                    // (a laned pair read at offset 0 of its base - a struct method's `this` or a ref - keeps the lanes: a whole read
                    // there is not typed; the old field-wise copy stays)
                    // (gap-memory r19) the halves loaded by one ldp from [B + off] that HeapFieldStackCopy also copied whole into a
                    // frame struct in this block (KinomiWork.UpdateGrowTime: `ldp x0, x1, [x8]; stp x0, x1, [sp, #0x10];
                    // CalcGrowCompleted(grow)` - grow = arr[i] walked by a byte offset): that frame struct is the argument (the same
                    // 16 bytes, nothing between writing memory or the slot), so the raw 8-byte halves of the element are not read
                    if(laned && AdjacentPairLoad(block,index,first,out _) is { Addend: 0 } atZero && FrameCopyOfPair(block,index,first,atZero) is { } frameCopy)
                    {
                        prefix.Add(new Instruction(-1,OpCode.Move,storage,frameCopy));
                        return true;
                    }
                    // (gap-classmeta r8, e2e battle: BattleAnimationPlayer.Initialize) offset 0 of an interior pointer `Add B, R, #off`
                    // (str x0, [x20, #0x30]! - x20 = &this._graph): the same bytes are [R + off], a typed field read of the whole struct
                    if(laned && AdjacentPairLoad(block,index,first,out var interiorAt) is { Addend: 0 } interiorZero
                        && RebaseInterior(block,interiorAt>=0?interiorAt:index,index,interiorZero) is { } rebased)
                    {
                        var read=new Instruction(-1,OpCode.Move,storage,rebased){NativeReadSize=16};
                        if(interiorAt<0) prefix.Add(read);
                        else {block.Instructions.Insert(interiorAt,read);index++;}
                        return true;
                    }
                    if(AdjacentPairLoad(block,index,first,out var earlyAt) is { } source && !(laned && source.Addend==0))
                    {
                        var read=new Instruction(-1,OpCode.Move,storage,source){NativeReadSize=16};
                        if(earlyAt<0) prefix.Add(read);
                        else {block.Instructions.Insert(earlyAt,read);index++;}
                        return true;
                    }
                    // (gap-classmeta r7) both halves loaded by one adjacent pair of 8-byte loads in an earlier block and carried to the
                    // call in callee-saved registers across other calls (op_Addition(this._currentNum, num): ldp x20, x21, [x19, #0x70];
                    // class init; mov x0, x20; mov x1, x21): the whole field read where the halves were loaded
                    if(laned && SavedPairLoad(block,index,first) is { Source.Addend: 0 } savedZero
                        && RebaseInterior(savedZero.Block,savedZero.At,savedZero.At,savedZero.Source) is { } savedRebased)   // (as above)
                    {
                        savedZero.Block.Instructions.Insert(savedZero.At,new Instruction(-1,OpCode.Move,storage,savedRebased){NativeReadSize=16});
                        if(ReferenceEquals(savedZero.Block,block) && savedZero.At<=index) index++;
                        return true;
                    }
                    if(SavedPairLoad(block,index,first) is { } saved && !(laned && saved.Source.Addend==0))   // (offset 0: as AdjacentPairLoad)
                    {
                        saved.Block.Instructions.Insert(saved.At,new Instruction(-1,OpCode.Move,storage,saved.Source){NativeReadSize=16});
                        if(ReferenceEquals(saved.Block,block) && saved.At<=index) index++;
                        return true;
                    }
                    if(SavedStackPairLoad(method,graph,block,index,first) is { } savedSlot)
                    {
                        savedSlot.Block.Instructions.Insert(savedSlot.At,new Instruction(-1,OpCode.Move,storage,savedSlot.Slot));
                        if(ReferenceEquals(savedSlot.Block,block) && savedSlot.At<=index) index++;
                        return true;
                    }
                    if(PairFromSavedCallResult(method,block,index,first,storage.Name) is { } savedResult)
                    {
                        savedResult.Block.Instructions.Insert(savedResult.At,new Instruction(-1,OpCode.Move,storage,new Register(null,"X0")));
                        if(ReferenceEquals(savedResult.Block,block) && savedResult.At<=index) index++;
                        return true;
                    }
                    if(first==0 && PairFromCallResult(method,block,index,storage.Name) is { } x0)
                    { prefix.Add(new Instruction(-1,OpCode.Move,storage,x0)); return true; }   // the previous call's struct result, still in X0:X1
                    if(PairFromIncoming(method,incoming,block,index,first,laned,laned?PairType(target,arguments,storage):null) is { } parameter)
                    { prefix.Add(new Instruction(-1,OpCode.Move,storage,parameter)); return true; }   // the method's own pair parameter, passed on
                    // (gap-classmeta) X0:X1 arriving from several predecessors, each an earlier call's struct result or a zeroed
                    // pair (`currentPlayable` inlined: op_Explicit(GetInput(..)) or default): the argument is set at the end of each
                    // (2026-12-04 gap-boot r2) both halves set to zero in the call's block (`mov x2, xzr; mov x3, xzr`): the default
                    // value (BattleSequenceSystem.OnComplete: camera.SetRotationFreeze(false) - its Nullable<Vector3> rot = default; a
                    // laned pair keeps its zeroed lanes, the same value)
                    if(!laned && ZeroPair(block,index,first) && PairType(target,arguments,storage) is { IsValueType: true, IsEnumType: false } zeroType)
                    { prefix.Add(Move(storage,new DefaultStructValue(zeroType))); return true; }
                    if(first==0 && PairFromPredecessors(method,block,index,storage) is { } perPredecessor)
                    {
                        foreach(var (predecessor,value) in perPredecessor)
                        {
                            var at=predecessor.Instructions.Count;
                            if(at>0 && predecessor.Instructions[^1].OpCode is OpCode.Jump) at--;
                            predecessor.Instructions.Insert(at,new Instruction(-1,OpCode.Move,storage,value));
                        }
                        return true;
                    }
                    return false;
                }
                foreach(var pair in Pairs(target,arguments).ToList())
                {
                    if(WholePair(pair.Storage,pair.FirstRegister,true)) continue;
                    prefix.Add(Move(pair.Storage,new DefaultStructValue(pair.Type)));
                    prefix.AddRange(UnpackPair(method,pair,ref serial));
                }
                // (BDSP fork) a pair whose fields are not all scalars (Playable { PlayableHandle }) has no lanes to unpack
                foreach(var (storage,first) in UnlanedPairs(target,arguments).ToList())
                    WholePair(storage,first,false);
                // (2026-12-04 gap-boot r2) a closed generic struct of 9..16 bytes, the LAST parameter, that the call sites' resolution
                // leaves as its two X registers (Nullable<Vector3>: no pair projection for generic instances there; the IL took the
                // first register as the whole value): both set to zero in the call's block is its default value
                // (BattleSequenceSystem.OnComplete: SetRotationFreeze(false) - `mov x2, xzr; mov x3, xzr`)
                if(target.Parameters.Count>0 && target.Parameters[^1].ParameterType is GenericInstanceTypeAnalysisContext { IsValueType: true, IsEnumType: false } lastGeneric
                    && !lastGeneric.HasAnyGenericParameters() && ClosedGenericValueLayout.LayoutFields(lastGeneric,8) is { Size: >= 9 and <= 16 }
                    && arguments.Length==target.Parameters.Count+(target.IsStatic?0:1)+1
                    && arguments[^2] is Register { Name: var lowName } && arguments[^1] is Register { Name: var highName }
                    && lowName.Length>=2 && lowName[0]=='X' && int.TryParse(lowName.AsSpan(1),out var lowRegister) && lowRegister<6
                    // (gap-verify r4) the pair occupies x[n] and x[n+1] at call sites now: the operand after it is the MethodInfo's x[n+2]
                    && highName=="X"+(lowRegister+2) && ZeroPair(block,index,lowRegister))
                {
                    var zeroed=new Register(null,"pair_zero_"+serial++);
                    prefix.Add(Move(zeroed,new DefaultStructValue(lastGeneric)));
                    arguments=arguments.Take(arguments.Length-2).Append(zeroed).ToArray();
                }
                if(prefix.Count>0 || renamed)
                {
                    block.Instructions.InsertRange(index,prefix);index+=prefix.Count;
                    var first=instruction.OpCode==OpCode.CallVoid?1:2;
                    var operands=instruction.Operands.Take(first).Concat(arguments).ToList();
                    instruction.SetOperands(operands);changed=true;
                }
                if(instruction.OpCode==OpCode.Call && Arm64HfaLayout.Fields(target.ReturnType) is { } fields)
                {
                    var result=new Register(null,"hfa_result_"+serial++);
                    instruction.Destination=result;
                    var suffix=fields.Select((field,lane)=>LaneMove(new Register(null,"V"+lane),new MemoryOperand(result,addend:field.Offset),field)).ToList();
                    // Call-block consumers require the actual call to remain
                    // last. Project lanes on a dedicated successor edge, not
                    // after the call inside its block.
                    var projection=new Block {ID=graph.Blocks.Max(b=>b.ID)+1,BlockType=BlockType.Fall,Instructions=suffix};
                    projection.Predecessors.Add(block);
                    projection.Successors=block.Successors;
                    foreach(var successor in projection.Successors)
                        for(var p=0;p<successor.Predecessors.Count;p++)
                            if(successor.Predecessors[p]==block) successor.Predecessors[p]=projection;
                    block.Successors=[projection];graph.Blocks.Add(projection);changed=true;
                }
                // (BDSP) a 9..16-byte struct comes back in X0:X1; X0 stays the struct value (existing convention), X1 is
                // its upper 8 bytes packed - not the stale pre-call X1 (Macro.GetValue(..) passed on to Macro.ParseX(Value)).
                // (gap-calls r12) per call site, also a closed generic struct of 9..16 bytes that is no HFA (ValueTuple<string, string>,
                // KeyValuePair<int, string>): its per-instantiation layout. Only X1 is written here (the call clobbers it natively), so a
                // body that never reads X1 after the call is unchanged; one that did read the stale pre-call X1 now reads Item2
                else if(instruction.OpCode==OpCode.Call && (Arm64CallingConventionResolver.PairSize(target.ReturnType)>0
                        ? ReturnPairFields(target.ReturnType) : GenericReturnPairFields(target.ReturnType, structHalves: true)) is { } pairFields
                    && instruction.Destination is Register { Name: "X0" } x0)
                {
                    var suffix=PackPair(method,new Pair(x0,target.ReturnType,0,pairFields),ref serial,onlyHalf:1).ToList();
                    var projection=new Block {ID=graph.Blocks.Max(b=>b.ID)+1,BlockType=BlockType.Fall,Instructions=suffix};
                    PairResultProjections.AddOrUpdate(projection,projection);
                    projection.Predecessors.Add(block);
                    projection.Successors=block.Successors;
                    foreach(var successor in projection.Successors)
                        for(var p=0;p<successor.Predecessors.Count;p++)
                            if(successor.Predecessors[p]==block) successor.Predecessors[p]=projection;
                    block.Successors=[projection];graph.Blocks.Add(projection);changed=true;
                }
            }
            else if(instruction.OpCode==OpCode.Return && Arm64HfaLayout.Fields(method.ReturnType) is { } fields)
            {
                var result=new Register(null,"hfa_return_"+serial++);
                var prefix=new List<Instruction>{Move(result,new DefaultStructValue(method.ReturnType))};
                prefix.AddRange(fields.Select((field,lane)=>LaneMove(new MemoryOperand(result,addend:field.Offset),new Register(null,"V"+lane),field)));
                block.Instructions.InsertRange(index,prefix);index+=prefix.Count;
                instruction.SetOperands(result);changed=true;
            }
        }
        return changed;
    }

    // An HFA that does not fit entirely in V0-V7 is passed wholly on the stack.
    // StackAnalyzer names each scalar load independently; do not seed stack_0
    // itself as both a whole Vector3 parameter and its first Single lane.
    internal static bool RecoverIncomingStackHfas(MethodAnalysisContext method, IOperand[] incoming)
    {
        var changed=false;
        var graph=method.ControlFlowGraph!;
        for(var p=0;p<method.Parameters.Count;p++)
        {
            var ordinal=p+(method.IsStatic?0:1);
            var type=method.Parameters[p].ParameterType;
            if(Arm64HfaLayout.Fields(type) is not { } fields
                || incoming[ordinal] is not StackOffset offset
                || method.ParameterOperands.Count<=ordinal
                || method.ParameterOperands[ordinal] is not Register parameter
                || parameter.Name!="stack_"+offset.Offset.ToString("X")) continue;
            var size=TypeSizes.UnboxedSize(type,8);
            var loads=new List<(Instruction Load,Arm64HfaLayout.Lane Field)>();
            var valid=true;
            foreach(var instruction in graph.Instructions)
            foreach(var operand in instruction.Operands)
            foreach(var register in StorageRegisters(operand))
            {
                if(!register.Name.StartsWith("stack_",System.StringComparison.Ordinal)
                    || !int.TryParse(register.Name.Substring(6),System.Globalization.NumberStyles.AllowHexSpecifier,
                        System.Globalization.CultureInfo.InvariantCulture,out var slot)
                    || slot<offset.Offset || slot>=offset.Offset+size) continue;
                var field=fields.SingleOrDefault(f=>f.Offset==slot-offset.Offset);
                // Only exact native scalar reads are proven. Writes, addresses,
                // ABI call operands, partial/unknown widths and other uses veto
                // this parameter rather than inventing its contents.
                if(operand is not Register || instruction.OpCode!=OpCode.Move
                    || instruction.Operands.Count!=2 || !ReferenceEquals(operand,instruction.Operands[1])
                    || instruction.Destination is not Register || field==null
                    || instruction.NativeReadSize<=0
                    || instruction.NativeReadSize!=TypeSizes.UnboxedSize(field.FieldType,8))
                { valid=false; break; }
                loads.Add((instruction,field));
            }
            if(!valid || loads.Count==0) continue;
            var storage=new Register(null,"hfa_stack_arg_"+p);
            method.ParameterOperands[ordinal]=storage;
            foreach(var (load,field) in loads)
                load.SetOperand(1,new MemoryOperand(storage,addend:field.Offset));
            changed=true;
        }
        return changed;
    }

    private static IEnumerable<Register> StorageRegisters(IOperand operand)
    {
        if(operand is Register register) yield return register;
        else if(operand is AddressOf address)
            foreach(var nested in StorageRegisters(address.Target)) yield return nested;
        else if(operand is MemoryOperand memory)
        {
            if(memory.Base!=null)
                foreach(var nested in StorageRegisters(memory.Base)) yield return nested;
            if(memory.Index!=null)
                foreach(var nested in StorageRegisters(memory.Index)) yield return nested;
        }
    }

    // (gap-classmeta r7) pre-SSA: V[firstLane + k] last written in this block before the call (no call between) by a plain read of
    // the frame slot S + lane k's offset, for every lane, and [S, S + size) one value: S
    private static string? FrameHfaSlot(ISILControlFlowGraph graph, Block block, int callIndex, int firstLane, Arm64HfaLayout.Lane[] lanes, long size)
    {
        if (lanes.Length < 2) return null;
        long? start = null; string? startName = null;
        for (var lane = 0; lane < lanes.Length; lane++)
        {
            var name = "V" + (firstLane + lane); string? slot = null; var readAt = -1;
            for (var k = callIndex - 1; k >= 0; k--)
            {
                var i = block.Instructions[k];
                if (i.IsCall) return null;
                if (i.Destination is not Register { Name: var d } || d != name) continue;
                if (i is not { OpCode: OpCode.Move, Operands: [_, Register { Name: var source }] } || !TrySlot(source, out _)) return null;
                slot = source; readAt = k; break;
            }
            if (slot == null || !TrySlot(slot, out var offset)) return null;
            for (var k = readAt + 1; k < callIndex; k++)
                if (block.Instructions[k].Destination is Register { Name: var w } && TrySlot(w, out var wo) && start is { } s0 && wo >= s0 && wo < s0 + size)
                    return null;
            if (lanes[lane].Offset == 0) { start = offset; startName = slot; }
            else if (start == null || offset != start + lanes[lane].Offset) return null;
        }
        return start is { } s && FrameSlotAggregateArgument.WholeRegion(graph, s, size) ? startName : null;
    }

    private static string SlotName(long offset) => offset < 0 ? $"stack_-{-offset:X}" : $"stack_{offset:X}";

    // (2026-12-04 gap-boot) the outgoing stack bytes [slot, slot + size) as the call sees them, when every byte was last written in
    // the call's block (after its last earlier call) by a store of a register that a load of the same width from [base + k] set
    // there, all bytes from one base at one contiguous run (byte b at addend0 + b - slot), the base not rewritten and no store
    // through memory between the first of those loads and the call: [base + addend0] read whole at the call. Anything else: null.
    // (gap-boot r2) the outgoing bytes [slot, slot + size) each last written in the call's block (after its last call) by a store of a
    // register a load of the same width from frame slot F + k set, all from one contiguous run F..F+size; nothing writes that run
    // between the first load and the call: the name of the slot at F. Anything else: null.
    private static string? StackAreaFromSlots(Block block,int callIndex,long slot,long size)
    {
        if(size is <= 0 or > 64) return null;
        var source=new long?[size];
        var firstLoad=callIndex;
        for(var k=callIndex-1;k>=0;k--)
        {
            var store=block.Instructions[k];
            if(store.IsCall) break;
            if(store is not {OpCode:OpCode.Move,Operands:[Register {Name:var name},Register {Name:var value}],NativeWriteSize:var width and >0}
                || !TrySlot(name,out var at) || at+width<=slot || at>=slot+size) continue;
            long? loadedAt=null;
            for(var j=k-1;j>=0;j--)
            {
                var def=block.Instructions[j];
                if(def.IsCall) return null;
                if(def.Destination is not Register {Name:var written} || written!=value) continue;
                if(def is not {OpCode:OpCode.Move,Operands:[_,Register {Name:var from}]} || def.NativeReadSize!=width || !TrySlot(from,out var fromAt)) return null;
                loadedAt=fromAt;firstLoad=System.Math.Min(firstLoad,j);
                break;
            }
            if(loadedAt is not { } load) return null;
            for(var b=0;b<width;b++)
            {
                var offset=at+b-slot;
                if(offset<0 || offset>=size || source[offset]!=null) continue;
                source[offset]=load+b;
            }
        }
        if(source.Any(x=>x==null)) return null;
        var first=source[0]!.Value;
        for(var o=1;o<size;o++) if(source[o]!.Value!=first+o) return null;
        if(first<slot+size && slot<first+size) return null;
        for(var k=firstLoad;k<callIndex;k++)
            if(block.Instructions[k] is var i && (i.IsCall || i.Destination is MemoryOperand
                || i.Destination is Register {Name:var w} && TrySlot(w,out var wAt) && wAt<first+size && first<wAt+System.Math.Max(1,i.NativeWriteSize)))
                return null;
        return SlotName(first);
    }

    private static MemoryOperand? StackAreaFromMemory(Block block,int callIndex,long slot,long size)
    {
        if(size is <= 0 or > 64) return null;
        var source=new (string Base,long Address)?[size];
        var firstLoad=callIndex;
        for(var k=callIndex-1;k>=0;k--)
        {
            var store=block.Instructions[k];
            if(store.IsCall) break;
            if(store is not {OpCode:OpCode.Move,Operands:[Register {Name:var name},Register {Name:var value}],NativeWriteSize:var width and >0}
                || !TrySlot(name,out var at) || at+width<=slot || at>=slot+size) continue;
            // the register's value at the store: the latest write of it before, in this block after any call
            MemoryOperand? loaded=null;
            for(var j=k-1;j>=0;j--)
            {
                var def=block.Instructions[j];
                if(def.IsCall) return null;
                if(def.Destination is not Register {Name:var written} || written!=value) continue;
                if(def is not {OpCode:OpCode.Move,Operands:[_,MemoryOperand {Base:Register {Name:var b},Index:null,Scale:0} m]}
                   || def.NativeReadSize!=width || b is "X31" or "SP" or "X29" || b.StartsWith("stack_",System.StringComparison.Ordinal)) return null;
                loaded=m;firstLoad=System.Math.Min(firstLoad,j);
                break;
            }
            if(loaded is not { } load) return null;
            for(var b=0;b<width;b++)
            {
                var offset=at+b-slot;
                if(offset<0 || offset>=size || source[offset]!=null) continue;   // outside, or a later store wins
                source[offset]=(((Register)load.Base!).Name,load.Addend+b);
            }
        }
        if(source.Any(x=>x==null)) return null;
        var first=source[0]!.Value;
        for(var o=1;o<size;o++)
            if(source[o]!.Value.Base!=first.Base || source[o]!.Value.Address!=first.Address+o) return null;
        for(var k=firstLoad;k<callIndex;k++)
        {
            var i=block.Instructions[k];
            if(i.IsCall || i.Destination is MemoryOperand || i.Destination is Register {Name:var w} && w==first.Base) return null;
        }
        return new MemoryOperand(new Register(null,first.Base),addend:first.Address);
    }

    private static bool TrySlot(string name,out long offset)
    {
        offset=0;
        if(!name.StartsWith("stack_",System.StringComparison.Ordinal)) return false;
        var text=name.Substring(6);var negative=text.StartsWith('-');
        if(!long.TryParse(negative?text.Substring(1):text,System.Globalization.NumberStyles.AllowHexSpecifier,
            System.Globalization.CultureInfo.InvariantCulture,out offset)) return false;
        if(negative) offset=-offset;
        return true;
    }

    private static int LaneWidth(Arm64HfaLayout.Lane lane)=>(int)TypeSizes.UnboxedSize(lane.FieldType,8);

    private static bool WritesSlot(ISILControlFlowGraph graph,string slot,int width)=>graph.Instructions.Any(instruction=>
        instruction.OpCode==OpCode.Move && instruction.Destination is Register {Name:var name} && name==slot && instruction.NativeWriteSize==width);

    // the HFA parameters that did not fit in V0-V7 (so went wholly to the stack) whose call operand is a named outgoing slot
    private static IEnumerable<(int Ordinal,TypeAnalysisContext Type,Arm64HfaLayout.Lane[] Fields,long Slot)> StackParameters(MethodAnalysisContext method,IOperand[] operands)
    {
        var floating=0;
        for(var p=0;p<method.Parameters.Count;p++)
        {
            var type=method.Parameters[p].ParameterType;
            if(Arm64HfaLayout.Fields(type) is { } fields)
            {
                var ordinal=p+(method.IsStatic?0:1);
                if(floating+fields.Length<=8) floating+=fields.Length;
                else
                {
                    floating=8;
                    if(ordinal<operands.Length && operands[ordinal] is Register {Name:var name} && TrySlot(name,out var slot))
                        yield return (ordinal,type,fields,slot);
                }
            }
            else if(BaseCallingConventionResolver.IsFloatingPoint(type)) floating++;
        }
    }

    private static IEnumerable<(Register Storage,TypeAnalysisContext Type,Arm64HfaLayout.Lane[] Fields,int FirstLane)> Parameters(MethodAnalysisContext method,IOperand[] operands)
    {
        var floating=0;
        for(var p=0;p<method.Parameters.Count;p++)
        {
            var type=method.Parameters[p].ParameterType;
            if(Arm64HfaLayout.Fields(type) is { } fields)
            {
                var ordinal=p+(method.IsStatic?0:1);
                if(floating+fields.Length<=8 && operands[ordinal] is Register register)
                {
                    yield return (register,type,fields,floating);
                    floating+=fields.Length;
                }
                else floating=8;
            }
            else if(BaseCallingConventionResolver.IsFloatingPoint(type)) floating++;
        }
    }

    // (BDSP 2026-12-01) A 9..16-byte struct passed in X[n], X[n+1] (Arm64CallingConventionResolver.PairSize): every field
    // an integer, enum, bool, char or reference of 1/2/4/8 bytes inside one 8-byte half. Others are not projected (their
    // register uses stay unbound, so the unassigned/marker gates refuse the body).
    internal sealed record Pair(Register Storage, TypeAnalysisContext Type, int FirstRegister, (FieldAnalysisContext Field, long Offset, int Size, TypeAnalysisContext Storage)[] Fields);

    // the pair arguments Pairs() cannot project (PairFields null), with their first X register
    private static IEnumerable<(Register Storage, int First)> UnlanedPairs(MethodAnalysisContext method, IOperand[] operands, bool all = false, bool generic = false)
    {
        var integer = method.IsStatic ? 0 : 1;
        for (var p = 0; p < method.Parameters.Count && integer < 8; p++)
        {
            var type = method.Parameters[p].ParameterType;
            var ordinal = p + (method.IsStatic ? 0 : 1);
            if (Arm64CallingConventionResolver.PairSize(type, generic) > 0)
            {
                if (operands.Length > ordinal && operands[ordinal] is Register { Name: var name } storage && name.StartsWith("pair_arg_")
                    && (all || PairFields(type) == null))
                    yield return (storage, integer);
                if (operands.Length > ordinal && operands[ordinal] is Register) integer += 2; else integer = 8;
            }
            // (gap-verify r4) a closed generic pair passed as its first register still occupies two (see the resolver)
            else if (Arm64CallingConventionResolver.GenericCallSitePair(type)) integer += 2;
            else if (Arm64HfaLayout.Fields(type) == null && !BaseCallingConventionResolver.IsFloatingPoint(type)) integer++;
        }
    }

    // (gap-classmeta) the pair argument in X0:X1 at a call whose block has several predecessors and writes neither register before
    // the call: per predecessor (each with this block as its only successor) the value X0:X1 hold at its end - an earlier call's
    // result of the argument's type (PairResultBefore), or both registers last set to 0 there (default). Null unless every one is.
    private static List<(Block, IOperand)>? PairFromPredecessors(MethodAnalysisContext method, Block block, int callIndex, Register storage)
    {
        if (block.Predecessors.Count < 2 || block.Instructions.Take(callIndex).Any(i => i.IsCall
                || i.Destination is Register { Name: "X0" or "X1" })) return null;
        var call = block.Instructions[callIndex];
        if (call.Operands[0] is not Immediate address || !method.AppContext.MethodsByAddress.TryGetValue(address.UnsignedValue, out var callees)
            || callees.Count == 0) return null;
        var callee = Cpp2IL.Core.InstructionSets.NewArmV8InstructionSet.RepresentativeCallee(callees);
        var args = method.AppContext.InstructionSet.CallingConventionResolver!.ResolveForManaged(callee);
        var ordinal = -1;
        for (var k = 0; k < args.Length; k++)
            if (args[k] is Register { Name: var n } && storage.Name.StartsWith(n + "_c")) { ordinal = k; break; }
        var paramIndex = ordinal - (callee.IsStatic ? 0 : 1);
        if (ordinal < 0 || paramIndex < 0 || paramIndex >= callee.Parameters.Count) return null;
        var wanted = callee.Parameters[paramIndex].ParameterType;
        if (!wanted.IsValueType) return null;
        var result = new List<(Block, IOperand)>();
        foreach (var predecessor in block.Predecessors.Distinct())
        {
            if (predecessor.Successors.Count != 1) return null;
            IOperand? value = ZeroPairAtEnd(predecessor) ? new DefaultStructValue(wanted)
                : PairResultBefore(method, predecessor, predecessor.Instructions.Count, wanted, allowOwnX1: true);
            if (value == null) return null;
            result.Add((predecessor, value));
        }
        return result;
    }

    // X0 and X1 both last written as 0 in this block (mov x0, xzr; mov x1, xzr), nothing called after
    private static bool ZeroPairAtEnd(Block block)
    {
        bool? x0 = null, x1 = null;
        for (var k = block.Instructions.Count - 1; k >= 0 && (x0 == null || x1 == null); k--)
        {
            var i = block.Instructions[k];
            if (i.IsCall) return false;
            if (i.Destination is Register { Name: "X0" } && x0 == null) x0 = i is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 }] };
            if (i.Destination is Register { Name: "X1" } && x1 == null) x1 = i is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 }] };
        }
        return x0 == true && x1 == true;
    }

    // (gap-classmeta) PairFromCallResult's walk from an arbitrary point: X0 last written by a call returning `wanted`, X1 since only
    // by that call's projection (a later block)
    private static Register? PairResultBefore(MethodAnalysisContext method, Block block, int end, TypeAnalysisContext wanted, bool allowOwnX1)
    {
        var x1Writers = 0;
        var current = block;
        for (var hop = 0; hop < 4 && current != null; hop++)
        {
            for (var k = end - 1; k >= 0; k--)
            {
                var i = current.Instructions[k];
                if (i.IsCall)
                {
                    if (i.Destination is not Register { Name: "X0" } || i.Operands[0] is not Immediate producerAddress
                        || !method.AppContext.MethodsByAddress.TryGetValue(producerAddress.UnsignedValue, out var producers) || producers.Count == 0
                        || !producers.All(producer => TrivialConstructorRecovery.SameType(producer.ReturnType, wanted))) return null;
                    // X1 may only have been written in a block after the call's (its projection)
                    return x1Writers == 0 || hop >= 1 ? new Register(null, "X0") : null;
                }
                if (i.Destination is Register { Name: "X0" }) return null;
                if (i.Destination is Register { Name: "X1" })
                {
                    if (hop == 0 && !allowOwnX1) return null;
                    if (hop == 0) return null; // a write of X1 in the predecessor itself is not a projection we can prove
                    x1Writers++;
                }
            }
            if (current.Predecessors.Count != 1) return null;
            current = current.Predecessors[0]; end = current.Instructions.Count;
        }
        return null;
    }

    // (BDSP fork) a pair argument in X0:X1 that is the result of an earlier call: X0 last written (this block, then up to three
    // single-predecessor blocks back - the pair projection block sits between) by a call returning that very struct type, and
    // X1 written since only by that call's projection (its upper half). Then the argument is that result: X0. Anything else:
    // null - the argument stays undefined and the body is refused downstream, never silently another value.
    private static Register? PairFromCallResult(MethodAnalysisContext method, Block block, int callIndex, string storageName)
    {
        if (PairArgumentType(method, block.Instructions[callIndex], storageName) is not { } wanted) return null;
        return PairResultAt(method, block, callIndex, wanted) ? new Register(null, "X0") : null;
    }

    // the declared type of the pair argument `storageName` (pair_arg_<n>_c<k>) of this call
    private static TypeAnalysisContext? PairArgumentType(MethodAnalysisContext method, Instruction call, string storageName)
    {
        if (call.Operands[0] is not Immediate address || !method.AppContext.MethodsByAddress.TryGetValue(address.UnsignedValue, out var callees)
            || callees.Count == 0) return null;
        var callee = Cpp2IL.Core.InstructionSets.NewArmV8InstructionSet.RepresentativeCallee(callees);
        var resolver = method.AppContext.InstructionSet.CallingConventionResolver!;
        var args = resolver.ResolveForManaged(callee);
        var ordinal = -1;
        for (var k = 0; k < args.Length; k++)
            if (args[k] is Register { Name: var n } && storageName.StartsWith(n + "_c")) { ordinal = k; break; }
        if (ordinal < 0) return null;
        var paramIndex = ordinal - (callee.IsStatic ? 0 : 1);
        if (paramIndex < 0 || paramIndex >= callee.Parameters.Count) return null;
        return callee.Parameters[paramIndex].ParameterType;
    }

    // (gap-memory r19) the pair argument's halves are, on every path, register copies of X0 and X1 made in one block right after a
    // call returning the argument's type (AnimationClipPlayable p = (AnimationClipPlayable)GetInput(..): `mov x19, x0; mov x20, x1;
    // IsValid(p); mov x0, x19; mov x1, x20; GetTime(p)` - PokemonPlayable.OnUpdate): that result, taken where the copies were made
    private static (Block Block, int At)? PairFromSavedCallResult(MethodAnalysisContext method, Block block, int callIndex, int first, string storageName)
    {
        if (PairArgumentType(method, block.Instructions[callIndex], storageName) is not { } wanted) return null;
        Instruction? lowCopy = null, highCopy = null;
        if (CopyOrigin(block, callIndex, "X" + first, "X0", [], ref lowCopy) != true || CopyOrigin(block, callIndex, "X" + (first + 1), "X1", [], ref highCopy) != true
            || lowCopy == null || highCopy == null || ReferenceEquals(lowCopy, highCopy)) return null;
        if (!CopyHomes.TryGetValue(lowCopy, out var home) || !CopyHomes.TryGetValue(highCopy, out var highHome) || !ReferenceEquals(home, highHome)) return null;
        int a = home.Instructions.IndexOf(lowCopy), b = home.Instructions.IndexOf(highCopy);
        // the register copied second is not written after the first copy (ConnectInput(layerMixer, ..): `mov x22, x0; add x0, x21,
        // #0x20; mov x23, x1` - X0 reused once copied)
        var later = a < b ? "X1" : "X0";
        for (var k = System.Math.Min(a, b) + 1; k < System.Math.Max(a, b); k++)
            if (home.Instructions[k].IsCall || home.Instructions[k].Destination is Register { Name: var w } && w == later) return null;
        var at = System.Math.Min(a, b);
        return PairResultAt(method, home, at, wanted) ? (home, at) : null;
    }

    private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<Instruction, Block> CopyHomes = new();

    // the one `Move r, <source>` whose copy of `source` the register `name` holds at (block, index) on every path, through
    // register-to-register moves (a caller-saved register may not cross a call); true with `copy` set, null when unproven
    private static bool? CopyOrigin(Block block, int index, string name, string source, HashSet<(Block, string)> visiting, ref Instruction? copy)
    {
        for (var k = index - 1; k >= 0; k--)
        {
            var i = block.Instructions[k];
            if (i.IsCall && CallerSaved(name)) return null;
            if (i.Destination is Register { Name: var written } && written == name)
            {
                if (i is not { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, Register { Name: var from }] } || !from.StartsWith('X')) return null;
                if (from == source && name != source)
                {
                    if (copy != null && !ReferenceEquals(copy, i)) return null;
                    copy = i; CopyHomes.AddOrUpdate(i, block);
                    return true;
                }
                if (from == source) return null;
                name = from; continue;
            }
        }
        if (block.Predecessors.Count == 0 || Prologues.TryGetValue(block, out _)) return null;
        if (!visiting.Add((block, name))) return false;
        bool? found = false;
        foreach (var predecessor in block.Predecessors)
        {
            var r = CopyOrigin(predecessor, predecessor.Instructions.Count, name, source, visiting, ref copy);
            if (r == null) return null;
            if (r == true) found = true;
        }
        return found;
    }

    // X0 at (block, end) is the result of a call returning `wanted`: X0 last written (this block, then up to three single-predecessor
    // blocks back - the pair projection block sits between) by that call, X1 written since only by its projection
    private static bool PairResultAt(MethodAnalysisContext method, Block block, int at, TypeAnalysisContext wanted)
    {
        var callIndex = at;
        var x1Writers = 0;
        var current = block; var end = callIndex;
        for (var hop = 0; hop < 4 && current != null; hop++)
        {
            for (var k = end - 1; k >= 0; k--)
            {
                var i = current.Instructions[k];
                if (i.IsCall)
                {
                    if (i.Destination is not Register { Name: "X0" } || i.Operands[0] is not Immediate producerAddress
                        || !method.AppContext.MethodsByAddress.TryGetValue(producerAddress.UnsignedValue, out var producers) || producers.Count == 0
                        // (BDSP fork) folded bodies (GetInput<AnimationMixerPlayable> / GetInput<...>): every one returns that type
                        || !producers.All(producer => TrivialConstructorRecovery.SameType(producer.ReturnType, wanted))) return false;
                    // X1 written only in the projection block after this call (hop 1 = the block right after it)
                    return x1Writers == 0 || hop >= 1;
                }
                if (i.Destination is Register { Name: "X0" }) return false;
                if (i.Destination is Register { Name: "X1" })
                {
                    if (hop == 0) return false;              // X1 changed after the projection, in the argument's own block
                    x1Writers++;
                }
            }
            if (current.Predecessors.Count != 1) return false;
            current = current.Predecessors[0]; end = current.Instructions.Count;
        }
        return false;
    }

    // (BDSP fork) an unlaned pair argument whose halves X[first], X[first+1] are, on every path from the entry, unmodified copies
    // of the two registers that brought in one of this method's own unlaned pair parameters (CheckForFadeOut(Playable playable,
    // ..): mov x21, x1; mov x20, x2; .. mov x0, x21; mov x1, x20; bl GetDuration<Playable>): the argument is that parameter.
    // Before the per-call renaming the argument took the parameter's name only when both indices happened to match.
    private static Register? PairFromIncoming(MethodAnalysisContext method, IOperand[] incoming, Block block, int callIndex, int first,
        bool laned = false, TypeAnalysisContext? expected = null)
    {
        var low = EntryCopyOf(block, callIndex, "X" + first, []);
        var high = EntryCopyOf(block, callIndex, "X" + (first + 1), []);
        if (low is not { } l || high is not { } h || l == "" || h == "") return null;
        foreach (var (storage, register) in UnlanedPairs(method, incoming, all: true, generic: true))
            if (l == "X" + register && h == "X" + (register + 1))
            {
                // (gap-classmeta r7) a laned pair argument (its halves reach the call as the entry registers through the prologue
                // that packs this method's own pair parameter: Xoroshiro128PlusRNG(decimal) -> new Xoroshiro128Plus(bits)) is the
                // parameter only when it has the argument's type and the body never writes the parameter: else the lanes are unpacked
                if (laned && (expected == null || OwnParameterType(method, incoming, storage) is not { } own || own.FullName != expected.FullName
                        || WritesStorage(method.ControlFlowGraph!, storage))) return null;
                return storage;
            }
        return null;
    }

    // (gap-classmeta r7) the synthetic blocks that project this method's own parameters: they only re-materialise the entry registers
    private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<Block, Block> Prologues = new();
    // (gap-memory r19) the blocks packing a pair result's upper half into X1 right after its call (X1 still that half)
    private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<Block, Block> PairResultProjections = new();

    private static TypeAnalysisContext? PairType(MethodAnalysisContext target, IOperand[] arguments, Register storage)
    {
        for (var k = 0; k < arguments.Length; k++)
            if (arguments[k] is Register { Name: var name } && name == storage.Name)
            {
                var p = k - (target.IsStatic ? 0 : 1);
                return p >= 0 && p < target.Parameters.Count ? target.Parameters[p].ParameterType : null;
            }
        return null;
    }

    private static TypeAnalysisContext? OwnParameterType(MethodAnalysisContext method, IOperand[] incoming, Register storage)
    {
        for (var k = 0; k < incoming.Length; k++)
            if (incoming[k] is Register { Name: var name } && name == storage.Name)
            {
                var p = k - (method.IsStatic ? 0 : 1);
                return p >= 0 && p < method.Parameters.Count ? method.Parameters[p].ParameterType : null;
            }
        return null;
    }

    // a write of the parameter storage (whole or a field), its address taken, or a method called with it as the receiver, outside
    // the prologue
    private static bool WritesStorage(ISILControlFlowGraph graph, Register storage)
    {
        foreach (var block in graph.Blocks)
        {
            if (Prologues.TryGetValue(block, out _)) continue;
            foreach (var i in block.Instructions)
            {
                if (i.Destination is Register { Name: var d } && d == storage.Name) return true;
                if (i.Destination is MemoryOperand { Base: Register { Name: var b } } && b == storage.Name) return true;
                foreach (var operand in i.Operands)
                    if (operand is AddressOf { Target: Register { Name: var a } } && a == storage.Name) return true;
                var receiverAt = i.OpCode == OpCode.CallVoid ? 1 : 2;
                if (i.IsCall && i.Operands.Count > receiverAt && i.Operands[receiverAt] is Register { Name: var receiver }
                    && receiver == storage.Name && i.Operands[0] is not MethodAnalysisContext { IsStatic: true }) return true;
            }
        }
        return false;
    }

    // (gap-classmeta r7) X[first], X[first+1] at (block, callIndex) are, on every path, register copies of the two halves of one
    // `ldp` (8-byte loads of [B + o] and [B + o + 8], B not rewritten between them, no call or store between them) in one block:
    // that block and the index right after the later load
    private static (Block Block, int At, MemoryOperand Source)? SavedPairLoad(Block block, int callIndex, int first)
    {
        Instruction? lowLoad = null, highLoad = null;
        if (LoadOrigin(block, callIndex, "X" + first, [], ref lowLoad) != true || LoadOrigin(block, callIndex, "X" + (first + 1), [], ref highLoad) != true
            || lowLoad is not { OpCode: OpCode.Move, NativeReadSize: 8, Operands: [_, MemoryOperand { Base: Register lowBase, Index: null, Scale: 0 } lo] }
            || highLoad is not { OpCode: OpCode.Move, NativeReadSize: 8, Operands: [_, MemoryOperand { Base: Register highBase, Index: null, Scale: 0 } hi] }
            || lowBase.Name != highBase.Name || hi.Addend != lo.Addend + 8 || lo.Addend < 0 || lowBase.Name is "X31" or "SP" or "X29") return null;
        var home = LoadHomes.TryGetValue(lowLoad, out var h) ? h : null;
        if (home == null || !LoadHomes.TryGetValue(highLoad, out var highHome) || !ReferenceEquals(home, highHome)) return null;
        int a = home.Instructions.IndexOf(lowLoad), b = home.Instructions.IndexOf(highLoad);
        for (var k = System.Math.Min(a, b) + 1; k < System.Math.Max(a, b); k++)
        {
            var i = home.Instructions[k];
            if (i.IsCall || i.NativeWriteSize > 0 || i.Destination is MemoryOperand || i.Destination is Register { Name: var w } && w == lowBase.Name) return null;
        }
        return (home, System.Math.Max(a, b) + 1, new MemoryOperand(lo.Base, addend: lo.Addend));
    }

    private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<Instruction, Block> LoadHomes = new();

    // the one load instruction whose value `name` holds at (block, index) on every path, following register-to-register moves back
    // (a caller-saved register may not cross a call): true with `load` set, null when unproven; false for a path that only loops back
    private static bool? LoadOrigin(Block block, int index, string name, HashSet<(Block, string)> visiting, ref Instruction? load)
    {
        for (var k = index - 1; k >= 0; k--)
        {
            var i = block.Instructions[k];
            if (i.IsCall && CallerSaved(name)) return null;
            if (i.Destination is Register { Name: var written } && written == name)
            {
                if (i is { OpCode: OpCode.Move, Operands: [_, Register { Name: var source }] } && source.StartsWith('X')) { name = source; continue; }
                // (gap-memory r19) a frame slot read (`Move X21, stack_-50`) is a load as well (SavedStackPairLoad's)
                if (i is not { OpCode: OpCode.Move, Operands: [_, MemoryOperand or Register { Name: ['s', 't', 'a', 'c', 'k', '_', ..] }] }
                    || load != null && !ReferenceEquals(load, i)) return null;
                load = i; LoadHomes.AddOrUpdate(i, block);
                return true;
            }
            if (i.IsCall && i.Destination is Register { Name: var d } && d == name) return null;
        }
        if (block.Predecessors.Count == 0 || Prologues.TryGetValue(block, out _)) return null;
        if (!visiting.Add((block, name))) return false;
        bool? found = false;
        foreach (var predecessor in block.Predecessors)
        {
            var r = LoadOrigin(predecessor, predecessor.Instructions.Count, name, visiting, ref load);
            if (r == null) return null;
            if (r == true) found = true;
        }
        return found;
    }

    // (gap-calls r15) entry-prologue moves that only project a pair parameter's halves into X[n], X[n+1]: the entry registers
    private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<Instruction, string> EntryHalves = new();

    // (gap-calls r15) a pair's leaves through nested non-generic structs (each a scalar, a reference or a float inside one 8-byte
    // half), a closed generic pair by its per-instantiation top fields; null otherwise. Accessible: every field on the leaf's path
    // public, declared in the reading method's assembly, or not a framework type's (null method: not checked)
    internal sealed record PairLeaf(FieldAnalysisContext Field, long Offset, int Size, TypeAnalysisContext Type, bool Accessible);

    internal static List<PairLeaf>? NestedPairLeaves(TypeAnalysisContext type, MethodAnalysisContext? reader = null)
    {
        bool Open(FieldAnalysisContext field)
        {
            if (reader == null) return true;
            var declared = field is ConcreteGenericFieldAnalysisContext concrete ? concrete.BaseFieldContext : field;
            if ((declared.Attributes & System.Reflection.FieldAttributes.FieldAccessMask) == System.Reflection.FieldAttributes.Public
                || ReferenceEquals(declared.DeclaringType?.DeclaringAssembly, reader.DeclaringType?.DeclaringAssembly)) return true;
            // a framework type's non-public field is Mono 2019's, not .NET's (graft diffscan's bclfield): never read
            var assembly = declared.DeclaringType?.DeclaringAssembly.Definition.AssemblyName.Name ?? "";
            return !(assembly == "mscorlib" || assembly == "netstandard" || assembly.StartsWith("System", StringComparison.Ordinal));
        }
        var list = new List<PairLeaf>();
        bool Add(FieldAnalysisContext field, TypeAnalysisContext declaredType, long offset, bool open, int depth)
        {
            var fieldType = declaredType.IsEnumType ? declaredType.EnumUnderlyingType! : declaredType;
            if (fieldType.IsValueType && !TypeSizes.IsScalarValueType(fieldType))
            {
                if (depth > 4 || fieldType is GenericInstanceTypeAnalysisContext || fieldType.HasAnyGenericParameters() || Arm64HfaLayout.Fields(fieldType) != null) return false;
                foreach (var inner in fieldType.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0).OrderBy(f => f.Offset))
                    if (!Add(inner, inner.FieldType, offset + inner.Offset, open && Open(inner), depth + 1)) return false;
                return true;
            }
            var size = !fieldType.IsValueType ? 8 : (int)TypeSizes.UnboxedSize(fieldType, 8);
            if (size is not (1 or 2 or 4 or 8) || fieldType.FullName == "System.Double" || offset / 8 != (offset + size - 1) / 8 || offset + size > 16) return false;
            list.Add(new PairLeaf(field, offset, size, fieldType, open));
            return true;
        }
        if (!type.IsValueType || type.IsEnumType || Arm64HfaLayout.Fields(type) != null) return null;
        if (type is GenericInstanceTypeAnalysisContext)
        {
            if (ClosedGenericValueLayout.Fields(type, 8) is not { } fields) return null;
            foreach (var field in fields)
                if (!Add(field.Field, field.Field.FieldType, field.Offset, Open(field.Field), 1)) return null;
        }
        else
        {
            if (type.HasAnyGenericParameters()) return null;
            foreach (var field in type.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0).OrderBy(f => f.Offset))
                if (!Add(field, field.FieldType, field.Offset, Open(field), 1)) return null;
        }
        return list.Count > 0 ? list.OrderBy(l => l.Offset).ToList() : null;
    }

    // (gap-calls r15) the entry value of `register` read by something other than a call (a pair handed on whole to a call is
    // WholePair's) or a plain register copy
    private static bool EntryHalfRead(ISILControlFlowGraph graph, string register)
    {
        foreach (var block in graph.Blocks)
            for (var k = 0; k < block.Instructions.Count; k++)
            {
                var instruction = block.Instructions[k];
                if (instruction.IsCall || instruction.OpCode is OpCode.IndirectJump) continue;
                if (instruction is { OpCode: OpCode.Move, Operands: [Register, Register], NativeWriteSize: 0 }) continue;
                foreach (var operand in instruction.Operands.Skip(instruction.Destination is Register ? 1 : 0))
                {
                    var name = operand switch { Register r => r.Name, MemoryOperand { Base: Register b } => b.Name, _ => null };
                    if (name != null && name.StartsWith('X') && EntryCopyOf(block, k, name, []) == register) return true;
                }
            }
        return false;
    }

    // (gap-calls r15) for PairParameterStoreRecovery: the entry register a register holds at (block, index), null when not one
    internal static string? EntryCopyOfAt(Block block, int index, string name) => EntryCopyOf(block, index, name, []) is { Length: > 0 } entry ? entry : null;

    // the entry register whose value `name` holds at (block, index), following register-to-register moves back through every
    // predecessor; "" for a path that only loops back; null when any path writes it otherwise, or a call clobbers it (X0-X18)
    private static string? EntryCopyOf(Block block, int index, string name, HashSet<(Block, string)> visiting)
    {
        for (var k = index - 1; k >= 0; k--)
        {
            var i = block.Instructions[k];
            if (i.IsCall && CallerSaved(name)) return null;
            if (i.Destination is Register { Name: var written } && written == name)
            {
                if (EntryHalves.TryGetValue(i, out var projected) && projected == name) return name;
                if (i is not { OpCode: OpCode.Move, Operands: [_, Register { Name: var source }] } || !source.StartsWith('X')) return null;
                name = source;
            }
            else if (i.IsCall && i.Destination is Register { Name: var d } && d == name) return null;
        }
        if (block.Predecessors.Count == 0) return name;
        if (!visiting.Add((block, name))) return "";
        string? found = "";
        foreach (var predecessor in block.Predecessors)
        {
            var r = EntryCopyOf(predecessor, predecessor.Instructions.Count, name, visiting);
            if (r == null) return null;
            if (r == "") continue;
            if (found != "" && found != r) return null;
            found = r;
        }
        return found;
    }

    // (gap-classmeta r8) a pair read at offset 0 of base register B, where B was last set in this block (before `from`) by
    // `Add B, R, #off` with off > 0 - B an interior pointer into R's object (a pre-indexed store `str x0, [x20, #0x30]!` after
    // `mov x20, x19`): the same bytes as [R + off], provided R holds the same value from there to `until` (not written; a
    // caller-saved R not across a call). A writeback Add (R = B) follows B's previous definition `Move B, R'` in the block.
    // [R + off] resolves as R's field of the struct's type (a whole typed read); [B] at offset 0 of a ref stays untyped.
    private static MemoryOperand? RebaseInterior(Block block, int from, int until, MemoryOperand source)
    {
        if (source is not { Base: Register { Name: var name }, Index: null } || source.Addend != 0) return null;
        // this block up to `until`, preceded by its chain of single predecessors (calls end blocks here)
        var sequence = block.Instructions.Take(System.Math.Min(until, block.Instructions.Count)).ToList();
        var fromAt = System.Math.Min(from, sequence.Count);
        var current = block;
        for (var hop = 0; hop < 8 && current.Predecessors is [var only] && !ReferenceEquals(only, block); hop++)
        {
            sequence.InsertRange(0, only.Instructions);
            fromAt += only.Instructions.Count;
            current = only;
        }
        bool Stable(string register, int start)
        {
            for (var k = start + 1; k < sequence.Count; k++)
            {
                var i = sequence[k];
                if (i.Destination is Register { Name: var w } && w == register) return false;
                if (i.IsCall && CallerSaved(register)) return false;
            }
            return true;
        }
        for (var k = fromAt - 1; k >= 0; k--)
        {
            var i = sequence[k];
            if (i.Destination is not Register { Name: var written } || written != name) continue;
            if (i is not { OpCode: OpCode.Add, Operands: [_, Register { Name: var root }, Immediate { Value: var offset and > 0 and < 1 << 16 }] }) return null;
            var rootAt = k;
            if (root == name)
            {
                rootAt = -1;
                for (var j = k - 1; j >= 0; j--)
                    if (sequence[j].Destination is Register { Name: var w } && w == name)
                    {
                        if (sequence[j] is not { OpCode: OpCode.Move, Operands: [_, Register { Name: var copied }] } || !copied.StartsWith('X')) return null;
                        root = copied; rootAt = j;
                        break;
                    }
                if (rootAt < 0) return null;
            }
            if (root is "X31" or "SP" or "X29" || root == name || !Stable(root, rootAt)) return null;
            return new MemoryOperand(new Register(null, root), addend: offset);
        }
        return null;
    }

    private static bool CallerSaved(string name) => name.Length > 1 && name[0] == 'X' && int.TryParse(name.Substring(1), out var n) && n <= 18;

    // X[first] and X[first+1] last written, in this block before the call, by 8-byte loads [B + off] and [B + off + 8] of one
    // base register B (not SP/FP), with no call and no write of B between those loads and the call: [B + off]
    // (gap-memory r10) X<first> = [sp+O] and X<first+1> = [sp+O+8] (8-byte loads in the call's block, nothing between them and the
    // call writing those 16 bytes) of a stack struct whose address a call took and that the method itself only zeroes: the slot
    private static Register? AdjacentStackPairLoad(MethodAnalysisContext method, Graphs.ISILControlFlowGraph graph, Block block, int callIndex, int first)
    {
        string low = "X" + first, high = "X" + (first + 1);
        int? lowSlot = null, highSlot = null; var earliest = callIndex;
        var copied = 0;
        for (var k = callIndex - 1; k >= 0 && (lowSlot == null || highSlot == null); k--)
        {
            var i = block.Instructions[k];
            if (i.IsCall) return null;
            if (i.Destination is not Register { Name: var written }) continue;
            if (written != low && written != high) continue;
            if (written == low && lowSlot != null || written == high && highSlot != null) continue;
            // (gap-memory r19) a half moved in from another general register loaded from the slot earlier in the block (`ldp x21, x20,
            // [sp]; mov x0, x21; ...; mov x1, x20`): follow that register (once per half)
            if (copied < 2 && i is { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, Register { Name: var via }] } && via.Length is 2 or 3 && via[0] == 'X'
                && int.TryParse(via.AsSpan(1), out var viaNumber) && viaNumber <= 28 && via != low && via != high)
            {
                if (written == low) low = via; else high = via;
                copied++;
                continue;
            }
            // (gap-memory r19) the half inside an address-taken slot may be lifted as memory through the slot (`[stack_-50+8]`:
            // AnimationLayer.OnUpdate's GetTime(playable) after GetAnimationClip(&playable)): its frame offset is slot + addend
            int o;
            if (i is { OpCode: OpCode.Move, NativeReadSize: 8, Operands: [_, Register slot] } && SlotOffset(slot.Name, out var direct)) o = direct;
            else if (i is { OpCode: OpCode.Move, NativeReadSize: 8, Operands: [_, MemoryOperand { Base: Register memorySlot, Index: null } through] }
                && SlotOffset(memorySlot.Name, out var throughBase)) o = throughBase + (int)through.Addend;
            else return null;
            if (written == low) lowSlot = o; else highSlot = o;
            earliest = k;
        }
        if (lowSlot is not { } lo || highSlot != lo + 8) return null;
        for (var k = earliest; k < callIndex; k++)
            if (block.Instructions[k].Destination is Register { Name: var w } && SlotOffset(w, out var wo) && wo >= lo - 8 && wo < lo + 16
                || block.Instructions[k].Destination is MemoryOperand { Base: Register { Name: var mw } } wm && SlotOffset(mw, out var mwo)
                    && mwo + wm.Addend >= lo - 8 && mwo + wm.Addend < lo + 16) return null;
        return WholeStackPairSlot(method, graph, lo);
    }

    // the 16-byte stack struct at frame offset lo whose address a call took and that the method itself only zeroes or fills with a
    // pair call result: the slot (its whole value is what a call wrote, the zeroing or that result)
    private static Register? WholeStackPairSlot(MethodAnalysisContext method, Graphs.ISILControlFlowGraph graph, int lo)
    {
        var slotName = lo < 0 ? "stack_-" + (-lo).ToString("X") : "stack_" + lo.ToString("X");
        var addressed = false;
        foreach (var i in graph.Instructions)
        {
            if (i.Operands.Any(o => o is AddressOf { Target: Register { Name: var n } } && n == slotName)) addressed = true;
            if (i.Destination is Register { Name: var d } && SlotOffset(d, out var od)
                && od < lo + 16 && od + (i.NativeWriteSize > 0 ? i.NativeWriteSize : 16) > lo
                && !(i is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 } or DefaultStructValue] } && od >= lo)
                && !(od == lo && PairResultStore(method, graph, i, "X0") || od == lo + 8 && PairResultStore(method, graph, i, "X1"))) return null;
        }
        return addressed ? new Register(null, slotName) : null;
    }

    // (gap-memory r19) the halves loaded from such a stack struct by one ldp in an earlier block and carried to the call in other
    // registers across calls (AnimationLayer.OnUpdate: `ldp x21, x20, [sp]; GetTime(..); get_length(); mov x0, x21; mov x1, x20;
    // SetTime(playable, ..)`): the whole slot read right after the later load (SavedPairLoad's shape, frame memory)
    private static (Block Block, int At, Register Slot)? SavedStackPairLoad(MethodAnalysisContext method, Graphs.ISILControlFlowGraph graph, Block block, int callIndex, int first)
    {
        Instruction? lowLoad = null, highLoad = null;
        if (LoadOrigin(block, callIndex, "X" + first, [], ref lowLoad) != true || LoadOrigin(block, callIndex, "X" + (first + 1), [], ref highLoad) != true) return null;
        static int? Offset(Instruction? i)
        {
            if (i is { OpCode: OpCode.Move, NativeReadSize: 8, Operands: [_, Register { Name: var s }] } && SlotOffset(s, out var o)) return o;
            if (i is { OpCode: OpCode.Move, NativeReadSize: 8, Operands: [_, MemoryOperand { Base: Register { Name: var b }, Index: null } m] } && SlotOffset(b, out var ob))
                return ob + (int)m.Addend;
            return null;
        }
        if (Offset(lowLoad) is not { } lo || Offset(highLoad) != lo + 8) return null;
        var home = LoadHomes.TryGetValue(lowLoad!, out var h) ? h : null;
        if (home == null || !LoadHomes.TryGetValue(highLoad!, out var highHome) || !ReferenceEquals(home, highHome)) return null;
        int a = home.Instructions.IndexOf(lowLoad!), b = home.Instructions.IndexOf(highLoad!);
        for (var k = System.Math.Min(a, b) + 1; k < System.Math.Max(a, b); k++)
        {
            var i = home.Instructions[k];
            if (i.IsCall || i.NativeWriteSize > 0 || i.Destination is MemoryOperand || i.Destination is Register { Name: var w } && SlotOffset(w, out _)) return null;
        }
        return WholeStackPairSlot(method, graph, lo) is { } slot ? (home, System.Math.Max(a, b) + 1, slot) : null;
    }

    // (gap-memory r19) `stack_S = X0` / `stack_S+8 = X1` (8 bytes each) of a struct call result still in X0:X1: the call earlier in
    // the store's block returns a 9..16-byte struct in two registers, with no other call and no write of the register between
    // (AnimationLayer.OnUpdate: playable = (AnimationClipPlayable)GetInput(..) stored by `stp x0, x1, [sp]`, then passed by value
    // after GetAnimationClip(&playable)) - the slot then holds that whole value, as the zeroing does
    private static bool PairResultStore(MethodAnalysisContext method, Graphs.ISILControlFlowGraph graph, Instruction store, string half)
    {
        if (store is not { OpCode: OpCode.Move, NativeWriteSize: 8, Operands: [_, Register { Name: var from }] } || from != half) return false;
        var home = graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(store));
        if (home == null) return false;
        // a call ends its block: the scan goes on into a single predecessor (past a pair result's X1 projection block)
        var seen = new HashSet<Block>();
        for (var k = home.Instructions.IndexOf(store) - 1; ; k--)
        {
            if (k < 0)
            {
                if (!seen.Add(home) || home.Predecessors.Count != 1) return false;
                home = home.Predecessors[0];
                if (PairResultProjections.TryGetValue(home, out _))
                {
                    if (!seen.Add(home) || home.Predecessors.Count != 1) return false;
                    home = home.Predecessors[0];
                }
                k = home.Instructions.Count;
                continue;
            }
            var i = home.Instructions[k];
            if (i.IsCall)
            {
                var target = i.Operands.Count > 0 && i.Operands[0] is Immediate address
                    && method.AppContext.MethodsByAddress.TryGetValue(address.UnsignedValue, out var targets) && targets.Count >= 1
                    ? Cpp2IL.Core.InstructionSets.NewArmV8InstructionSet.RepresentativeCallee(targets) : i.Operands.Count > 0 ? i.Operands[0] as MethodAnalysisContext : null;
                return i.OpCode == OpCode.Call && target != null && (Arm64CallingConventionResolver.PairSize(target.ReturnType) > 0
                    || Arm64CallingConventionResolver.PairSize(target.ReturnType, true) > 0);
            }
            if (i.Destination is Register { Name: var w } && (w == "X0" || w == "X1")) return false;
        }
    }

    private static bool SlotOffset(string name, out int offset)
    {
        offset = 0;
        if (!name.StartsWith("stack_", System.StringComparison.Ordinal)) return false;
        var text = name.Substring(6); var negative = text.StartsWith("-", System.StringComparison.Ordinal);
        if (negative) text = text.Substring(1);
        if (!int.TryParse(text, System.Globalization.NumberStyles.AllowHexSpecifier, System.Globalization.CultureInfo.InvariantCulture, out var value)) return false;
        offset = negative ? -value : value; return true;
    }

    // (gap-memory r19) a 16-byte whole copy `stack_S = [B + off]` (HeapFieldStackCopy) of exactly the memory the pair halves were
    // loaded from, in the call's block after both loads, with no write to memory or of B from the first load to the copy and no
    // write of a frame slot inside S..S+16 from the copy to the call (the halves and the slot hold the same bytes): the frame slot S
    private static Register? FrameCopyOfPair(Block block, int callIndex, int first, MemoryOperand source)
    {
        string low = "X" + first, high = "X" + (first + 1), baseName = ((Register)source.Base!).Name;
        var firstLoad = -1;
        for (var k = callIndex - 1; k >= 0; k--)
        {
            var i = block.Instructions[k];
            if (i.IsCall) break;
            if (i is { OpCode: OpCode.Move, NativeReadSize: 8, Operands: [Register { Name: var to }, MemoryOperand { Base: Register { Name: var b }, Index: null } m] }
                && b == baseName && (to == low && m.Addend == source.Addend || to == high && m.Addend == source.Addend + 8)) firstLoad = k;
        }
        if (firstLoad < 0) return null;
        Register? slot = null; var copyAt = -1;
        for (var k = firstLoad + 1; k < callIndex && slot == null; k++)
        {
            var i = block.Instructions[k];
            if (i is { OpCode: OpCode.Move, NativeReadSize: 16, Operands: [Register { Name: var s } to, MemoryOperand { Base: Register { Name: var b }, Index: null } m] }
                && b == baseName && m.Addend == source.Addend && SlotOffset(s, out _)) { slot = to; copyAt = k; continue; }
            if (i.Destination is MemoryOperand || i.Destination is Register { Name: var w } && w == baseName) return null;
        }
        if (slot == null || !SlotOffset(slot.Value.Name, out var at)) return null;
        for (var k = copyAt + 1; k < callIndex; k++)
            if (block.Instructions[k].Destination is Register { Name: var w } && SlotOffset(w, out var wo) && wo > at - 16 && wo < at + 16) return null;
        return new Register(null, slot.Value.Name);
    }

    // (gap-boot r2) the last writes of X<first> and X<first+1> before the call, in its block with no call between, are both `= 0`
    private static bool ZeroPair(Block block, int callIndex, int first)
    {
        var pending = new HashSet<string> { "X" + first, "X" + (first + 1) };
        for (var k = callIndex - 1; k >= 0 && pending.Count > 0; k--)
        {
            var instruction = block.Instructions[k];
            if (instruction.IsCall) return false;
            if (instruction.Destination is Register { Name: var written } && pending.Contains(written))
            {
                if (instruction is not { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 }] }) return false;
                pending.Remove(written);
            }
        }
        return pending.Count == 0;
    }

    private static MemoryOperand? AdjacentPairLoad(Block block, int callIndex, int first) => AdjacentPairLoad(block, callIndex, first, out _);

    private static MemoryOperand? AdjacentPairLoad(Block block, int callIndex, int first, out int insertAt)
    {
        insertAt = -1;
        string low = "X" + first, high = "X" + (first + 1);
        MemoryOperand? lowLoad = null, highLoad = null; var lowAt = -1; var highAt = -1;
        for (var k = callIndex - 1; k >= 0 && (lowLoad == null || highLoad == null); k--)
        {
            var i = block.Instructions[k];
            if (i.IsCall) return null;
            if (i.Destination is not Register { Name: var written }) continue;
            if (written == low && lowLoad == null)
            {
                if (i is not { OpCode: OpCode.Move, NativeReadSize: 8, Operands: [_, MemoryOperand { Base: Register, Index: null, Scale: 0 } m] }) return null;
                lowLoad = m; lowAt = k;
            }
            else if (written == high && highLoad == null)
            {
                if (i is not { OpCode: OpCode.Move, NativeReadSize: 8, Operands: [_, MemoryOperand { Base: Register, Index: null, Scale: 0 } m] }) return null;
                highLoad = m; highAt = k;
            }
        }
        if (lowLoad is not { } lo || highLoad is not { } hi || ((Register)lo.Base!).Name != ((Register)hi.Base!).Name
            || hi.Addend != lo.Addend + 8 || lo.Addend < 0) return null;
        var baseName = ((Register)lo.Base!).Name;
        if (baseName is "X31" or "SP" or "X29") return null;
        for (var k = System.Math.Min(lowAt, highAt) + 1; k < callIndex; k++)
            if (block.Instructions[k].Destination is Register { Name: var w } && w == baseName)
            {
                // (gap-classmeta) the base is rewritten after both halves were loaded (a tail call's epilogue restores x19:
                // `ldp x0, x1, [x19, #0x20]; ...; ldp x20, x19, [sp, #0x10]; b SetSpeed<Playable>`): the argument is read where
                // the halves were, provided the base is not rewritten between the two loads
                if (k < System.Math.Max(lowAt, highAt)) return null;
                insertAt = System.Math.Max(lowAt, highAt) + 1;
                return new MemoryOperand(lo.Base, addend: lo.Addend);
            }
        return new MemoryOperand(lo.Base, addend: lo.Addend);
    }

    private static IEnumerable<Pair> Pairs(MethodAnalysisContext method, IOperand[] operands, bool generic = false)
    {
        var integer = method.IsStatic ? 0 : 1;
        for (var p = 0; p < method.Parameters.Count && integer < 8; p++)
        {
            var type = method.Parameters[p].ParameterType;
            var ordinal = p + (method.IsStatic ? 0 : 1);
            if (Arm64CallingConventionResolver.PairSize(type, generic) > 0)
            {
                if (operands.Length > ordinal && operands[ordinal] is Register { Name: var name } storage && name.StartsWith("pair_arg_")
                    && PairFields(type) is { } fields)
                    yield return new Pair(storage, type, integer, fields);
                if (operands.Length > ordinal && operands[ordinal] is Register) integer += 2; else integer = 8;
            }
            // (gap-verify r4) a closed generic pair passed as its first register still occupies two (see the resolver)
            else if (Arm64CallingConventionResolver.GenericCallSitePair(type)) integer += 2;
            else if (Arm64HfaLayout.Fields(type) == null && !BaseCallingConventionResolver.IsFloatingPoint(type)) integer++;
        }
    }

    // the direct scalar fields of a 9..16-byte struct (argument pairs: a nested struct is left to UnlanedPairs' whole-struct loads)
    private static (FieldAnalysisContext, long, int, TypeAnalysisContext)[]? PairFields(TypeAnalysisContext type)
    {
        // (gap-e2e) a closed generic pair argument: laid out per instantiation
        // (gap-verify r4) a half that is one whole 8-byte struct field too (an own Nullable<Vector2> parameter: X[n] = value, X[n+1] =
        // hasValue - WindowUIContents.SetupLayout tests `w2 & 0xff`)
        if (type is GenericInstanceTypeAnalysisContext) return GenericReturnPairFields(type, structHalves: true);
        // (gap-classmeta r5) a float field travels as its bits in the integer half (UnionSaveData {bool, int, float} passed to
        // set_unionSaveData in X0:X1: the caller's `and x1, x1, #0xffffffff` keeps penartyTime's bits) - packed with
        // SingleToInt32Bits, unpacked with Int32BitsToSingle
        var list = new List<(FieldAnalysisContext, long, int, TypeAnalysisContext)>();
        return Leaves(type, 0, list, 0, false, allowFloat: true) && list.Count > 0 ? list.ToArray() : null;
    }

    // (BDSP fork) a returned pair: nested structs flattened at their summed offsets, so X1 after the call is the result's upper
    // half (Playable holds a PlayableHandle {IntPtr, UInt32}: X1 stayed the stale pre-call value - AnimationPlayer
    // .get_currentPlayable cast the mixer instead of GetInput's result, 2026-12-01)
    // (gap-calls r12) a closed generic struct returned in X0:X1: 9..16 bytes, not an HFA, every field a scalar or a reference
    // within one 8-byte half (laid out per instantiation); null otherwise
    internal static (FieldAnalysisContext, long, int, TypeAnalysisContext)[]? GenericReturnPairFields(TypeAnalysisContext type, bool structHalves = false)
    {
        if (type is not GenericInstanceTypeAnalysisContext || !type.IsValueType || type.IsEnumType || Arm64HfaLayout.Fields(type) != null
            || ClosedGenericValueLayout.TryGet(type, 8) is not { Size: >= 9 and <= 16 } || ClosedGenericValueLayout.Fields(type, 8) is not { } fields) return null;
        var list = new List<(FieldAnalysisContext, long, int, TypeAnalysisContext)>();
        foreach (var field in fields)
        {
            var fieldType = field.Field.FieldType.IsEnumType ? field.Field.FieldType.EnumUnderlyingType! : field.Field.FieldType;
            int size;
            if (!fieldType.IsValueType) size = 8;
            else if (fieldType.FullName is "System.Boolean" or "System.Byte" or "System.SByte") size = 1;
            else if (fieldType.FullName is "System.Char" or "System.Int16" or "System.UInt16") size = 2;
            else if (fieldType.FullName is "System.Int32" or "System.UInt32" or "System.Single") size = 4;
            else if (fieldType.FullName is "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr") size = 8;
            // (gap-verify r4) a struct field that fills a whole 8-byte half (ValueTuple<MessageTextParseDataModel, MsgShowParam>
            // .Item2, {int, bool}): that half is the field itself (`bl Dequeue; str x1, [x20, #0xb8]` = `_showParam = item.Item2`).
            // Only for the X1 projection after a call (structHalves); PairBitsRecovery's X0 reads keep the scalar-only layouts
            // (Nullable<Vector2>, value first in this corlib, would otherwise read X0 as .value)
            else if (structHalves && field.Size == 8 && field.Offset % 8 == 0 && TypeSizes.UnboxedSize(fieldType, 8) == 8) size = 8;
            else return null;
            if (size != field.Size || field.Offset / 8 != (field.Offset + size - 1) / 8 || field.Offset + size > 16) return null;
            list.Add((field.Field, field.Offset, size, fieldType));
        }
        return list.Count > 0 ? list.ToArray() : null;
    }

    private static (FieldAnalysisContext, long, int, TypeAnalysisContext)[]? ReturnPairFields(TypeAnalysisContext type)
    {
        var list = new List<(FieldAnalysisContext, long, int, TypeAnalysisContext)>();
        return Leaves(type, 0, list, 0, true, allowFloat: true) && list.Count > 0 ? list.ToArray() : null;
    }

    private static bool Leaves(TypeAnalysisContext type, long baseOffset, List<(FieldAnalysisContext, long, int, TypeAnalysisContext)> list, int depth, bool nested, bool allowFloat = false)
    {
        if (depth > 4) return false;
        foreach (var field in type.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0).OrderBy(f => f.Offset))
        {
            var fieldType = field.FieldType.IsEnumType ? field.FieldType.EnumUnderlyingType! : field.FieldType;
            var offset = baseOffset + field.Offset;
            int size;
            if (!fieldType.IsValueType) size = 8;
            else if (fieldType.FullName is "System.Boolean" or "System.Byte" or "System.SByte") size = 1;
            else if (fieldType.FullName is "System.Char" or "System.Int16" or "System.UInt16") size = 2;
            else if (fieldType.FullName is "System.Int32" or "System.UInt32") size = 4;
            else if (fieldType.FullName is "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr") size = 8;
            // (gap-classmeta r4) a float inside a returned non-HFA pair (UnionSaveData {bool, int, float}: `fmov s8, w1` reads it
            // from X1): its bits, packed like an integer (SingleToInt32Bits)
            else if (allowFloat && fieldType.FullName == "System.Single") size = 4;
            else if (nested && !TypeSizes.IsScalarValueType(fieldType) && fieldType is not GenericInstanceTypeAnalysisContext
                     && !fieldType.HasAnyGenericParameters() && Arm64HfaLayout.Fields(fieldType) == null)
            {
                if (!Leaves(fieldType, offset, list, depth + 1, true, allowFloat)) return false;    // a nested struct: its own leaves
                continue;
            }
            else return false;
            if (offset / 8 != (offset + size - 1) / 8 || offset + size > 16) return false;
            list.Add((field, offset, size, fieldType));
        }
        return true;
    }

    private static TypeAnalysisContext Unsigned(MethodAnalysisContext method, int size)
    {
        var system = method.AppContext.SystemTypes;
        return size switch { 1 => system.SystemByteType, 2 => system.SystemUInt16Type, 4 => system.SystemUInt32Type, _ => system.SystemUInt64Type };
    }

    // entry: X[n+h] = OR of the zero-extended fields of half h, each shifted to its byte offset
    private static IEnumerable<Instruction> PackPair(MethodAnalysisContext method, Pair pair, ref int serial, int onlyHalf = -1)
    {
        var list = new List<Instruction>();
        var u64 = method.AppContext.SystemTypes.SystemUInt64Type;
        for (var half = 0; half < 2; half++)
        {
            if (onlyHalf >= 0 && half != onlyHalf) continue;
            var target = new Register(null, "X" + (pair.FirstRegister + half));
            var fields = pair.Fields.Where(f => f.Offset / 8 == half).ToArray();
            if (fields.Length == 0) { list.Add(new Instruction(serial++, OpCode.Move, target, new Immediate(0))); continue; }
            if (fields is [{ Size: 8 } whole])
            {
                list.Add(new Instruction(serial++, OpCode.Move, target, new MemoryOperand(pair.Storage, addend: whole.Offset)) { NativeReadSize = 8 });
                continue;
            }
            IOperand? accumulated = null;
            foreach (var (_, offset, size, storage) in fields)
            {
                var lane = new Register(null, "pair_lane_" + serial);
                list.Add(new Instruction(serial++, OpCode.Move, lane, new MemoryOperand(pair.Storage, addend: offset)) { NativeReadSize = size });
                var narrow = new Register(null, "pair_narrow_" + serial);
                if (storage.FullName == "System.Single")
                {
                    var toBits = BitCastValueRecovery.SingleBits(method.AppContext) ?? throw new System.InvalidOperationException("pair float field: BitConverter.SingleToInt32Bits missing");
                    var bits = new Register(null, "pair_fbits_" + serial);
                    list.Add(new Instruction(serial++, OpCode.Call, toBits, bits, lane));
                    list.Add(new Instruction(serial++, OpCode.NumericConvert, narrow, Unsigned(method, 4), method.AppContext.SystemTypes.SystemInt32Type, bits));
                }
                else
                list.Add(new Instruction(serial++, OpCode.NumericConvert, narrow, Unsigned(method, size), storage.FullName == "System.Boolean" ? Unsigned(method, 1) : storage, lane));
                var wide = new Register(null, "pair_wide_" + serial);
                list.Add(new Instruction(serial++, OpCode.NumericConvert, wide, u64, Unsigned(method, size), narrow));
                IOperand part = wide;
                if (offset % 8 != 0)
                {
                    var shifted = new Register(null, "pair_shift_" + serial);
                    list.Add(new Instruction(serial++, OpCode.ShiftLeft, shifted, wide, new Immediate(offset % 8 * 8)));
                    part = shifted;
                }
                if (accumulated == null) { accumulated = part; continue; }
                var combined = new Register(null, "pair_or_" + serial);
                list.Add(new Instruction(serial++, OpCode.Or, combined, accumulated, part));
                accumulated = combined;
            }
            list.Add(new Instruction(serial++, OpCode.Move, target, accumulated!));
        }
        return list;
    }

    // call: field = (field type)(X[n+h] >> 8*(offset % 8)), narrowed through the unsigned type of its size
    private static IEnumerable<Instruction> UnpackPair(MethodAnalysisContext method, Pair pair, ref int serial)
    {
        var list = new List<Instruction>();
        var u64 = method.AppContext.SystemTypes.SystemUInt64Type;
        foreach (var (_, offset, size, storage) in pair.Fields)
        {
            var source = new Register(null, "X" + (pair.FirstRegister + offset / 8));
            if (size == 8)
            {
                list.Add(new Instruction(serial++, OpCode.Move, new MemoryOperand(pair.Storage, addend: offset), source) { NativeWriteSize = 8 });
                continue;
            }
            var bits = new Register(null, "pair_bits_" + serial);
            list.Add(new Instruction(serial++, OpCode.NumericConvert, bits, u64, u64, source));
            IOperand shifted = bits;
            if (offset % 8 != 0)
            {
                var moved = new Register(null, "pair_shr_" + serial);
                list.Add(new Instruction(serial++, OpCode.ShiftRightUnsigned, moved, bits, new Immediate(offset % 8 * 8)));
                shifted = moved;
            }
            var narrow = new Register(null, "pair_part_" + serial);
            list.Add(new Instruction(serial++, OpCode.NumericConvert, narrow, Unsigned(method, size), u64, shifted));
            IOperand value = narrow;
            if (storage.FullName == "System.Single")
            {
                var toSingle = BitCastValueRecovery.Int32BitsSingle(method.AppContext) ?? throw new System.InvalidOperationException("pair float field: BitConverter.Int32BitsToSingle missing");
                var asInt = new Register(null, "pair_ibits_" + serial);
                list.Add(new Instruction(serial++, OpCode.NumericConvert, asInt, method.AppContext.SystemTypes.SystemInt32Type, Unsigned(method, 4), narrow));
                var single = new Register(null, "pair_float_" + serial);
                list.Add(new Instruction(serial++, OpCode.Call, toSingle, single, asInt));
                value = single;
            }
            else if (storage.FullName is not ("System.Boolean" or "System.Char") && storage.FullName != Unsigned(method, size).FullName)
            {
                var typed = new Register(null, "pair_value_" + serial);
                list.Add(new Instruction(serial++, OpCode.NumericConvert, typed, storage, Unsigned(method, size), narrow));
                value = typed;
            }
            list.Add(new Instruction(serial++, OpCode.Move, new MemoryOperand(pair.Storage, addend: offset), value) { NativeWriteSize = size });
        }
        return list;
    }
}
