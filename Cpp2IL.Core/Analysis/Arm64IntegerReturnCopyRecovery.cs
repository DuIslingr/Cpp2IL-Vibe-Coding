using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// Before SSA: an ordinary <=16-byte aggregate can return in X0/X1. A full
// adjacent copy must not interpret X1 as the caller's stale pre-call argument.
// Only complete copies with no other live low/high-register consumers qualify.
public static class Arm64IntegerReturnCopyRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if(method.AppContext.InstructionSet is not NewArmV8InstructionSet
            || method.AppContext.Binary.PointerSizeBytes!=8 || method.ControlFlowGraph is not {} cfg)return 0;
        var changed=0;
        foreach(var block in cfg.Blocks.ToArray())
        foreach(var call in block.Instructions.ToArray())
        {
            if(EligibleReturn(method,call) is not {} type)continue;
            var size=TypeSizes.UnboxedSize(type,8);
            var at=block.Instructions.IndexOf(call)+1;var consumer=block;
            if(at==block.Instructions.Count)
            {
                if(block.Successors.Count!=1 || block.Successors[0].Predecessors.Count!=1)continue;
                consumer=block.Successors[0];at=0;
                // (gap-verify) Arm64HfaRecovery's projection block after the call (X1 = the returned struct's upper 8 bytes,
                // packed from X0's fields): X1 at the copy is then exactly the high half of the same return
                if(IsPairProjection(consumer))
                {
                    if(consumer.Successors.Count!=1 || consumer.Successors[0].Predecessors.Count!=1)continue;
                    consumer=consumer.Successors[0];
                }
            }
            if(TryWiden(method,cfg,consumer,at,size,type))changed++;
        }
        // (gap-verify) the copy at a join: `p = cond ? (AnimationClipPlayable)mixer.GetInput(i) : default; p.GetAnimationClip()` -
        // every arm reaching the stp either comes from such a call (through its projection block and plain jumps) or sets
        // X0 = X1 = 0 (the default struct); X0:X1 at the join are then the whole struct on every path
        foreach(var join in cfg.Blocks.ToArray())
        {
            if(join.Predecessors.Count<2 || join.Instructions.Count<2)continue;
            TypeAnalysisContext? type=null;var calls=0;var ok=true;
            foreach(var predecessor in join.Predecessors)
            {
                var arm=predecessor;var next=join;
                while(ok)
                {
                    if(arm.Successors.Count!=1 || arm.Successors[0]!=next){ok=false;break;}
                    if(arm.Instructions.All(i=>i.OpCode is OpCode.Nop or OpCode.Jump) && arm.Predecessors.Count==1){next=arm;arm=arm.Predecessors[0];continue;}
                    break;
                }
                if(!ok)break;
                if(IsPairProjection(arm))
                {
                    if(arm.Predecessors is not [var callBlock] || callBlock.Successors.Count!=1 || callBlock.Instructions.Count==0
                        || EligibleReturn(method,callBlock.Instructions[^1]) is not {} armType
                        || type!=null && !TrivialConstructorRecovery.SameType(type,armType)){ok=false;break;}
                    type=armType;calls++;
                }
                else if(!ZeroPair(arm)){ok=false;break;}
            }
            if(!ok || calls==0 || type==null)continue;
            if(TryWiden(method,cfg,join,0,TypeSizes.UnboxedSize(type,8),type))changed++;
        }
        changed+=SavedPairStores(method,cfg);
        return changed;
    }

    // (gap-memory r20) the returned halves saved in callee-saved registers right after the call (`bl GetSaveTime; mov x21, x0;
    // ...; mov x20, x1`) and stored adjacently much later, after other calls (PlayerWork.DataSave: `systemData.SaveTime =
    // saveTime` as `add x9, x0, #0x3ac; str x21, [x9]; str w20, [x0, #0x3b4]`): when the copies are the only writes of their
    // registers on every path from them to the stores, and the copy block dominates the stores, the low store is the whole
    // struct (widened, its base folded to the high store's when it is that base plus a constant) and the high store goes
    private static int SavedPairStores(MethodAnalysisContext method,ISILControlFlowGraph cfg)
    {
        var changed=0;DominatorInfo? dominance=null;
        foreach(var block in cfg.Blocks.ToArray())
        for(var c=0;c<block.Instructions.Count;c++)
        {
            var call=block.Instructions[c];
            if(EligibleReturn(method,call) is not {} type)continue;
            var size=TypeSizes.UnboxedSize(type,8);var highWidth=size-8;
            // the copies: in the call's block after it, or in its only successor when the call ends the block
            var copyBlock=block;var at=c+1;
            if(at==block.Instructions.Count)
            {
                if(block.Successors.Count!=1 || block.Successors[0].Predecessors.Count!=1)continue;
                copyBlock=block.Successors[0];at=0;
            }
            string? lowSave=null,highSave=null;Instruction? lowCopy=null,highCopy=null;bool x0Live=true,x1Live=true;
            for(var i=at;i<copyBlock.Instructions.Count && i<at+8 && (x0Live || x1Live);i++)
            {
                var instruction=copyBlock.Instructions[i];
                if(instruction.IsCall || instruction.OpCode is OpCode.IndirectCall || instruction.ImplicitDefinition!=null)break;
                if(instruction is {OpCode:OpCode.Move,Operands:[Register {Name:var to},Register {Name:var from}]} && to is not ("X0" or "X1")
                   && to.StartsWith("X",System.StringComparison.Ordinal))
                {
                    if(from=="X0" && x0Live && lowSave==null){lowSave=to;lowCopy=instruction;continue;}
                    if(from=="X1" && x1Live && highSave==null){highSave=to;highCopy=instruction;continue;}
                }
                if(instruction.Destination is Register {Name:var written})
                {
                    if(written=="X0")x0Live=false;
                    if(written=="X1")x1Live=false;
                    if(written==lowSave || written==highSave){lowSave=highSave=null;break;}
                }
            }
            if(lowSave==null || highSave==null || lowSave==highSave)continue;
            var copiesAt=Math.Max(copyBlock.Instructions.IndexOf(lowCopy!),copyBlock.Instructions.IndexOf(highCopy!));
            // the adjacent store pair of the two saved registers
            foreach(var storeBlock in cfg.Blocks)
            for(var k=0;k+1<storeBlock.Instructions.Count;k++)
            {
                var low=storeBlock.Instructions[k];
                if(low is not {OpCode:OpCode.Move,NativeWriteSize:8,Operands:[MemoryOperand {Base:Register lowBase,Index:null,Scale:0} lowMemory,Register {Name:var lowValue}]}
                   || lowValue!=lowSave || low.ImplicitDefinition!=null)continue;
                Instruction? high=null;var highAt=-1;
                for(var h=k+1;h<storeBlock.Instructions.Count && h<=k+4;h++)
                {
                    var candidate=storeBlock.Instructions[h];
                    if(candidate is {OpCode:OpCode.Move,Operands:[MemoryOperand,Register {Name:var hv}]} && hv==highSave){high=candidate;highAt=h;break;}
                    if(candidate.IsCall || candidate.ImplicitDefinition!=null || candidate.Destination is not Register {Name:var w}
                       || w==lowSave || w==highSave || w==lowBase.Name || candidate.Operands.Skip(1).Any(o=>o is MemoryOperand))break;
                }
                if(high is not {NativeWriteSize:var hw,Operands:[MemoryOperand {Base:Register highBase,Index:null,Scale:0} highMemory,_]} || hw!=highWidth
                   || high.ImplicitDefinition!=null)continue;
                // the low address: the high store's base + a constant, directly or through `Add base', base, imm` earlier in this block
                long lowAddend;
                if(lowBase.Name==highBase.Name)lowAddend=lowMemory.Addend;
                else
                {
                    var add=-1;
                    for(var a=k-1;a>=0;a--)
                        if(storeBlock.Instructions[a].Destination is Register {Name:var dn} && (dn==lowBase.Name || dn==highBase.Name)){add=a;break;}
                    if(add<0 || storeBlock.Instructions[add] is not {OpCode:OpCode.Add,Operands:[Register {Name:var sum},Register {Name:var from},Immediate {Value:var offset}]}
                       || sum!=lowBase.Name || from!=highBase.Name)continue;
                    var redefined=false;
                    for(var a=add+1;a<highAt;a++)
                        if(storeBlock.Instructions[a].Destination is Register {Name:var dn} && dn==highBase.Name || storeBlock.Instructions[a].IsCall)redefined=true;
                    if(redefined)continue;
                    lowAddend=offset+lowMemory.Addend;
                }
                if(highMemory.Addend!=lowAddend+8)continue;
                // the copies dominate the stores and nothing else writes the saved registers between
                dominance??=new DominatorInfo(cfg);
                if(ReferenceEquals(storeBlock,copyBlock) ? k<copiesAt : !dominance.Dominates(copyBlock,storeBlock))continue;
                if(WrittenBetween(cfg,copyBlock,copiesAt,storeBlock,highAt,[lowSave,highSave]))continue;
                if(lowBase.Name!=highBase.Name)low.SetOperand(0,new MemoryOperand(highBase,null,lowAddend,0));
                low.NativeWriteSize=checked((int)size);
                high.OpCode=OpCode.Nop;high.SetOperands();high.NativeWriteSize=0;high.NativeZeroSize=0;
                changed++;
            }
        }
        return changed;
    }

    // a write of one of the registers on some path from (from, after index fromAt) to (to, before index toAt)
    private static bool WrittenBetween(ISILControlFlowGraph cfg,Block from,int fromAt,Block to,int toAt,string[] registers)
    {
        bool Writes(Instruction i)=>i.Destination is Register {Name:var n} && registers.Contains(n) || i.ImplicitDefinition is {Name:var m} && registers.Contains(m);
        if(ReferenceEquals(from,to) && fromAt<toAt)
        {
            for(var i=fromAt+1;i<toAt;i++)if(Writes(to.Instructions[i]))return true;
            // the store block may also be re-entered around a loop: checked below only when it can reach itself
        }
        // blocks that can reach `to` (backwards)
        var reachesTo=new HashSet<Block>();var back=new Stack<Block>();back.Push(to);
        while(back.TryPop(out var b)){foreach(var p in b.Predecessors)if(reachesTo.Add(p))back.Push(p);}
        if(ReferenceEquals(from,to) && fromAt<toAt && !reachesTo.Contains(to))return false;
        for(var i=fromAt+1;i<from.Instructions.Count;i++)if(Writes(from.Instructions[i]))return true;
        var seen=new HashSet<Block>();var work=new Stack<Block>(from.Successors);
        while(work.TryPop(out var b))
        {
            if(!seen.Add(b))continue;
            if(ReferenceEquals(b,to))
            {
                for(var i=0;i<toAt;i++)if(Writes(b.Instructions[i]))return true;
                if(!reachesTo.Contains(b))continue;
                if(b.Instructions.Any(Writes))return true;   // around a loop back to the stores
            }
            else if(!reachesTo.Contains(b))continue;
            else if(b.Instructions.Any(Writes))return true;
            foreach(var n in b.Successors)work.Push(n);
        }
        return false;
    }


    private static bool TryWiden(MethodAnalysisContext method,ISILControlFlowGraph cfg,Block consumer,int at,long size,TypeAnalysisContext type)
    {
        var highWidth=size-8;
        // (gap-memory r20) the next call's argument setup may be scheduled between the returning call and the copy (`bl
        // op_Explicit; ldr x2, [x25]; stp x0, x1, [sp]` - AnimationLayer.Play: IsValid's MethodInfo loaded first): register-only
        // writes of other registers, loads included, no call; they cannot touch X0/X1 or the frame the copy writes
        for(var skipped=0;skipped<4 && at<consumer.Instructions.Count;skipped++)
        {
            var before=consumer.Instructions[at];
            if(before is {OpCode:OpCode.Move} && before.Operands.Count==2 && before.Operands[1] is Register {Name:"X0"})break;
            if(before.IsCall || before.ImplicitDefinition!=null || before.OpCode is not (OpCode.Move or OpCode.NumericConvert or OpCode.Nop)
                || before.OpCode!=OpCode.Nop && (before.Destination is not Register {Name:var preWritten} || preWritten is "X0" or "X1"
                    || preWritten.StartsWith("stack",System.StringComparison.Ordinal)))return false;
            at++;
        }
        if(at+1>=consumer.Instructions.Count)return false;
        var low=consumer.Instructions[at];
        // (gap-verify F11) the high half's store may come a few register-only instructions after the low half's (`str x0, [sp];
        // mov w0, wzr; mov x2, xzr; str w1, [sp, #8]` - SystemTimeWork.GetDailyEventLastTime's 12-byte GMTIME, then `ldur x1,
        // [sp, #4]` = .timestmp): nothing between may call, touch memory or a frame slot, or read X0/X1 or write X1; an X0
        // written there is no longer the struct's low half after the copy
        var highAt=at+1;var liveAfter=3;
        for(;highAt<consumer.Instructions.Count && highAt<=at+4;highAt++)
        {
            var between=consumer.Instructions[highAt];
            if(between is {OpCode:OpCode.Move,Operands:[_,Register {Name:"X1"}]})break;
            if(between.IsCall || between.ImplicitDefinition!=null || between.OpCode is not (OpCode.Move or OpCode.NumericConvert)
                || between.Destination is not Register {Name:var written} || written=="X1" || written.StartsWith("stack",System.StringComparison.Ordinal)
                || between.Operands.Skip(1).Any(o=>o is MemoryOperand || Uses(o,"X0") || Uses(o,"X1")
                    || o is Register {Name:var name} && name.StartsWith("stack",System.StringComparison.Ordinal)))return false;
            if(written=="X0")liveAfter&=~1;
        }
        if(highAt>=consumer.Instructions.Count)return false;
        var high=consumer.Instructions[highAt];
        // the low half's destination: [base + off], or (gap-verify) a frame slot StackAnalyzer named stack_N (the struct's start)
        if(low is not {OpCode:OpCode.Move,NativeWriteSize:8,Operands:[var lowOperand,Register lowValue]})return false;
        Register basis;long lowAddend;
        if(lowOperand is MemoryOperand {Base:Register memoryBase,Index:null,Scale:0} destination){basis=memoryBase;lowAddend=destination.Addend;}
        else if(lowOperand is Register {Version:-1} lowSlot && SlotOffset(lowSlot.Name,out _)){basis=lowSlot;lowAddend=0;}
        else return false;
        if(lowValue.Name!="X0" || basis.Name is "X0" or "X1" || lowAddend>long.MaxValue-8
            || high is not {OpCode:OpCode.Move,Operands:[var upperOperand,Register highValue]}
            || highValue.Name!="X1" || high.NativeWriteSize!=highWidth
            || !HighHalf(basis,lowAddend,upperOperand,lowOperand is Register)
            || low.ImplicitDefinition!=null || high.ImplicitDefinition!=null
            || !UnobservedAfter(method,consumer,highAt+1,liveAfter)
            || upperOperand is Register upperSlot && SlotRead(cfg,upperSlot.Name))return false;
        // (gap-verify F11) frame slots strictly inside the widened copy (`ldur x1, [sp, #4]` of GMTIME.timestmp at +4) would read a
        // slot nothing writes now: each read of one after the copy in this block, before any call or write into the copy, that is
        // exactly a field of the struct becomes [copy + k]; a read of an inner slot anywhere else refuses the widening
        var innerReads=new List<(Instruction Instruction,int Operand,long Offset)>();
        if(lowOperand is Register lowSlotRegister && SlotOffset(lowSlotRegister.Name,out var lowStart))
        {
            bool Inner(string name,out long k)=>SlotOffset(name,out k) && k>lowStart && k<lowStart+size;
            var proof=new LocalVariable("layout-proof",lowSlotRegister,type);
            var stopped=false;
            for(var i=highAt+1;i<consumer.Instructions.Count && !stopped;i++)
            {
                var instruction=consumer.Instructions[i];
                for(var n=0;n<instruction.Operands.Count;n++)
                {
                    if(n==0 && instruction.Destination is Register)continue;
                    if(instruction.Operands[n] is not Register {Name:var read} || !Inner(read,out var k))continue;
                    var width=instruction.NativeReadSize;
                    if(width<=0 || k+width>lowStart+size || NestedFieldAccess.Find(type,proof,k-lowStart,width) is not {} field
                        || ChainOffset(field)!=k-lowStart
                        || (field.Field.FieldType.IsValueType?TypeSizes.UnboxedSize(field.Field.FieldType,8):8)!=width)return false;
                    innerReads.Add((instruction,n,k-lowStart));
                }
                if(instruction.IsCall || instruction.ImplicitDefinition!=null
                    || instruction.Destination is Register {Name:var w} && SlotOffset(w,out var wk) && wk>=lowStart && wk<lowStart+size)stopped=true;
            }
            var claimed=innerReads.Select(r=>r.Instruction).ToHashSet();
            foreach(var instruction in cfg.Instructions)
            {
                if(claimed.Contains(instruction))continue;
                for(var n=0;n<instruction.Operands.Count;n++)
                {
                    if(n==0 && instruction.Destination is Register && instruction.Operands[0] is Register)continue;   // a write
                    if(instruction.Operands[n] switch{Register r=>r.Name,AddressOf {Target:Register t}=>t.Name,MemoryOperand {Base:Register b}=>b.Name,_=>null} is {} named
                        && Inner(named,out _))return false;
                }
            }
        }
        // read through a register copy of the returned value made at the low store (the frame slot may hold other structs
        // elsewhere in the method - UnionStateTransitionController.TransitionShowTrainerCard reuses it for a ZUKAN_WORK - and its
        // one local then takes that type, which has no field there)
        if(innerReads.Count>0)
        {
            var serial=cfg.Instructions.Select(i=>i.Index).DefaultIfEmpty(0).Max()+1;
            var copy=new Register(null,"ret_copy_"+serial);
            consumer.Instructions.Insert(at,new Instruction(serial,OpCode.Move,copy,new Register(null,"X0")){NativeAddress=low.NativeAddress});
            foreach(var (instruction,operand,offset) in innerReads)
                instruction.SetOperand(operand,new MemoryOperand(copy,addend:offset));
        }
        low.NativeWriteSize=checked((int)size);
        high.OpCode=OpCode.Nop;high.SetOperands();high.NativeWriteSize=0;high.NativeZeroSize=0;
        return true;
    }

    // a direct call returning an ordinary 9..16-byte struct in X0:X1 (not HFA, not through a hidden buffer): its type
    private static TypeAnalysisContext? EligibleReturn(MethodAnalysisContext method,Instruction call)
    {
        if(call is not {OpCode:OpCode.Call,Operands:[Immediate address,Register result,..]}
            || result.Name!="X0" || !method.AppContext.MethodsByAddress.TryGetValue(address.UnsignedValue,out var targets)
            || targets.Count!=1)return null;
        var target=targets[0];var type=target.ReturnType;
        if(target.IsVoid || !type.IsValueType || type.HasAnyGenericParameters()
            || TypeSizes.IsScalarValueType(type) || Arm64HfaLayout.Fields(type)!=null
            || method.AppContext.InstructionSet.CallingConventionResolver!.ReturnsViaHiddenBuffer(target))return null;
        return TypeSizes.UnboxedSize(type,8)-8 is 1 or 2 or 4 or 8 ? type : null;
    }

    // the block's last writes of X0 and X1 are both the constant 0, with no call after them
    private static bool ZeroPair(Block block)
    {
        bool x0=false,x1=false;
        for(var i=block.Instructions.Count-1;i>=0 && !(x0 && x1);i--)
        {
            var instruction=block.Instructions[i];
            if(instruction.OpCode is OpCode.Call or OpCode.CallVoid or OpCode.Return or OpCode.IndirectJump)return false;
            if(instruction.ImplicitDefinition is {Name:"X0" or "X1"})return false;
            if(instruction.Destination is not Register {Name:var name} || name is not ("X0" or "X1"))continue;
            if(instruction is not {OpCode:OpCode.Move,Operands:[_,Immediate {Value:0}]})return false;
            if(name=="X0"){if(x0)continue;x0=true;}else{if(x1)continue;x1=true;}
        }
        return x0 && x1;
    }

    // the high half's destination: [base + off + 8] - or, when the low half went to [stack slot s + off] (an address-taken frame
    // struct: `stp x0, x1, [sp]; mov x0, sp; bl AnimationClipPlayable.GetAnimationClip`), StackAnalyzer's own register for the
    // frame slot 8 bytes above s + off (gap-verify: the X1 half of a 16-byte return copied into a frame struct was left a
    // separate slot, the X0 store became `local.m_Handle.m_Handle = <whole struct>` - verify: V into an I field)
    private static bool HighHalf(Register basis,long addend,IOperand upper,bool slotLow)
    {
        if(upper is MemoryOperand {Base:Register highBase,Index:null,Scale:0} memory)
            return !slotLow && basis.Equals(highBase) && memory.Addend==addend+8;
        return upper is Register {Version:-1} slot && basis.Version==-1
            && SlotOffset(basis.Name,out var low) && SlotOffset(slot.Name,out var high) && high==low+addend+8;
    }

    // only the lane packing Arm64HfaRecovery.PackPair emits for a call's X1: writes of pair_* temporaries and finally X1
    private static bool IsPairProjection(Block block)
        => block.Instructions.Count>0 && block.Instructions[^1] is {OpCode:OpCode.Move,Operands:[Register {Name:"X1"},Register {Name:var last}]}
           && last.StartsWith("pair_",System.StringComparison.Ordinal)
           && block.Instructions.Take(block.Instructions.Count-1).All(i=>i.Destination is Register {Name:var d}
               && d.StartsWith("pair_",System.StringComparison.Ordinal)
               && i.OpCode is OpCode.Move or OpCode.NumericConvert or OpCode.ShiftLeft or OpCode.Or or OpCode.Call);

    // the separate frame-slot register is read somewhere (directly, or as an address/base): its value is not only memory the
    // widened low store now covers - keep the high store
    private static bool SlotRead(ISILControlFlowGraph cfg,string name)
    {
        foreach(var instruction in cfg.Instructions)
            for(var i=0;i<instruction.Operands.Count;i++)
            {
                var operand=instruction.Operands[i];
                if(i==0 && operand is Register && instruction.Destination is Register d && d.Name==name)continue;
                if(Uses(operand,name))return true;
            }
        return false;
    }

    private static bool SlotOffset(string name,out long offset)
    {
        offset=0;
        if(!name.StartsWith("stack_",System.StringComparison.Ordinal))return false;
        var text=name.Substring(6);var negative=text.StartsWith("-",System.StringComparison.Ordinal);
        if(negative)text=text.Substring(1);
        if(!long.TryParse(text,System.Globalization.NumberStyles.AllowHexSpecifier,System.Globalization.CultureInfo.InvariantCulture,out var value))return false;
        offset=negative?-value:value;return true;
    }

    private static bool UnobservedAfter(MethodAnalysisContext method,Block start,int index,int initial=3)
    {
        var pending=new Queue<(Block Block,int Index,int Live)>();pending.Enqueue((start,index,initial));
        var seen=new HashSet<(Block,int,int)>();var budget=0;
        while(pending.TryDequeue(out var point))
        {
            if(!seen.Add(point))continue;
            var live=point.Live;
            for(var i=point.Index;i<point.Block.Instructions.Count;i++)
            {
                if(++budget>512)return false;
                var instruction=point.Block.Instructions[i];
                if(instruction.OpCode==OpCode.Return && method.IsVoid)break;
                // (2026-12-04 gap-boot) an IL2CPP class/metadata init helper lifted with the raw x0..x7/v0..v7 list reads only x0 and
                // clobbers the caller-saved rest (DailyEventWork.UpdateDateCheck: GMTIME in X0:X1, then a class-init guard
                // before `mov x1, xzr`)
                if(instruction is {OpCode:OpCode.Call or OpCode.CallVoid} && instruction.Operands.Count>0 && instruction.Operands[0] is Immediate helper
                    && InitHelpers(method).Contains(helper.UnsignedValue))
                {
                    var arguments=instruction.Operands.Skip(instruction.OpCode==OpCode.Call?2:1).Take(1);
                    if((live&1)!=0 && arguments.Any(o=>Uses(o,"X0")))return false;
                    live=0;break;
                }
                // (gap-memory r20) Arm64HfaRecovery's whole pair argument taken from X0 (`IsValid(p)` right after the copy:
                // `Move pair_arg_0_cN, X0`) reads the returned struct whole, as the widened copy now does
                if((live&1)!=0 && instruction is {OpCode:OpCode.Move,Operands:[Register {Name:var pairCopy},Register {Name:"X0"}]}
                    && pairCopy.StartsWith("pair_arg_",System.StringComparison.Ordinal))continue;
                foreach(var operand in instruction.Operands)
                    if(!(operand is Register && Equals(operand,instruction.Destination))
                        && ((live&1)!=0 && Uses(operand,"X0") || (live&2)!=0 && Uses(operand,"X1")))return false;
                if(instruction.Destination is Register written)
                {if(written.Name=="X0")live&=~1;if(written.Name=="X1")live&=~2;}
                // Unknown call ABI/clobbers cannot license skipping a use.
                if(instruction.ImplicitDefinition is {} implicitRegister
                    && ((live&1)!=0 && implicitRegister.Name=="X0" || (live&2)!=0 && implicitRegister.Name=="X1"))return false;
                if(live==0)break;
            }
            if(live!=0)foreach(var successor in point.Block.Successors)pending.Enqueue((successor,0,live));
        }
        return true;
    }
    private static HashSet<ulong> InitHelpers(MethodAnalysisContext method)
    {
        var keys=method.AppContext.GetOrCreateKeyFunctionAddresses();
        var set=new HashSet<ulong>{keys.il2cpp_codegen_runtime_class_init,keys.il2cpp_runtime_class_init_actual,keys.il2cpp_runtime_class_init_export,
            keys.il2cpp_codegen_initialize_method,keys.il2cpp_vm_metadatacache_initializemethodmetadata,keys.il2cpp_codegen_initialize_runtime_metadata};
        set.Remove(0);
        return set;
    }

    private static bool Uses(IOperand operand,string name)=>operand switch
    {
        Register r=>r.Name==name,
        MemoryOperand m=>m.Base!=null && Uses(m.Base,name) || m.Index!=null && Uses(m.Index,name),
        AddressOf a=>Uses(a.Target,name),
        _=>false
    };

    private static long ChainOffset(FieldReference access)
    {
        long total=0;
        for(var link=access;link!=null;link=link.Parent)total+=link.Offset;
        return total;
    }
}
