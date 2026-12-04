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
            if(call is not {OpCode:OpCode.Call,Operands:[Immediate address,Register result,..]}
                || result.Name!="X0" || !method.AppContext.MethodsByAddress.TryGetValue(address.UnsignedValue,out var targets)
                || targets.Count!=1)continue;
            var target=targets[0];var type=target.ReturnType;
            if(target.IsVoid || !type.IsValueType || type.HasAnyGenericParameters()
                || TypeSizes.IsScalarValueType(type) || Arm64HfaLayout.Fields(type)!=null
                || method.AppContext.InstructionSet.CallingConventionResolver!.ReturnsViaHiddenBuffer(target))continue;
            var size=TypeSizes.UnboxedSize(type,8);var highWidth=size-8;
            if(highWidth is not (1 or 2 or 4 or 8))continue;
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
            if(at+1>=consumer.Instructions.Count)continue;
            var low=consumer.Instructions[at];var high=consumer.Instructions[at+1];
            // the low half's destination: [base + off], or (gap-verify) a frame slot StackAnalyzer named stack_N (the struct's start)
            if(low is not {OpCode:OpCode.Move,NativeWriteSize:8,Operands:[var lowOperand,Register lowValue]})continue;
            Register basis;long lowAddend;
            if(lowOperand is MemoryOperand {Base:Register memoryBase,Index:null,Scale:0} destination){basis=memoryBase;lowAddend=destination.Addend;}
            else if(lowOperand is Register {Version:-1} lowSlot && SlotOffset(lowSlot.Name,out _)){basis=lowSlot;lowAddend=0;}
            else continue;
            if(lowValue.Name!="X0" || basis.Name is "X0" or "X1" || lowAddend>long.MaxValue-8
                || high is not {OpCode:OpCode.Move,Operands:[var upperOperand,Register highValue]}
                || highValue.Name!="X1" || high.NativeWriteSize!=highWidth
                || !HighHalf(basis,lowAddend,upperOperand,lowOperand is Register)
                || low.ImplicitDefinition!=null || high.ImplicitDefinition!=null
                || !UnobservedAfter(method,consumer,at+2)
                || upperOperand is Register upperSlot && SlotRead(cfg,upperSlot.Name))continue;
            low.NativeWriteSize=checked((int)size);
            high.OpCode=OpCode.Nop;high.SetOperands();high.NativeWriteSize=0;high.NativeZeroSize=0;
            changed++;
        }
        return changed;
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

    private static bool UnobservedAfter(MethodAnalysisContext method,Block start,int index)
    {
        var pending=new Queue<(Block Block,int Index,int Live)>();pending.Enqueue((start,index,3));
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
    private static bool Uses(IOperand operand,string name)=>operand switch
    {
        Register r=>r.Name==name,
        MemoryOperand m=>m.Base!=null && Uses(m.Base,name) || m.Index!=null && Uses(m.Index,name),
        AddressOf a=>Uses(a.Target,name),
        _=>false
    };
}
