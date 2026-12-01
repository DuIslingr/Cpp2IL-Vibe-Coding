using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// Metadata may identify an address-taken stack value only after the initial
// native stack pass. Preserve its full-width zero as mutable struct storage
// BEFORE SSA forwarding can substitute scalar zero into its later reads.
public static class TypedStructZeroRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        var count = 0;
        var roots = new List<(Instruction Instruction, Block Block, long Offset, long Size)>();
        foreach (var block in method.ControlFlowGraph!.Blocks)
        foreach (var instruction in block.Instructions)
        {
            if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable { Type: { } type } root, var source] }
                || !type.IsValueType || type.HasAnyGenericParameters() || TypeSizes.IsScalarValueType(type))continue;
            var size=type is GenericInstanceTypeAnalysisContext
                ? ClosedGenericValueLayout.TryGet(type,method.AppContext.Binary.PointerSizeBytes)?.Size??0
                : TypeSizes.UnboxedSize(type,method.AppContext.Binary.PointerSizeBytes);
            if(source is DefaultStructValue initialized && TrivialConstructorRecovery.SameType(initialized.Type,type))
            {
                if(size is > 0 and <= 256 && SlotOffset(root,out var at))roots.Add((instruction,block,at,size));
                continue;
            }
            if(source is not (Immediate {Value:0} or LocalVariable or DefaultStructValue))continue;
            if(size is <=0 or >256)continue;
            // NativeZeroSize is an independently checked original byte union,
            // recorded before SSA/typing can turn a shared zero register into
            // one particular aggregate. A partial vector store can therefore
            // initialize a DIFFERENT full aggregate without copying that
            // register's inferred managed type. Width alone only proves an
            // immediate zero; an arbitrary local needs the full zero proof.
            if(instruction.NativeZeroSize<size
                && (source is not Immediate {Value:0} || instruction.NativeWriteSize!=size)
                && !(source is Immediate {Value:0} && SplitZeroCovers(block,instruction,root,size)))continue;
            instruction.SetOperand(1, new DefaultStructValue(type));
            if(SlotOffset(root,out var offset))roots.Add((instruction,block,offset,size));
            count++;
        }
        // The rest of the same zeroing (str xzr to an interior slot) is part of
        // default(T). Left as a scalar `slot = 0`, SSA forwards that zero into a
        // later read of the slot although a by-address call (MoveNext(&e))
        // rewrote it - foreach lost its loop variable. Drop the interior zero
        // stores the default value covers, in the same block as the root.
        foreach (var (rootInstruction, block, offset, size) in roots)
        {
            var at = block.Instructions.IndexOf(rootInstruction);
            for (var k = 0; k < block.Instructions.Count; k++)
            {
                if (k == at || block.Instructions[k] is not { OpCode: OpCode.Move, Operands: [LocalVariable slot, Immediate { Value: 0 }] } zero
                    || !SlotOffset(slot,out var inner) || inner <= offset || inner >= offset + size
                    || Math.Abs(k - at) > 8 || UsedBetween(block,Math.Min(k,at),Math.Max(k,at),slot.Register.Name))continue;
                zero.OpCode = OpCode.Nop; zero.SetOperands();
                count++;
            }
        }
        return count;
    }

    // stp xzr,xzr,[sp,#B]; str xzr,[sp,#B+16] ...: nearby immediate-zero stores in the
    // same block whose native byte ranges together cover the whole [B, B+size).
    private static bool SplitZeroCovers(Block block,Instruction rootInstruction,LocalVariable root,long size)
    {
        if(!SlotOffset(root,out var start))return false;
        var covered=new bool[size];
        var at=block.Instructions.IndexOf(rootInstruction);
        for(var k=Math.Max(0,at-8);k<Math.Min(block.Instructions.Count,at+9);k++)
        {
            if(block.Instructions[k] is not {OpCode:OpCode.Move,Operands:[LocalVariable slot,Immediate {Value:0}]} zero
                || !SlotOffset(slot,out var offset) || offset<start || offset>=start+size)continue;
            var width=Math.Max(zero.NativeZeroSize,zero.NativeWriteSize);
            if(width<=0)return false;
            if(k!=at && UsedBetween(block,Math.Min(k,at),Math.Max(k,at),slot.Register.Name))return false;
            for(var b=offset-start;b<Math.Min(size,offset-start+width);b++)covered[b]=true;
        }
        return covered.All(c=>c);
    }

    private static bool UsedBetween(Block block,int from,int to,string slot)
    {
        for (var k = from + 1; k < to; k++)
            if (block.Instructions[k].Operands.Any(o => o is LocalVariable l && l.Register.Name == slot
                    || o is AddressOf { Target: LocalVariable a } && a.Register.Name == slot)
                || block.Instructions[k].IsCall)return true;
        return false;
    }

    private static bool SlotOffset(LocalVariable local,out long offset)
    {
        offset = 0;
        var name = local.Register.Name;
        if (name == null || !name.StartsWith("stack_",StringComparison.Ordinal)) return false;
        var text = name.Substring(6);
        var negative = text.StartsWith("-",StringComparison.Ordinal);
        if (negative) text = text.Substring(1);
        if (!long.TryParse(text,NumberStyles.AllowHexSpecifier,CultureInfo.InvariantCulture,out var value) || value < 0) return false;
        offset = negative ? -value : value;
        return true;
    }
}
