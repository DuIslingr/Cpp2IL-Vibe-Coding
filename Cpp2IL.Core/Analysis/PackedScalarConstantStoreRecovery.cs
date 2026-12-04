using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// Native integer bits can represent a packed enum/integer/float FIELD STORE,
// not arithmetic. Use complete unique metadata lanes, never guessed offsets.
// Native access width/atomicity is not established until the rebuilt code and
// every global gate pass. No references, padding, partial fields or NaN payloads.
public static class PackedScalarConstantStoreRecovery
{
    public static int Run(MethodAnalysisContext method)
        =>CheckedUnboxRecovery.SupportsBinaryAgnostic(method.AppContext)?Recover(method):0;

    internal static int Recover(MethodAnalysisContext method)
    {
        if(method.ControlFlowGraph is not {} graph)return 0;
        var serial=graph.Instructions.Select(i=>i.Index).DefaultIfEmpty(0).Max()+1;var count=0;
        foreach(var block in graph.Blocks)
        for(var n=0;n<block.Instructions.Count;n++)
        {
            var store=block.Instructions[n];
            // (gap-memory r14) or a local every definition of which is a constant (WindowAnimator.OnUpdate: `mov w8, #2` /
            // `mov w8, #4` on two paths, then `str x8, [x0, #0x38]` over currentState + timer): a lane on which all those
            // constants agree is that literal; the lowest lane, when it differs, is the local narrowed to that lane's integer
            LocalVariable? variable=null;ulong[]? constants=null;
            if(store is {OpCode:OpCode.Move,NativeReadSize:0,NativeWriteSize:2 or 4 or 8,Operands:[_,LocalVariable {Type:{} variableType} stored]}
                // (a non-negative constant is the same 64 bits whether a W or an X move wrote it, so the local's own width
                // does not bound the store's)
                && Integer(variableType) is not null
                && Constants(graph,stored) is {Count:>0} set)
            {variable=stored;constants=set.ToArray();}
            if(store is not {OpCode:OpCode.Move,NativeReadSize:0,NativeWriteSize:2 or 4 or 8,Operands:[var destination,var operand]}
                || operand is not Immediate && constants==null
                ||PackedPrimitiveFieldCopyRecovery.Address(destination) is not {} address)continue;
            constants??=[((Immediate)operand).UnsignedValue];
            var options=new[]{1,2,4,8}.Select(w=>(Width:w,Fields:PackedPrimitiveFieldCopyRecovery.Fields(method,address,store.NativeWriteSize,w)))
                .Where(p=>p.Fields is {Length:>1}).ToArray();
            if(options.Length!=1)continue;
            var width=options[0].Width;var fields=options[0].Fields!;
            var literals=new List<IOperand>();Instruction? narrowing=null;
            for(var lane=0;lane<fields.Length;lane++)
            {
                var laneBits=constants.Select(c=>(c>>(lane*width*8))&(ulong.MaxValue>>((8-width)*8))).Distinct().ToArray();
                var type=fields[lane].Field.FieldType;
                if(type.IsEnumType)type=type.EnumUnderlyingType!;
                if(laneBits.Length!=1)
                {
                    // the lowest lane of the stored local, narrowed: an integral lane only
                    if(lane!=0 || variable==null || type==null || Integer(type) is not {} laneWidth || laneWidth!=width)break;
                    var name="packed_lane_"+serial;
                    var narrowed=new LocalVariable(name,new Register(null,name),type);method.Locals.Add(narrowed);
                    narrowing=new Instruction(serial++,OpCode.NumericConvert,narrowed,type,variable.Type!,variable);
                    literals.Add(narrowed);continue;
                }
                var bits=laneBits[0];
                IOperand? literal=type?.FullName switch {
                    "System.Boolean" when bits<=1=>new Immediate((long)bits),
                    "System.Byte" or "System.Char" or "System.UInt16" or "System.UInt32"=>new Immediate((long)bits),
                    "System.SByte"=>new Immediate(unchecked((sbyte)bits)),
                    "System.Int16"=>new Immediate(unchecked((short)bits)),
                    "System.Int32"=>new Immediate(unchecked((int)bits)),
                    "System.Int64" or "System.UInt64"=>new Immediate(unchecked((long)bits)),
                    "System.Single" when float.IsFinite(BitConverter.Int32BitsToSingle(unchecked((int)bits)))
                        =>new FloatLiteral(BitConverter.Int32BitsToSingle(unchecked((int)bits))),
                    _=>null
                };
                if(literal==null)break;
                literals.Add(literal);
            }
            if(literals.Count!=fields.Length)continue; // ALL byte/type/value checks before mutation.
            if(narrowing!=null){block.Instructions.Insert(n++,narrowing);}
            store.SetOperands(fields[0],literals[0]);store.NativeWriteSize=width;store.NativeFloatingPointSize=0;
            for(var lane=1;lane<fields.Length;lane++)
                block.Instructions.Insert(n+lane,new Instruction(serial++,OpCode.Move,fields[lane],literals[lane]){NativeWriteSize=width});
            n+=fields.Length-1;block.CalculateBlockType();count++;
        }
        return count;
    }

    private static int? Integer(TypeAnalysisContext type)
    {
        if(type.IsEnumType)type=type.EnumUnderlyingType!;
        return type?.FullName switch {
            "System.Byte" or "System.SByte" or "System.Boolean"=>1,"System.Char" or "System.Int16" or "System.UInt16"=>2,
            "System.Int32" or "System.UInt32"=>4,"System.Int64" or "System.UInt64"=>8,_=>null};
    }

    // every definition of the local a plain constant move (no other writer, address never taken), else null
    private static List<ulong>? Constants(Graphs.ISILControlFlowGraph graph,LocalVariable local)
    {
        var result=new List<ulong>();
        foreach(var instruction in graph.Instructions)
        {
            if(instruction.Operands.Any(o=>o is AddressOf {Target:LocalVariable a} && ReferenceEquals(a,local)))return null;
            if(!ReferenceEquals(instruction.Destination,local))continue;
            // a negative immediate may be a W-register move (zero-extended natively, sign-extended here): upper lanes unknown
            if(instruction is not {OpCode:OpCode.Move,NativeReadSize:0,Operands:[_,Immediate {Value:>=0} constant]})return null;
            result.Add(constant.UnsignedValue);
        }
        return result;
    }
}
