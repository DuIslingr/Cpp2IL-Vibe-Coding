using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// IL2CPP inlines small getters of closed generic STRUCTS (foreach over a
// Dictionary KeyCollection reads Enumerator.currentKey straight from the stack
// copy). The private field does not exist under another runtime's BCL, so put
// the getter back - only when this instantiation's native getter is exactly
// LDR <ret>,[X0,#offset]; RET for that field (struct `this` has no header) and
// the property is the field's only such getter. No name conventions.
public static class ValueGetterFieldRecovery
{
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext,Dictionary<MethodAnalysisContext,List<ConcreteGenericMethodAnalysisContext>>> Index=new();

    public static int Run(MethodAnalysisContext method)
    {
        if(method.ControlFlowGraph is not {} graph || method.AppContext.Binary.PointerSizeBytes!=8
            || method.AppContext.InstructionSet is not Cpp2IL.Core.InstructionSets.NewArmV8InstructionSet)return 0;
        var count=0;
        var serial=graph.Instructions.Select(i=>i.Index).DefaultIfEmpty(0).Max()+1;
        foreach(var block in graph.Blocks)
        for(var index=0;index<block.Instructions.Count;index++)
        {
            var instruction=block.Instructions[index];
            for(var i=0;i<instruction.Operands.Count;i++)
            {
                if(instruction.Operands[i] is not FieldReference field || ReferenceEquals(instruction.Destination,field))continue;
                // The chain root..leaf (enumerator.current.value): every link private, each
                // owner a closed generic struct, each link restored through a proven getter.
                var chain=new List<FieldReference>();
                for(var link=field;link!=null && chain.Count<4;link=link.Parent)chain.Insert(0,link);
                if(chain[0].Parent!=null || chain[0].Local.Type is not GenericInstanceTypeAnalysisContext {IsValueType:true} rootType
                    || TrivialConstructorRecovery.SameType(method.DeclaringType,rootType))continue;
                var getters=new List<ConcreteGenericMethodAnalysisContext>();
                TypeAnalysisContext owner=rootType;
                foreach(var link in chain)
                {
                    if(link.Field.IsStatic || link.Field.Visibility==FieldAttributes.Public
                        || owner is not GenericInstanceTypeAnalysisContext {IsValueType:true} closed
                        || Getter(method.AppContext,closed,link.Field,link.Offset) is not {} getter){getters.Clear();break;}
                    getters.Add(getter);owner=getter.ReturnType;
                }
                if(getters.Count!=chain.Count)continue;
                IOperand receiver=new AddressOf(chain[0].Local);
                for(var g=0;g<getters.Count;g++)
                {
                    var last=g==getters.Count-1;
                    if(last && instruction is {OpCode:OpCode.Move,Operands:[LocalVariable result,_]} && i==1)
                    {
                        instruction.OpCode=OpCode.Call;
                        instruction.SetOperands(getters[g],result,receiver);
                        instruction.NativeReadSize=0;
                        break;
                    }
                    // A folded read (enumerator.current.Stop()) or an inner link: read
                    // into a temporary through the getter right before the consumer.
                    var temporary=new LocalVariable("value_getter_"+serial,new Register(null,"VALUE_GETTER_"+serial),getters[g].ReturnType);
                    var call=new Instruction(serial++,OpCode.Call);
                    call.SetOperands(getters[g],temporary,receiver);
                    method.Locals.Add(temporary);block.Instructions.Insert(index,call);index++;
                    if(last)instruction.SetOperand(i,temporary);
                    else receiver=new AddressOf(temporary);
                }
                block.CalculateBlockType();count++;
                break;
            }
        }
        return count;
    }

    private static ConcreteGenericMethodAnalysisContext? Getter(ApplicationAnalysisContext app,GenericInstanceTypeAnalysisContext owner,FieldAnalysisContext target,int offset)
    {
        var index=Index.GetValue(app,a=>{
            var map=new Dictionary<MethodAnalysisContext,List<ConcreteGenericMethodAnalysisContext>>();
            lock(a.ConcreteGenericMethodsByRef)
            foreach(var concrete in a.ConcreteGenericMethodsByRef.Values)
            {
                if(!map.TryGetValue(concrete.BaseMethodContext,out var list))map[concrete.BaseMethodContext]=list=[];
                list.Add(concrete);
            }
            return map;
        });
        var found=new List<ConcreteGenericMethodAnalysisContext>();
        if(Trace)Console.Error.WriteLine($"ValueGetter: {owner.FullName} . {target.Name} @{offset} ({target.FieldType.FullName})");
        foreach(var property in owner.GenericType.Properties)
        {
            if(property.Getter is not {IsStatic:false} open || open.Parameters.Count!=0 || open.GenericParameters.Count!=0
                || !index.TryGetValue(open,out var variants))continue;
            var exact=variants.Where(c=>TrivialConstructorRecovery.SameType(c.DeclaringType,owner)).ToArray();
            if(Trace)foreach(var c in exact)Console.Error.WriteLine($"  exact {c.Name} {c.ReturnType.FullName} @{c.UnderlyingPointer:X} loads={Loads(app,c.UnderlyingPointer,offset,c.ReturnType)} size={ClosedGenericValueLayout.TryGet(c.ReturnType,8)?.Size}");
            if(exact.Length>0)
            {
                foreach(var concrete in exact)
                    if(concrete.ReturnType.FullName==target.FieldType.FullName
                        && Loads(app,concrete.UnderlyingPointer,offset,concrete.ReturnType)
                        && !found.Contains(concrete))found.Add(concrete);
                continue;
            }
            // No compiled copy for this instantiation (inlined everywhere, or only a
            // shared one): the getter IL is the same for every instantiation, so
            // another instantiation's native getter loading the SAME-NAMED field of
            // ITS validated layout proves the getter returns this field.
            {
                var proven=variants.Any(v=>v.DeclaringType is GenericInstanceTypeAnalysisContext other
                    && ClosedGenericValueLayout.Fields(other,8) is {} layout
                    && layout.Where(f=>f.Field.Name==target.Name).ToArray() is [var same]
                    && Loads(app,v.UnderlyingPointer,(int)same.Offset,v.ReturnType));
                if(proven)
                {
                    var built=new ConcreteGenericMethodAnalysisContext(open,owner.GenericArguments,[]);
                    if(built.ReturnType.FullName==target.FieldType.FullName)found.Add(built);
                }
            }
        }
        return found.Count==1?found[0]:null;
    }

    private static readonly bool Trace=Environment.GetEnvironmentVariable("CPP2IL_TRACE_VALUE_GETTER")=="1";

    private static bool IsScalar(TypeAnalysisContext type)
        => type.FullName is "System.Boolean" or "System.Byte" or "System.SByte" or "System.Char" or "System.Int16" or "System.UInt16"
            or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.Single" or "System.Double"
            or "System.IntPtr" or "System.UIntPtr";

    private static bool Loads(ApplicationAnalysisContext app,ulong address,int offset,TypeAnalysisContext returned)
    {
        var binary=app.Binary;
        if(address==0 || address%4!=0 || !binary.TryMapVirtualAddressToRaw(address,out var raw) || raw<0 || raw>binary.RawLength-8)return false;
        var code=binary.GetRawBinaryContent().Slice((int)raw,8);
        var scalar=returned.IsEnumType?returned.EnumUnderlyingType:returned;
        var (encoding,bytes)=(scalar?.FullName) switch {
            "System.Boolean" or "System.Byte"=>(0x39400000u,1),"System.SByte"=>(0x39c00000u,1),
            "System.Char" or "System.UInt16"=>(0x79400000u,2),"System.Int16"=>(0x79c00000u,2),
            "System.Int32" or "System.UInt32"=>(0xb9400000u,4),
            "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr"=>(0xf9400000u,8),
            "System.Single"=>(0xbd400000u,4),"System.Double"=>(0xfd400000u,8),_=>(0u,0)};
        if(bytes==0 && !returned.IsValueType){encoding=0xf9400000u;bytes=8;}
        if(bytes==0)return returned.IsValueType && !returned.IsEnumType && StructLoads(binary,raw,offset,returned);
        if(BitConverter.ToUInt32(code[4..])!=0xd65f03c0u)return false;
        var word=BitConverter.ToUInt32(code[..4]);
        // Rt = 0 (return register), Rn = X0 (the struct pointer), unsigned scaled offset.
        return (word&0xffc003ffu)==encoding && ((word>>10)&4095)*bytes==offset;
    }

    // A struct of 9..16 bytes comes back in X0:X1 (AAPCS64, not HFA): the getter
    // must be loads from [X0,#imm] (LDR/LDP 64-bit), register moves and RET only,
    // ending with X0 = the 8 bytes at offset and X1 = the 8 bytes at offset+8.
    // (8-byte structs: X0 alone.) Anything else - HFA, indirect x8 - is not proven.
    private static bool StructLoads(LibCpp2IL.Il2CppBinary binary,long raw,int offset,TypeAnalysisContext returned)
    {
        var size=returned is GenericInstanceTypeAnalysisContext
            ? ClosedGenericValueLayout.TryGet(returned,8)?.Size??0 : TypeSizes.UnboxedSize(returned,8);
        var members=returned is GenericInstanceTypeAnalysisContext
            ? ClosedGenericValueLayout.Fields(returned,8)?.Select(f=>f.Field.FieldType).ToArray()
            : returned.Fields.Where(f=>!f.IsStatic).Select(f=>f.FieldType).ToArray();
        // (an all-float struct is an HFA: returned in S/D registers, not X0:X1)
        if(size is <=0 or >16 || members is not {Length:>0}
            || members.All(t=>t.FullName is "System.Single" or "System.Double"))return false;
        if(raw>binary.RawLength-32)return false;
        var code=binary.GetRawBinaryContent().Slice((int)raw,32);
        var regs=new long?[32];var baseIntact=true;
        for(var k=0;k<8;k++)
        {
            var w=BitConverter.ToUInt32(code.Slice(k*4,4));
            if(w==0xd65f03c0u)
                return regs[0]==offset && (size<=8 || regs[1]==offset+8);
            if((w&0xffc00000u)==0xf9400000u)                           // LDR Xt,[Xn,#imm]
            {
                var rt=(int)(w&31);var rn=(w>>5)&31;
                if(rn!=0 || !baseIntact)return false;
                regs[rt]=((w>>10)&4095)*8;if(rt==0)baseIntact=false;continue;
            }
            if((w&0xffc00000u)==0xa9400000u)                           // LDP Xt,Xt2,[Xn,#imm]
            {
                var rt=(int)(w&31);var rt2=(int)((w>>10)&31);var rn=(w>>5)&31;
                var imm=(long)((w>>15)&0x7f);if(imm>=64)imm-=128;
                if(rn!=0 || !baseIntact || imm<0)return false;
                regs[rt]=imm*8;regs[rt2]=imm*8+8;if(rt==0 || rt2==0)baseIntact=false;continue;
            }
            if((w&0xffe0ffe0u)==0xaa0003e0u)                           // MOV Xd,Xm
            {
                var rd=(int)(w&31);var rm=(int)((w>>16)&31);
                regs[rd]=regs[rm];if(rd==0)baseIntact=false;continue;
            }
            return false;
        }
        return false;
    }
}
