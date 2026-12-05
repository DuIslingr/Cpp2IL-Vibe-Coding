using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Graphs;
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
                // (gap-memory r10 recheck) a field operand in the destination position is a WRITE (Instruction.Destination is
                // null for it: a FieldReference counts as a constant operand): a getter cannot write the field - rebuilding it
                // as `t = getter(); t = value` dropped the write and added a read the source never made
                if(IsWriteTarget(instruction,i))
                {
                    // ... unless it only repeats a piece of a whole copy just made (S = E; S.current = E.current - the last
                    // piece of a native struct copy kept apart): then it writes nothing new and goes
                    if(RedundantCopyPiece(method,block,index,field) is {} pieceRead)
                    {
                        if(instruction.Operands[1] is not LocalVariable piece){instruction.OpCode=OpCode.Nop;instruction.SetOperands();count++;break;}
                        instruction.OpCode=OpCode.Nop;instruction.SetOperands();count++;
                        // the piece's read has no other use now: it goes too (else a getter call - e.Current right after
                        // GetEnumerator, before any MoveNext - stays behind as a dead read)
                        if(!graph.Instructions.Any(o=>!ReferenceEquals(o,pieceRead) && o.Operands.Any(x=>Mentions(x,piece))))
                        {pieceRead.OpCode=OpCode.Nop;pieceRead.SetOperands();}
                        break;
                    }
                    continue;
                }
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
                    // (BDSP fork) public links after the restored private prefix stay field reads of the getter's value
                    // (foreach over List<(A, B)>: enumerator.current.Item1 = Current.Item1)
                    if(getters.Count>0 && link.Field is {IsStatic:false, Visibility:FieldAttributes.Public})break;
                    if(link.Field.IsStatic || link.Field.Visibility==FieldAttributes.Public
                        || owner is not GenericInstanceTypeAnalysisContext {IsValueType:true} closed
                        || Getter(method.AppContext,closed,link.Field,link.Offset) is not {} getter){getters.Clear();break;}
                    getters.Add(getter);owner=getter.ReturnType;
                }
                if(getters.Count==0 || chain.Skip(getters.Count).Any(l=>l.Field.IsStatic || l.Field.Visibility!=FieldAttributes.Public))continue;
                var suffix=chain.Skip(getters.Count).ToArray();
                IOperand receiver=new AddressOf(chain[0].Local);
                for(var g=0;g<getters.Count;g++)
                {
                    var last=g==getters.Count-1;
                    if(last && suffix.Length==0 && instruction is {OpCode:OpCode.Move,Operands:[LocalVariable result,_]} && i==1)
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
                    if(last && suffix.Length==0)instruction.SetOperand(i,temporary);
                    else if(last)
                    {
                        FieldReference? rebuilt=null;
                        foreach(var link in suffix)rebuilt=new FieldReference(link.Field,temporary,link.Offset){Parent=rebuilt};
                        instruction.SetOperand(i,rebuilt!);
                    }
                    else receiver=new AddressOf(temporary);
                }
                block.CalculateBlockType();count++;
                break;
            }
        }
        return count;
    }

    // `S.f = v` at `index` where, in the same block, S = E (a whole copy of a struct local of the same type) came earlier and v
    // was read from E.f (the field itself, or its proven getter on &E), with nothing between the first of the two and the write
    // touching S or E: the copy already put E.f into S.f, so the write is redundant
    private static Instruction? RedundantCopyPiece(MethodAnalysisContext method,Block block,int index,FieldReference destination)
    {
        // (gap-battleui r4) `S.f = E.f` in one move (HashSet<T>.Enumerator._current in ParticleMovePosition: E = GetEnumerator();
        // W = E; S = W; S._current = E._current): S = W came earlier in this block, W is E or a single-def copy of it, and nothing
        // between touches S, W or E: the write repeats what the copy put there
        if(destination.Parent==null && block.Instructions[index] is {OpCode:OpCode.Move,Operands:[_,FieldReference {Parent:null} direct]}
           && direct.Field.Name==destination.Field.Name && direct.Offset==destination.Offset
           && destination.Local.Type is GenericInstanceTypeAnalysisContext {IsValueType:true} directClosed)
        {
            for(var k=index-1;k>=0;k--)
            {
                var candidate=block.Instructions[k];
                if(candidate is {OpCode:OpCode.Move,Operands:[LocalVariable whole,LocalVariable from]} && ReferenceEquals(whole,destination.Local))
                {
                    var origin=from;
                    if(!ReferenceEquals(direct.Local,from) && method.ControlFlowGraph is {} g
                       && g.Instructions.Where(i=>ReferenceEquals(i.Destination,from)).ToList() is [{OpCode:OpCode.Move,Operands:[_,LocalVariable original]} def]
                       && block.Instructions.IndexOf(def) is var at && at>=0 && at<k)
                    {
                        origin=original;
                        if(block.Instructions.Skip(at+1).Take(k-at-1).Any(i=>i.Operands.Any(o=>Mentions(o,original) || Mentions(o,from))))return null;
                    }
                    if(!ReferenceEquals(direct.Local,origin) || origin.Type==null || !TrivialConstructorRecovery.SameType(origin.Type,directClosed))return null;
                    if(block.Instructions.Skip(k+1).Take(index-k-1).Any(i=>i.Operands.Any(o=>Mentions(o,destination.Local) || Mentions(o,origin) || Mentions(o,from))))return null;
                    return block.Instructions[index];
                }
                if(candidate.Operands.Any(o=>Mentions(o,destination.Local)))return null;
            }
            return null;
        }
        if(destination.Parent!=null || block.Instructions[index] is not {OpCode:OpCode.Move,Operands:[_,LocalVariable value]})return null;
        var root=destination.Local;
        if(root.Type is not GenericInstanceTypeAnalysisContext {IsValueType:true} closed)return null;
        int copyAt=-1,valueAt=-1,aliasAt=-1;LocalVariable? source=null,alias=null;
        for(var k=index-1;k>=0 && (copyAt<0 || valueAt<0);k--)
        {
            var candidate=block.Instructions[k];
            if(copyAt<0 && candidate is {OpCode:OpCode.Move,Operands:[LocalVariable whole,LocalVariable from]} && ReferenceEquals(whole,root))
            {
                // (gap-battleui r4) W typed as E already (HashSet<T>.Enumerator in ParticleMovePosition: E = GetEnumerator(); W = E;
                // S = W; S._current = E.get_Current()): W is E as well when W's only definition copies E earlier in this block
                if(from.Type!=null && TrivialConstructorRecovery.SameType(from.Type,closed) && method.ControlFlowGraph is {} typedGraph
                    && typedGraph.Instructions.Where(i=>ReferenceEquals(i.Destination,from)).ToList() is [{OpCode:OpCode.Move,Operands:[_,LocalVariable typedOriginal]} typedDef]
                    && typedOriginal.Type!=null && TrivialConstructorRecovery.SameType(typedOriginal.Type,closed)
                    && block.Instructions.IndexOf(typedDef) is var typedAt && typedAt>=0 && typedAt<k
                    )
                {
                    // the read decides below which of the two it came from; prefer the original when the read names it
                    var valueDef=block.Instructions.Take(index).LastOrDefault(i=>ReferenceEquals(i.Destination,value));
                    if(valueDef is {OpCode:OpCode.Call,Operands:[_,_,AddressOf {Target:LocalVariable r}]} && ReferenceEquals(r,typedOriginal)
                       || valueDef is {OpCode:OpCode.Move,Operands:[_,FieldReference {Parent:null} vf]} && ReferenceEquals(vf.Local,typedOriginal))
                    {copyAt=k;source=typedOriginal;alias=from;aliasAt=typedAt;}
                    else {copyAt=k;source=from;}
                }
                else if(from.Type!=null && TrivialConstructorRecovery.SameType(from.Type,closed)){copyAt=k;source=from;}
                // (gap-classmeta r8, e2e battle: BattleCharacterSystem.<StartLoadAllCharacter>d__11) the copy through a register pair
                // kept as an untyped temp: W = E (earlier in this block, W's only definition), S = W, S.current = E.current - W is E
                else if(from.Type==null && method.ControlFlowGraph is {} graph
                    && graph.Instructions.Where(i=>ReferenceEquals(i.Destination,from)).ToList() is [{OpCode:OpCode.Move,Operands:[_,LocalVariable original]} aliasDef]
                    && original.Type!=null && TrivialConstructorRecovery.SameType(original.Type,closed)
                    && block.Instructions.IndexOf(aliasDef) is var at && at>=0 && at<k)
                {copyAt=k;source=original;alias=from;aliasAt=at;}
            }
            if(valueAt<0 && ReferenceEquals(candidate.Destination,value))valueAt=k;
        }
        if(Trace)Console.Error.WriteLine($"RedundantCopyPiece {destination.Local}.{destination.Field.Name} copyAt {copyAt} valueAt {valueAt} source {source} alias {alias}");
        if(copyAt<0 || valueAt<0 || source==null)return null;
        var read=block.Instructions[valueAt];
        var fromSource=read switch
        {
            {OpCode:OpCode.Move,Operands:[_,FieldReference {Parent:null} f]}=>ReferenceEquals(f.Local,source) && f.Offset==destination.Offset
                && f.Field.Name==destination.Field.Name,
            {OpCode:OpCode.Call,Operands:[MethodAnalysisContext getter,_,AddressOf {Target:LocalVariable receiver}]}=>ReferenceEquals(receiver,source)
                && Getter(method.AppContext,closed,destination.Field,destination.Offset) is {} proven && proven.Name==getter.Name
                && TrivialConstructorRecovery.SameType(getter.DeclaringType!,closed),
            _=>false
        };
        if(Trace)Console.Error.WriteLine($"  fromSource {fromSource} read {read}");
        if(!fromSource)return null;
        for(var k=Math.Min(aliasAt>=0?Math.Min(aliasAt,copyAt):copyAt,valueAt)+1;k<index;k++)
        {
            if(k==copyAt || k==valueAt)continue;
            if(block.Instructions[k].Operands.Any(o=>Mentions(o,root) || Mentions(o,source) || alias!=null && Mentions(o,alias)))return null;
        }
        // (gap-verify r4) the alias carries all of E then (W = E; S = W: the copy's other pieces are gone): typed as E and moved whole
        // (an untyped W was an object local: "stores V:Enumerator into a O local", StartLoadAllCharacter)
        if(alias!=null && alias.Type==null)
        {
            alias.Type=source.Type;
            foreach(var whole in new[]{block.Instructions[aliasAt],block.Instructions[copyAt]}){whole.NativeReadSize=0;whole.NativeWriteSize=0;}
        }
        // the read before the copy must not be separated from it by a write of E (checked above); a read after the copy reads E
        // after S = E, equally E.f
        return read;
    }

    private static bool Mentions(IOperand operand,LocalVariable local)=>operand switch
    {
        LocalVariable l=>ReferenceEquals(l,local),
        AddressOf a=>Mentions(a.Target,local),
        MemoryOperand m=>m.Base!=null && Mentions(m.Base,local) || m.Index!=null && Mentions(m.Index,local),
        FieldReference f=>ReferenceEquals(f.Local,local) || f.Parent!=null && Mentions(f.Parent,local),
        _=>false
    };

    private static bool IsWriteTarget(Instruction instruction,int operand)=>instruction.OpCode switch
    {
        OpCode.Call or OpCode.IndirectCall=>operand==1,
        OpCode.Move or OpCode.Phi or OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide or OpCode.Modulo
            or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned or OpCode.And or OpCode.Or or OpCode.Xor
            or OpCode.Not or OpCode.Negate or OpCode.Absolute or OpCode.CheckEqual or OpCode.CheckGreater or OpCode.CheckLess
            or OpCode.CheckNotEqual or OpCode.CheckGreaterOrEqual or OpCode.CheckLessOrEqual or OpCode.Newobj or OpCode.NewArr
            or OpCode.Box or OpCode.IsInst or OpCode.CastClass or OpCode.Unbox or OpCode.UnboxAny or OpCode.NumericConvert
            or OpCode.LoadVirtualFunction or OpCode.NewVirtualDelegate=>operand==0,
        _=>false
    };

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

    // A struct returned by value: the getter must be loads from [X0,#imm], register moves, stores to [X8,#imm] and RET only
    // (at most 24 instructions), leaving exactly the field's bytes where AAPCS64 returns that struct:
    //   9..16 bytes, not HFA: X0 = the 8 bytes at offset, X1 = the 8 bytes at offset+8 (8-byte structs: X0 alone);
    //   (BDSP fork) an HFA (Vector2/3/4, Color): V0..V3 = its float/double lanes (ldp s0, s1, [x0, #0x10]; ret);
    //   (BDSP fork) larger: copied whole to the caller's buffer at X8 (List<RaycastResult>.Enumerator.Current: ldp/stp pairs).
    private static bool StructLoads(LibCpp2IL.Il2CppBinary binary,long raw,int offset,TypeAnalysisContext returned)
    {
        var size=returned is GenericInstanceTypeAnalysisContext
            ? ClosedGenericValueLayout.TryGet(returned,8)?.Size??0 : TypeSizes.UnboxedSize(returned,8);
        var members=returned is GenericInstanceTypeAnalysisContext
            ? ClosedGenericValueLayout.Fields(returned,8)?.Select(f=>f.Field.FieldType).ToArray()
            : returned.Fields.Where(f=>!f.IsStatic).Select(f=>f.FieldType).ToArray();
        var lanes=returned is GenericInstanceTypeAnalysisContext ? null : Arm64HfaLayout.Fields(returned);
        if(size<=0 || members is not {Length:>0})return false;
        // (an all-float struct is an HFA: returned in S/D registers, not X0:X1)
        if(lanes==null && size<=16 && members.All(t=>t.FullName is "System.Single" or "System.Double"))return false;
        const int Max=24;
        if(raw>binary.RawLength-4*Max)return false;
        var code=binary.GetRawBinaryContent().Slice((int)raw,4*Max);
        var x=new (long Source,int Width)?[32];var v=new (long Source,int Width)?[32];
        var written=new long?[size];var baseIntact=true;var bufferIntact=true;
        // (mask, value, scale, vector register, store, pair)
        (uint Mask,uint Value,int Scale,bool Vector,bool Store,bool Pair)[] forms=[
            (0xffc00000u,0xf9400000u,8,false,false,false),(0xffc00000u,0xb9400000u,4,false,false,false),
            (0xffc00000u,0xbd400000u,4,true,false,false),(0xffc00000u,0xfd400000u,8,true,false,false),(0xffc00000u,0x3dc00000u,16,true,false,false),
            (0xffc00000u,0xa9400000u,8,false,false,true),(0xffc00000u,0x29400000u,4,false,false,true),
            (0xffc00000u,0x2d400000u,4,true,false,true),(0xffc00000u,0x6d400000u,8,true,false,true),(0xffc00000u,0xad400000u,16,true,false,true),
            (0xffc00000u,0xf9000000u,8,false,true,false),(0xffc00000u,0xb9000000u,4,false,true,false),
            (0xffc00000u,0xbd000000u,4,true,true,false),(0xffc00000u,0xfd000000u,8,true,true,false),(0xffc00000u,0x3d800000u,16,true,true,false),
            (0xffc00000u,0xa9000000u,8,false,true,true),(0xffc00000u,0x29000000u,4,false,true,true),
            (0xffc00000u,0x2d000000u,4,true,true,true),(0xffc00000u,0x6d000000u,8,true,true,true),(0xffc00000u,0xad000000u,16,true,true,true)];
        for(var k=0;k<Max;k++)
        {
            var w=BitConverter.ToUInt32(code.Slice(k*4,4));
            if(w==0xd65f03c0u)
            {
                if(lanes!=null)
                {
                    if(lanes.Length>4)return false;
                    for(var l=0;l<lanes.Length;l++)
                    {
                        var width=lanes[l].FieldType.FullName=="System.Single"?4:8;
                        if(v[l] is not {} lane || lane.Source!=offset+lanes[l].Offset || lane.Width!=width)return false;
                    }
                    return true;
                }
                if(size<=16)
                    return x[0]?.Source==offset && x[0]?.Width>=Math.Min(size,8) && (size<=8 || x[1]?.Source==offset+8 && x[1]?.Width==8);
                for(var b=0;b<size;b++)if(written[b]!=offset+b)return false;
                return true;
            }
            if((w&0xffe0ffe0u)==0xaa0003e0u)                           // MOV Xd,Xm
            {
                var rd=(int)(w&31);var rm=(int)((w>>16)&31);
                if(rd==8)bufferIntact=false;
                x[rd]=x[rm];if(rd==0)baseIntact=false;continue;
            }
            var matched=false;
            foreach(var f in forms)
            {
                if((w&f.Mask)!=f.Value)continue;
                matched=true;
                var rt=(int)(w&31);var rt2=(int)((w>>10)&31);var rn=(int)((w>>5)&31);
                long imm=f.Pair?(long)((w>>15)&0x7f):(long)((w>>10)&4095);
                if(f.Pair && imm>=64)imm-=128;
                imm*=f.Scale;
                var file=f.Vector?v:x;
                if(!f.Store)
                {
                    if(rn!=0 || !baseIntact || imm<0)return false;
                    if(!f.Vector && (rt==8 || f.Pair && rt2==8))bufferIntact=false;
                    file[rt]=(imm,f.Scale);
                    if(f.Pair)file[rt2]=(imm+f.Scale,f.Scale);
                    if(!f.Vector && (rt==0 || f.Pair && rt2==0))baseIntact=false;
                }
                else
                {
                    if(rn!=8 || !bufferIntact || lanes!=null || size<=16 || imm<0)return false;
                    foreach(var (reg,at) in f.Pair?new[]{(rt,imm),(rt2,imm+f.Scale)}:new[]{(rt,imm)})
                    {
                        if(file[reg] is not {} held || held.Width!=f.Scale || at+f.Scale>size)return false;
                        for(var b=0;b<f.Scale;b++)written[at+b]=held.Source+b;
                    }
                }
                break;
            }
            if(!matched)return false;
        }
        return false;
    }
}
