using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// After SSA destruction a null reference can feed an integral result phi.
// The synthetic copy executes before its null branch, but its value is live
// only on the null edge: EVERY other path kills it before a read/escape.
// Replace that copy's source by zero; never cast an arbitrary reference to int.
public static class NullEdgeValueRecovery
{
    static bool Integral(TypeAnalysisContext? type)=>(type?.IsEnumType==true?type.EnumUnderlyingType:type)?.FullName is
        "System.Boolean" or "System.Byte" or "System.SByte" or "System.Char" or "System.Int16" or "System.UInt16"
        or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64";

    public static int Run(MethodAnalysisContext method)
    {
        if(method.ControlFlowGraph is not {} graph)return 0;
        var defs=graph.Instructions.Where(i=>i.Destination is LocalVariable).GroupBy(i=>(LocalVariable)i.Destination!)
            .Where(g=>g.Count()==1).ToDictionary(g=>g.Key,g=>g.Single());
        var changed=0;
        // (BDSP 2026-12-02) proofs against indexes of the graph instead of whole-graph scans per null check (quadratic on
        // huge methods). The rewrite below only replaces a plain local operand by 0, which changes none of them: no
        // definition, no instruction position, no address-taken local.
        var snapshot=new GraphSnapshot(graph);
        var escaping=new HashSet<LocalVariable>(ReferenceEqualityComparer.Instance);
        foreach(var instruction in graph.Instructions)foreach(var operand in instruction.Operands)Escaping(operand,escaping);
        foreach(var guard in graph.Blocks)
        {
            if(guard.Successors.Count!=2||guard.Successors.Distinct().Count()!=2
                ||guard.Instructions.LastOrDefault() is not {OpCode:OpCode.ConditionalJump,Operands:[Block target,LocalVariable condition]}
                ||!guard.Successors.Contains(target))continue;
            var inverted=false;var seen=new HashSet<LocalVariable>();var flag=condition;Instruction? predicate=null;
            while(seen.Count<8&&seen.Add(flag)&&flag.Type?.FullName=="System.Boolean"&&defs.TryGetValue(flag,out var definition)
                &&guard.Instructions.Contains(definition))
            {
                if(definition is {OpCode:OpCode.Not,Operands:[_,LocalVariable previous]})
                {inverted=!inverted;flag=previous;continue;}
                predicate=definition;break;
            }
            if(predicate is not {OpCode:OpCode.CheckEqual or OpCode.CheckNotEqual,Operands:[_,var a,var b]})continue;
            if(predicate.NativeComparisonSize!=method.AppContext.Binary.PointerSizeBytes||predicate.NativeIntegerSourceView)continue;
            var source=a is Immediate {Value:0}?b as LocalVariable:b is Immediate {Value:0}?a as LocalVariable:null;
            if(source?.Type is not {IsValueType:false}||source.Type is ByRefTypeAnalysisContext or PointerTypeAnalysisContext or RuntimeClassTypeAnalysisContext
                ||source.Type.Type is not (LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_CLASS
                    or LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_OBJECT or LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_STRING
                    or LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_SZARRAY or LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_ARRAY
                    or LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_GENERICINST)
                ||!InlineClassTestRecovery.StableSource(method,source,guard,snapshot)
                ||escaping.Contains(source))continue;
            if(defs.TryGetValue(source,out var sourceWrite)&&!snapshot.DefinitionDominates(sourceWrite,predicate))continue;
            var nullBranch=(predicate.OpCode==OpCode.CheckEqual)!=inverted;
            var nonnull=nullBranch?guard.Successors.Single(b=>!ReferenceEquals(b,target)):target;
            // (gap-verify r6) a copy of the tested reference into a native-word / integer local made on the null edge itself (the
            // edge block entered only from the test): there the reference IS null - the copy is 0 (AkSoundEngine.PostEventOnRoom:
            // `pkg == null ? (IntPtr)0 : (IntPtr)pkg.GetHashCode()` copied x8 = pkg into the cookie register on the null edge,
            // "stores O into a I local")
            var nullEdge=nullBranch?target:nonnull==target?guard.Successors.Single(b=>!ReferenceEquals(b,target)):target;
            if(!ReferenceEquals(nullEdge,nonnull)&&nullEdge.Predecessors is [var onlyGuard]&&ReferenceEquals(onlyGuard,guard))
                foreach(var copy in nullEdge.Instructions)
                {
                    if(ReferenceEquals(copy.Destination,source)||copy.IsCall&&copy.Operands[0] is not MethodAnalysisContext)break;
                    if(copy is not {OpCode:OpCode.Move,ImplicitDefinition:null,NativeReadSize:0,NativeWriteSize:0,NativeIntegerSourceView:false,
                        Operands:[LocalVariable output,LocalVariable input]}||!ReferenceEquals(input,source)||ReferenceEquals(output,source)
                        )continue;
                    // (gap-verify r8) or a local typed by this copy whose every other write is an integral constant / value and
                    // every read takes that integral (SealIconButon.SetSealIcon: `iconImage.enabled = sealInfo != null` as w = 1 on
                    // one edge and w = x1 (null) on the other, "stores I4 into a O local")
                    var integral=Integral(output.Type)||Word(output.Type)?null:WordRetype(method,graph,output,copy,integral:true);
                    if(!Integral(output.Type)&&!Word(output.Type)&&integral==null)continue;
                    copy.SetOperand(1,new Immediate(0));changed++;
                    if(integral!=null)output.Type=integral;
                }
            for(var n=0;n<guard.Instructions.Count-1;n++)
            {
                var copy=guard.Instructions[n];
                if(copy is not {Index:-1,OpCode:OpCode.Move,ImplicitDefinition:null,NativeReadSize:0,NativeWriteSize:0,
                    NativeRegisterCopySize:0,NativeIntegerSourceView:false,Operands:[LocalVariable output,LocalVariable input]}
                    ||!ReferenceEquals(input,source)||ReferenceEquals(output,source)
                    ||copy.NativeArithmeticSize!=0||copy.NativeFloatingPointSize!=0
                    ||escaping.Contains(output))continue;
                // (gap-rejects r9) a coalesced local typed by the reference copy - x == null ? IntPtr.Zero : x.swigCPtr, whose phi took
                // x's class before the field load resolved - is a native word: every other write is one, every read takes one
                var word=Integral(output.Type)||Word(output.Type)?null:WordRetype(method,graph,output,copy);
                if(!Integral(output.Type)&&!Word(output.Type)&&word==null)continue;
                if(sourceWrite!=null&&!snapshot.DefinitionDominates(sourceWrite,copy))continue;
                var tail=guard.Instructions.Skip(n+1).ToArray();
                if(tail.Any(i=>Reads(i,output)||ReferenceEquals(i.Destination,output)))continue;
                if(!DeadUntilKilled(nonnull,output,new HashSet<Block>(),new Dictionary<Block,bool>()))continue;
                copy.SetOperand(1,new Immediate(0));changed++;
                if(word!=null)output.Type=word;
            }
        }
        return changed;
    }
    static bool Word(TypeAnalysisContext? type)=>type?.FullName is "System.IntPtr" or "System.UIntPtr";
    // (gap-rejects r9) the native-word type W of a reference-typed local all of whose other writes are W values and whose every
    // read is a plain W operand (a W call argument / return / copy into a W or untyped local / zero compare) - null otherwise.
    // Never when the local is dereferenced or passed where a reference is wanted: then the class type is the real one.
    // (gap-verify r8) integral: the same for one integral type (bool / integer / enum underlying); integer constants fit any
    static TypeAnalysisContext? WordRetype(MethodAnalysisContext method,ISILControlFlowGraph graph,LocalVariable output,Instruction nullCopy,bool integral=false)
    {
        if(output.Type is not {IsValueType:false}||output.Type is ByRefTypeAnalysisContext or PointerTypeAnalysisContext
            or RuntimeClassTypeAnalysisContext or GenericParameterTypeAnalysisContext||output.IsThis||output.ParameterIndex>=0||output.IsReturnBuffer)return null;
        TypeAnalysisContext? word=null;
        bool Accept(TypeAnalysisContext? type)
        {
            if(integral&&type?.IsEnumType==true)type=type.EnumUnderlyingType;
            if(integral?!Integral(type):!Word(type))return false;
            if(word==null){word=type;return true;}return ReferenceEquals(word,type)||word!.FullName==type!.FullName;
        }
        foreach(var instruction in graph.Instructions)
        {
            if(ReferenceEquals(instruction,nullCopy))continue;
            if(ReferenceEquals(instruction.Destination,output))
            {
                var produced=instruction switch
                {
                    {OpCode:OpCode.Move,NativeReadSize:0 or 8,Operands:[_,FieldReference {Field.IsStatic:false} field]}=>field.Field.FieldType,
                    {OpCode:OpCode.Move,NativeReadSize:0,Operands:[_,LocalVariable {Type:var t}]}=>t,
                    {OpCode:OpCode.Move,NativeReadSize:0,Operands:[_,Immediate]} when integral=>null,
                    {OpCode:OpCode.Call,Operands:[MethodAnalysisContext callee,..]}=>callee.ReturnType,
                    _=>null
                };
                if(!(integral&&instruction is {OpCode:OpCode.Move,Operands:[_,Immediate]})&&!Accept(produced))return null;
                if(instruction.Operands.Skip(1).Any(o=>Contains(o,output)))return null;
                continue;
            }
            for(var n=0;n<instruction.Operands.Count;n++)
            {
                var operand=instruction.Operands[n];
                if(!Contains(operand,output))continue;
                if(operand is not LocalVariable)return null;
                switch(instruction)
                {
                    case {OpCode:OpCode.Call or OpCode.CallVoid,Operands:[MethodAnalysisContext callee,..]}:
                        var first=(instruction.OpCode==OpCode.CallVoid?1:2)+(callee.IsStatic?0:1);
                        if(n<first||n-first>=callee.Parameters.Count||!Accept(callee.Parameters[n-first].ParameterType))return null;
                        break;
                    case {OpCode:OpCode.Return}:
                        if(!Accept(method.ReturnType))return null;break;
                    case {OpCode:OpCode.Move,Operands:[LocalVariable target,_]} when n==1&&(integral?Integral(target.Type):Word(target.Type)):
                        if(!Accept(target.Type))return null;break;
                    case {OpCode:OpCode.CheckEqual or OpCode.CheckNotEqual,Operands:[_,var a,var b]} when n>0&&(a is Immediate {Value:0}||b is Immediate {Value:0}):
                        break;
                    default:return null;
                }
            }
        }
        return word;
    }
    static bool DeadUntilKilled(Block block,LocalVariable local,HashSet<Block> visiting,Dictionary<Block,bool> memo)
    {
        if(memo.TryGetValue(block,out var result))return result;
        if(!visiting.Add(block))return false;
        foreach(var instruction in block.Instructions)
        {
            if(instruction.OpCode is OpCode.Phi or OpCode.IndirectCall or OpCode.IndirectJump
                ||instruction.IsCall&&instruction.Operands[0]is not MethodAnalysisContext
                ||Reads(instruction,local))return false;
            if(ReferenceEquals(instruction.Destination,local))
            {visiting.Remove(block);memo[block]=true;return true;}
        }
        result=block.Successors.All(next=>DeadUntilKilled(next,local,visiting,memo));
        visiting.Remove(block);memo[block]=result;return result;
    }
    static bool Reads(Instruction instruction,LocalVariable local)
    {
        var destinationIndex=instruction.OpCode==OpCode.Call?1:0;
        for(var n=0;n<instruction.Operands.Count;n++)
        {
            var operand=instruction.Operands[n];
            if(n==destinationIndex&&operand is LocalVariable&&ReferenceEquals(operand,instruction.Destination))continue;
            if(Contains(operand,local))return true;
        }
        return false;
    }
    static bool Contains(IOperand o,LocalVariable l)=>o switch {
        LocalVariable v=>ReferenceEquals(v,l),MemoryOperand m=>(m.Base!=null&&Contains(m.Base,l))||(m.Index!=null&&Contains(m.Index,l)),
        FieldReference f=>ReferenceEquals(f.Local,l)||f.Parent!=null&&Contains(f.Parent,l),AddressOf a=>Contains(a.Target,l),
        ArrayAccess a=>ReferenceEquals(a.Array,l)||Contains(a.Index,l),ArrayLength a=>ReferenceEquals(a.Array,l),_=>false};
    // every local l with AddressEscapes(o,l)
    static void Escaping(IOperand? o,HashSet<LocalVariable> into)
    {
        switch(o)
        {
            case AddressOf a:Contained(a.Target,into);break;
            case MemoryOperand m:Escaping(m.Base,into);Escaping(m.Index,into);break;
            case FieldReference f:Escaping(f.Parent,into);break;
            case ArrayAccess a:Escaping(a.Index,into);break;
        }
    }
    // every local l with Contains(o,l)
    static void Contained(IOperand? o,HashSet<LocalVariable> into)
    {
        switch(o)
        {
            case LocalVariable v:into.Add(v);break;
            case MemoryOperand m:Contained(m.Base,into);Contained(m.Index,into);break;
            case FieldReference f:if(f.Local is {} fl)into.Add(fl);Contained(f.Parent,into);break;
            case AddressOf a:Contained(a.Target,into);break;
            case ArrayAccess a:if(a.Array is LocalVariable av)into.Add(av);Contained(a.Index,into);break;
            case ArrayLength a:if(a.Array is LocalVariable lv)into.Add(lv);break;
        }
    }
    static bool AddressEscapes(IOperand o,LocalVariable l)=>o switch {
        AddressOf a=>Contains(a.Target,l),MemoryOperand m=>(m.Base!=null&&AddressEscapes(m.Base,l))||(m.Index!=null&&AddressEscapes(m.Index,l)),
        FieldReference f=>f.Parent!=null&&AddressEscapes(f.Parent,l),ArrayAccess a=>AddressEscapes(a.Index,l),_=>false};
}
