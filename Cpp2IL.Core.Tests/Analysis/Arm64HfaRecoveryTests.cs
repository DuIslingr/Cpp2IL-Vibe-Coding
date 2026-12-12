using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Tests.Analysis;

public class Arm64HfaRecoveryTests
{
    [Test]
    public void IncomingProjectionIsOutsideNativeLoopBackedges()
    {
        var app=TestGameLoader.LoadSimple2019Game();TestGameLoader.UseArm64Lifter(app);
        var vector=app.Assemblies.SelectMany(a=>a.Types).Single(t=>t.FullName=="UnityEngine.Vector3");
        var method=new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType,"Loop",app.SystemTypes.SystemVoidType,
            MethodAttributes.Public|MethodAttributes.Static,[vector]);
        var graph=new ISILControlFlowGraph([]);var loop=new Block{ID=2,BlockType=BlockType.OneWay};
        loop.Instructions=[new Instruction(0,OpCode.Jump,loop)];
        graph.EntryBlock.Successors=[loop];loop.Predecessors=[graph.EntryBlock,loop];loop.Successors=[loop];
        graph.Blocks.Add(loop);method.ControlFlowGraph=graph;
        Assert.That(Arm64HfaRecovery.Run(method),Is.True);
        var prologue=graph.EntryBlock.Successors.Single();
        Assert.That(prologue,Is.Not.SameAs(loop));Assert.That(prologue.Successors.Single(),Is.SameAs(loop));
        Assert.That(prologue.Predecessors,Is.EqualTo(new[]{graph.EntryBlock}));
        Assert.That(loop.Successors.Single(),Is.SameAs(loop));
        Assert.That(loop.Predecessors,Is.EqualTo(new[]{prologue,loop}));
        Assert.That(graph.EntryBlock.Instructions,Is.Empty);
    }
    [TestCase(false)]
    [TestCase(true)]
    public void ScalarFloatIsNotAnAggregate(bool useDouble)
    {
        var app=TestGameLoader.LoadSimple2019Game();
        Assert.That(Arm64HfaLayout.Fields(useDouble?app.SystemTypes.SystemDoubleType:app.SystemTypes.SystemSingleType),Is.Null);
    }

    [Test]
    public void RealVector3MetadataUsesThreeFloatingLanes()
    {
        var app=TestGameLoader.LoadSimple2019Game();
        var vector=app.Assemblies.SelectMany(a=>a.Types).Single(t=>t.FullName=="UnityEngine.Vector3");
        var fields=Arm64HfaLayout.Fields(vector);
        Assert.That(fields,Is.Not.Null);
        Assert.That(fields!.Select(f=>f.Offset),Is.EqualTo(new[]{0,4,8}));
        var owner=new InjectedTypeAnalysisContext(app.SystemTypes.SystemObjectType.DeclaringAssembly,"Test","HfaCalls",app.SystemTypes.SystemObjectType,TypeAttributes.Public);
        var target=owner.InjectMethodContext("Subtract",vector,MethodAttributes.Public|MethodAttributes.Static,[vector,vector,app.SystemTypes.SystemSingleType]);
        var resolver=new Arm64CallingConventionResolver();
        Assert.That(resolver.ReturnRegister(target).Name,Is.EqualTo("V0"));
        Assert.That(resolver.ReturnsViaHiddenBuffer(target),Is.False);
        var operands=resolver.ResolveForManaged(target);
        Assert.That(((Register)operands[0]).Name,Is.EqualTo("hfa_arg_0"));
        Assert.That(((Register)operands[1]).Name,Is.EqualTo("hfa_arg_1"));
        Assert.That(((Register)operands[2]).Name,Is.EqualTo("V6"));
        Assert.That(((Register)operands[3]).Name,Is.EqualTo("X0"));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void CallerPacksArgumentsAndProjectsEveryReturnLane(bool folded)
    {
        var app=TestGameLoader.LoadSimple2019Game();TestGameLoader.UseArm64Lifter(app);
        var vector=app.Assemblies.SelectMany(a=>a.Types).Single(t=>t.FullName=="UnityEngine.Vector3");
        var owner=new InjectedTypeAnalysisContext(app.SystemTypes.SystemObjectType.DeclaringAssembly,"Test","HfaCalls",app.SystemTypes.SystemObjectType,TypeAttributes.Public);
        var target=owner.InjectMethodContext("Subtract",vector,MethodAttributes.Public|MethodAttributes.Static,[vector,vector]);
        const ulong address=0xDEADBEEF;app.MethodsByAddress[address]=folded?[target,target]:[target];
        var caller=owner.InjectMethodContext("Caller",app.SystemTypes.SystemVoidType,MethodAttributes.Public|MethodAttributes.Static);
        var call=new Instruction(0,OpCode.Call,new Immediate((long)address),new Register(null,"V0"));
        call.AddOperands(new Arm64CallingConventionResolver().ResolveForManaged(target));
        caller.ControlFlowGraph=new([call,new(1,OpCode.Return)]);
        // (0aa0295) several methods at one address are code-folded bodies with one ABI: the call takes their RepresentativeCallee
        Assert.That(Arm64HfaRecovery.Run(caller),Is.True);
        var instructions=caller.ControlFlowGraph.Instructions;
        Assert.That(caller.ControlFlowGraph.Blocks.Where(b=>b.BlockType is BlockType.Call or BlockType.TailCall).All(b=>b.Instructions.Last().IsCall),Is.True);
        Assert.That(instructions.Count(i=>i is {OpCode:OpCode.Move,Operands:[_,DefaultStructValue]}),Is.EqualTo(2));
        Assert.That(instructions.Count(i=>i is {OpCode:OpCode.Move,Operands:[MemoryOperand,_]}),Is.EqualTo(6));
        Assert.That(instructions.Where(i=>i is {OpCode:OpCode.Move,Operands:[Register,MemoryOperand]}).Select(i=>((Register)i.Destination!).Name),Is.EqualTo(new[]{"V0","V1","V2"}));
        Assert.That(((Register)call.Destination!).Name,Does.StartWith("hfa_result_"));
    }

    [Test]
    public void CalleeProjectsIncomingVectorAndPacksReturn()
    {
        var app=TestGameLoader.LoadSimple2019Game();TestGameLoader.UseArm64Lifter(app);
        var vector=app.Assemblies.SelectMany(a=>a.Types).Single(t=>t.FullName=="UnityEngine.Vector3");
        var owner=new InjectedTypeAnalysisContext(app.SystemTypes.SystemObjectType.DeclaringAssembly,"Test","HfaCalls",app.SystemTypes.SystemObjectType,TypeAttributes.Public);
        var method=owner.InjectMethodContext("Identity",vector,MethodAttributes.Public|MethodAttributes.Static,[vector]);
        var ret=new Instruction(0,OpCode.Return,new Register(null,"V0"));method.ControlFlowGraph=new([ret]);
        Assert.That(Arm64HfaRecovery.Run(method),Is.True);
        Assert.That(method.ControlFlowGraph.EntryBlock.Instructions,Is.Empty,"synthetic Entry is not emitted to CIL");
        var prologue=method.ControlFlowGraph.EntryBlock.Successors.Single();
        Assert.That(prologue.BlockType,Is.EqualTo(BlockType.Fall));
        Assert.That(prologue.Instructions.Count,Is.EqualTo(3));
        Assert.That(prologue.Predecessors,Is.EqualTo(new[]{method.ControlFlowGraph.EntryBlock}));
        Assert.That(prologue.Successors.Single().Predecessors,Does.Contain(prologue));
        var instructions=method.ControlFlowGraph.Instructions;
        Assert.That(instructions.Count(i=>i is {OpCode:OpCode.Move,Operands:[Register,MemoryOperand]}),Is.EqualTo(3));
        Assert.That(instructions.Count(i=>i is {OpCode:OpCode.Move,Operands:[MemoryOperand,Register]}),Is.EqualTo(3));
        Assert.That(((Register)ret.Operands[0]).Name,Does.StartWith("hfa_return_"));
    }
}
