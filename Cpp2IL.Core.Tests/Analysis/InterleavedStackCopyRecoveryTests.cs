using System.Linq;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Tests.Analysis;

public class InterleavedStackCopyRecoveryTests
{
    private static Register R(string name)=>new(null,name);
    internal static Instruction[] Copy()=>[
        new(0,OpCode.Move,R("X8"),R("stack_-A8")){NativeReadSize=8},
        new(1,OpCode.Move,R("V0"),R("stack_-B8")){NativeReadSize=16},
        new(2,OpCode.Move,R("stack_-70"),R("X8")){NativeWriteSize=8},
        new(3,OpCode.Move,R("stack_-80"),R("V0")){NativeWriteSize=16},
        new(4,OpCode.Move,R("V0"),R("stack_-C8")){NativeReadSize=16},
        new(5,OpCode.Move,R("stack_-90"),R("V0")){NativeWriteSize=16},
        new(6,OpCode.Return)];

    [Test]
    public void FullDisjointCopyAllowsLaterSourceLoadsWithoutChangingTheirValues()
    {
        var instructions=Copy();var graph=new ISILControlFlowGraph(instructions.ToList());
        var block=graph.Blocks.Single(b=>b.Instructions.Contains(instructions[0]));
        var loads=instructions.Take(2).Select(i=>(i.ToString(),i.NativeReadSize)).ToArray();
        Assert.That(WholeStackValueCopyRecovery.Recover(graph,block,0,R("stack_-C8"),40),Is.True);
        WholeStackValueCopyRecoveryTests.AssertOneLogicalCopy(instructions,"stack_-90","stack_-C8","stack_-90","stack_-80","stack_-70");
        // the loads before the copy keep their values (b960f71: the completing store is the copy, the other pieces are gone)
        Assert.That(instructions.Take(2).Select(i=>(i.ToString(),i.NativeReadSize)),Is.EqualTo(loads));
    }

    [TestCase("destination-observer")]
    [TestCase("unknown-read")]
    [TestCase("call")]
    [TestCase("source-write")]
    public void PartialDestinationObserversOrUnprovedEffectsRemainUnchanged(string shape)
    {
        var instructions=Copy().ToList();
        var extra=shape switch {
            "destination-observer"=>new Instruction(7,OpCode.Move,R("X22"),R("stack_-88")){NativeReadSize=8},
            "unknown-read"=>new Instruction(7,OpCode.Move,R("X22"),new MemoryOperand(R("X4"))){NativeReadSize=8},
            "call"=>new Instruction(7,OpCode.CallVoid,new Immediate(0x1234)),
            _=>new Instruction(7,OpCode.Move,R("stack_-C8"),R("X0")){NativeWriteSize=8}};
        instructions.Insert(4,extra);
        var before=instructions.Select(i=>(i.ToString(),i.NativeReadSize,i.NativeWriteSize)).ToArray();
        var graph=new ISILControlFlowGraph(instructions);
        var block=graph.Blocks.Single(b=>b.Instructions.Contains(instructions[0]));
        Assert.That(WholeStackValueCopyRecovery.Recover(graph,block,0,R("stack_-C8"),40),Is.False);
        Assert.That(instructions.Select(i=>(i.ToString(),i.NativeReadSize,i.NativeWriteSize)),Is.EqualTo(before));
    }

    // (b960f71) a read at an absolute address (no base register: a GOT or metadata cell) can never be the frame being built, so it
    // interleaves with the partial stores whether or not the caller approved the cell ("unapproved-global" left the refusals
    // above); only reads through a register base, which may alias the destination, refuse
    [TestCase(true)]
    [TestCase(false)]
    public void AbsoluteAddressReadsCanInterleaveAfterPartialStores(bool approved)
    {
        var instructions=Copy().ToList();
        var metadata=new Instruction(7,OpCode.Move,R("X22"),new MemoryOperand(addend:0x1234)){NativeReadSize=8};
        instructions.Insert(5,metadata);
        var before=instructions.Select(i=>(i.ToString(),i.NativeReadSize,i.NativeWriteSize)).ToArray();
        var graph=new ISILControlFlowGraph(instructions);
        var block=graph.Blocks.Single(b=>b.Instructions.Contains(instructions[0]));
        Assert.That(WholeStackValueCopyRecovery.Recover(graph,block,0,R("stack_-C8"),40,
            slot=>approved&&slot==0x1234),Is.True);
        Assert.That(metadata.OpCode,Is.EqualTo(OpCode.Move));
        Assert.That(metadata.NativeReadSize,Is.EqualTo(8));
        Assert.That(metadata.ToString(),Is.EqualTo(before[5].Item1));
    }
}
