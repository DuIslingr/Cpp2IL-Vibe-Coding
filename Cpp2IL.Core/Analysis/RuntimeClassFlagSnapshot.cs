using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Analysis;

// Recognition only: do not globally replace or move a load. A retained byte
// snapshot can identify the same runtime flag as the older inlined pattern.
internal static class RuntimeClassFlagSnapshot
{
    public static MemoryOperand? Resolve(ISILControlFlowGraph cfg,Block guard,Instruction consumer,IOperand operand)
    {
        if(operand is MemoryOperand direct)return direct;
        if(operand is not LocalVariable snapshot)return null;
        var definitions=cfg.Instructions.Where(i=>ReferenceEquals(i.Destination,snapshot)).ToArray();
        if(definitions.Length!=1 || definitions[0] is not
            {OpCode:OpCode.Move,Operands:[_,MemoryOperand memory],NativeReadSize:1 or 2} load)return null;
        if(guard.Instructions.Contains(load))
            return guard.Instructions.IndexOf(load)<guard.Instructions.IndexOf(consumer)?memory:null;
        // (BDSP 2026-11-30) the snapshot taken in the guard's only predecessor (ldrh [klass+0x12E] once, then tbz #9 and tbnz #0
        // on it in separate blocks): still the same flag if nothing with an effect runs between the load and this test
        if(guard.Predecessors is not [var previous] || previous.Successors is not [_] || !previous.Instructions.Contains(load))return null;
        var between=previous.Instructions.Skip(previous.Instructions.IndexOf(load)+1)
            .Concat(guard.Instructions.Take(guard.Instructions.IndexOf(consumer)));
        return between.All(i=>i.OpCode is OpCode.Nop or OpCode.Jump or OpCode.Move or OpCode.And or OpCode.CheckEqual
            or OpCode.CheckNotEqual or OpCode.Not && i.Destination is null or LocalVariable)?memory:null;
    }
}
