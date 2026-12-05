using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (gap-battleui r4) the IL fuses an allocation with its constructor call into one newobj at the call, so the allocation's local holds
// nothing until then; a copy of it made between the two (BoxNamePlate.Setup: `x23 = x0` in each csel arm between `new UnityAction`
// and its .ctor, read by SetFormattedText after it) reads an unassigned local. A local whose every definition is a copy of that
// allocation (defined once) is the allocation itself: its reads read the allocation, the copies go.
public static class PreConstructionCopyForwarding
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var count = 0;
        foreach (var block in graph.Blocks.ToArray())
            foreach (var allocation in block.Instructions.ToArray())
            {
                if (allocation is not { OpCode: OpCode.Newobj, Operands: [LocalVariable created, ..] }
                    || IlGenerator.FindConstructorCall(method, allocation) is not { } constructor
                    || graph.Instructions.Any(i => !ReferenceEquals(i, allocation) && ReferenceEquals(i.Destination, created))) continue;
                foreach (var copy in CopiesBefore(block, allocation, constructor, created))
                {
                    var definitions = graph.Blocks.SelectMany(b => b.Instructions.Select(i => (Block: b, Instruction: i)))
                        .Where(p => ReferenceEquals(p.Instruction.Destination, copy)).ToList();
                    if (definitions.Count == 0 || definitions.Any(d => d.Instruction is not { OpCode: OpCode.Move, Operands: [_, LocalVariable from] } || !ReferenceEquals(from, created))
                        || copy.ParameterIndex >= 0 || copy.IsThis || copy.IsReturn || copy.IsReturnBuffer) continue;
                    foreach (var (b, i) in definitions) b.Instructions.Remove(i);
                    foreach (var i in graph.Blocks.SelectMany(b => b.Instructions))
                        for (var k = i.Destination != null ? 1 : 0; k < i.Operands.Count; k++)
                            if (Substitute(i.Operands[k], copy, created) is { } replaced) i.SetOperand(k, replaced);
                    // (a destination that is a field of / address through the copy: the operand at 0 is read as well)
                    foreach (var i in graph.Blocks.SelectMany(b => b.Instructions))
                        if (i.Destination is not LocalVariable && i.Operands.Count > 0 && Substitute(i.Operands[0], copy, created) is { } replaced) i.SetOperand(0, replaced);
                    count++;
                }
            }
        return count;
    }

    // the copies `L = created` on the paths from the allocation up to its constructor call
    private static List<LocalVariable> CopiesBefore(Block origin, Instruction allocation, Instruction constructor, LocalVariable created)
    {
        var copies = new List<LocalVariable>();
        var visited = new HashSet<Block>();
        var pending = new Queue<(Block Block, int Start)>();
        pending.Enqueue((origin, origin.Instructions.IndexOf(allocation) + 1));
        while (pending.TryDequeue(out var item))
        {
            var (block, start) = item;
            if (start == 0 && !visited.Add(block)) continue;
            var stopped = false;
            for (var n = start; n < block.Instructions.Count; n++)
            {
                var i = block.Instructions[n];
                if (ReferenceEquals(i, constructor) || ReferenceEquals(i, allocation)) { stopped = true; break; }
                if (i is { OpCode: OpCode.Move, Operands: [LocalVariable to, LocalVariable from] } && ReferenceEquals(from, created) && !copies.Contains(to)) copies.Add(to);
            }
            if (!stopped) foreach (var s in block.Successors) pending.Enqueue((s, 0));
        }
        return copies;
    }

    // the operand with `from` replaced by `to` (new operand objects), or null when it does not mention `from`
    private static IOperand? Substitute(IOperand operand, LocalVariable from, LocalVariable to)
    {
        switch (operand)
        {
            case LocalVariable local:
                return ReferenceEquals(local, from) ? to : null;
            case MemoryOperand memory:
            {
                var b = memory.Base is { } mb ? Substitute(mb, from, to) : null;
                var x = memory.Index is { } mi ? Substitute(mi, from, to) : null;
                return b == null && x == null ? null : new MemoryOperand(b ?? memory.Base, x ?? memory.Index, memory.Addend, memory.Scale);
            }
            case FieldReference field:
            {
                var parent = field.Parent is { } p ? Substitute(p, from, to) as FieldReference : null;
                if (!ReferenceEquals(field.Local, from) && parent == null) return null;
                return new FieldReference(field.Field, ReferenceEquals(field.Local, from) ? to : field.Local, field.Offset) { Parent = parent ?? field.Parent };
            }
            case AddressOf address:
                return Substitute(address.Target, from, to) is { } target ? new AddressOf(target) : null;
            case ArrayAccess access:
            {
                var index = Substitute(access.Index, from, to);
                if (!ReferenceEquals(access.Array, from) && index == null) return null;
                return new ArrayAccess(ReferenceEquals(access.Array, from) ? to : access.Array, index ?? access.Index);
            }
            default:
                return null;
        }
    }
}
