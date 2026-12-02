using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (gap-calls r3) `add x0, sp, #8; ... str d0, [x0]` (modf's whole part written through its out pointer): a store through a
// register that holds the address of a recovered stack slot, earlier in the same block and not rewritten since, IS a store
// to that slot. Pre-SSA it must be written as one, or SSA keeps the slot's older value for the later direct read
// (`ldr d0, [sp, #8]`). Only an 8-byte store at offset 0 that a lowered call emitted (NativeImportRecovery's modf).
public static class StackAddressStoreRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        // only stores that are part of a lowered call (the same native address as a call): a native store through such a
        // register may write part of an aggregate slot, which AddressedStackFieldStoreRecovery's layout proofs own
        var loweredCalls = graph.Instructions.Where(i => i.IsCall && i.NativeAddress != 0).Select(i => i.NativeAddress).ToHashSet();
        var count = 0;
        foreach (var block in graph.Blocks)
        for (var index = 0; index < block.Instructions.Count; index++)
        {
            var store = block.Instructions[index];
            if (store is not { OpCode: OpCode.Move, NativeWriteSize: 8, Operands: [MemoryOperand { Base: Register pointer, Index: null, Addend: 0, Scale: 0 }, var value] }
                || value is MemoryOperand || !loweredCalls.Contains(store.NativeAddress)) continue;
            // back through this block, then single-predecessor blocks (a lowered call ends its block)
            var current = block;
            var position = index;
            var done = false;
            for (var hops = 0; hops < 4 && !done; hops++)
            {
                for (var back = position - 1; back >= 0; back--)
                {
                    var earlier = current.Instructions[back];
                    if (earlier.Destination is Register written && written.Name == pointer.Name)
                    {
                        if (earlier is { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: Register slot }] } && slot.Name.StartsWith("stack_"))
                        {
                            store.SetOperands(slot, value);
                            count++;
                        }
                        done = true;
                        break;
                    }
                    // a call may clobber the pointer register; stop there - unless it is part of the same lowered native
                    // instruction (modf: whole = Math.Truncate(x) at the BL itself, before the store)
                    if (earlier.IsCall && earlier.NativeAddress != store.NativeAddress) { done = true; break; }
                }
                if (done || current.Predecessors is not [var single] || single.Successors.Count != 1) break;
                current = single;
                position = current.Instructions.Count;
            }
        }
        return count;
    }
}
