using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (gap-eh verify) A read or write at a constant address inside the null page (`mov w8, #0x16b; ldrb w8, [x8]`): clang folded an
// access to a field of a value it proved null (an inlined getter on a null result: GetPokeModel(0xFF).IsVisibleMigawari) into
// null + offset. Nothing is mapped below 0x1000, so the access always faults, which IL2CPP turns into NullReferenceException:
// the access becomes `throw new NullReferenceException()` and the rest of its block goes (it never runs). Only for a base
// that is a constant in the same block (one definition before the access, not rewritten between) or a constant address.
public static class NullPageAccessRecovery
{
    private const long NullPage = 0x1000;

    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } cfg || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var nre = method.AppContext.SystemTypes.SystemExceptionType?.DeclaringAssembly?.GetTypeByFullName("System.NullReferenceException");
        if (nre == null) return 0;
        var count = 0;
        foreach (var block in cfg.Blocks.ToList())
        {
            for (var at = 0; at < block.Instructions.Count; at++)
            {
                var instruction = block.Instructions[at];
                if (instruction.OpCode != OpCode.Move || instruction.Operands.Count != 2) continue;
                var slot = instruction.Operands[0] is MemoryOperand ? 0 : instruction.Operands[1] is MemoryOperand ? 1 : -1;
                if (slot < 0 || instruction.Operands[slot] is not MemoryOperand { Index: null } memory) continue;
                long? address = null;
                if (memory.Base == null) address = memory.Addend;
                // (gap-memory r13, F2) a local whose address is taken anywhere (`add x1, sp, #8` into Adapter.GetRecvData(void**)):
                // a callee may write it through that address, so its constant definition is not its value at the access
                // (BTL_CLIENT.expandServerResult read the pointer GetRecvData stored: it became an unconditional throw)
                else if (memory.Base is LocalVariable local && !AddressTaken(cfg, local))
                {
                    // the base's last write before the access in this block: a constant
                    for (var back = at - 1; back >= 0; back--)
                    {
                        if (!ReferenceEquals(block.Instructions[back].Destination, local)) continue;
                        if (block.Instructions[back] is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: var c }] }) address = c + memory.Addend;
                        break;
                    }
                }
                if (address is not (>= 0 and < NullPage)) continue;
                instruction.OpCode = OpCode.Throw;
                instruction.SetOperands(nre);
                instruction.NativeReadSize = instruction.NativeWriteSize = 0;
                block.Instructions.RemoveRange(at + 1, block.Instructions.Count - at - 1);
                foreach (var successor in block.Successors.ToList()) cfg.RemoveEdge(block, successor);
                if (cfg.ExitBlock != null) { block.Successors.Add(cfg.ExitBlock); cfg.ExitBlock.Predecessors.Add(block); }
                block.CalculateBlockType();
                count++;
                break;
            }
        }
        if (count > 0) cfg.RemoveUnreachableBlocks();
        return count;
    }

    private static bool AddressTaken(Graphs.ISILControlFlowGraph cfg, LocalVariable local)
        => cfg.Instructions.Any(i => i.Operands.Any(o => o is AddressOf { Target: LocalVariable addressed } && (ReferenceEquals(addressed, local)
            || addressed.Name == local.Name)));
}
