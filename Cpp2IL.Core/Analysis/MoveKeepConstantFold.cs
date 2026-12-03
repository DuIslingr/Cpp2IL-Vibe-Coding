using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork, gap-memory r9) `mov x8, #1; movk x8, #0xa, lsl #32` is one 64-bit constant, lifted as Move 1, And keep-mask, Or
// inserted. Code that models stack bytes (the by-value argument copy of NexAssets FunctionInfo: type|limit packed into one
// `str x8, [sp]`) saw a computed register, not the constant 0xA_00000001, and could not explain the fields' bytes - the second
// and later Dictionary.Add calls lost their name / time stores. Before stack analysis: a Move of an immediate followed in its
// block by the MOVK pair(s) on the same register (nothing else touching the register in between) becomes one Move of the
// evaluated constant (truncated to 32 bits for a W-form MOVK); the pairs become Nops.
public static class MoveKeepConstantFold
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var changed = 0;
        foreach (var block in graph.Blocks)
            for (var index = 0; index < block.Instructions.Count; index++)
            {
                if (block.Instructions[index] is not { OpCode: OpCode.Move, Operands: [Register target, Immediate start] } move) continue;
                var value = start.UnsignedValue;
                var folded = false;
                for (var k = index + 1; k + 1 < block.Instructions.Count; k++)
                {
                    var keep = block.Instructions[k];
                    if (keep.OpCode == OpCode.Nop) continue;
                    if (keep is { OpCode: OpCode.And, Operands: [Register d1, Register s1, Immediate mask] } && d1 == target && s1 == target
                        && block.Instructions[k + 1] is { OpCode: OpCode.Or, Operands: [Register d2, Register s2, Immediate inserted] } insert
                        && d2 == target && s2 == target && insert.NativeAddress == keep.NativeAddress && keep.NativeAddress != 0
                        && keep.NativeArithmeticSize is 4 or 8 && insert.NativeArithmeticSize == keep.NativeArithmeticSize)
                    {
                        value = (value & mask.UnsignedValue) | inserted.UnsignedValue;
                        if (keep.NativeArithmeticSize == 4) value &= 0xFFFFFFFF;
                        keep.OpCode = OpCode.Nop; keep.SetOperands();
                        insert.OpCode = OpCode.Nop; insert.SetOperands();
                        folded = true;
                        k++;
                        continue;
                    }
                    // anything else touching the register ends the run
                    if (keep.IsCall || keep.Operands.Any(o => Mentions(o, target))) break;
                }
                if (!folded) continue;
                move.SetOperands(target, new Immediate(unchecked((long)value)));
                changed++;
            }
        return changed;
    }

    private static bool Mentions(IOperand operand, Register register) => operand switch
    {
        Register r => r.Name == register.Name,
        MemoryOperand m => m.Base is Register b && b.Name == register.Name || m.Index is Register i && i.Name == register.Name,
        AddressOf a => Mentions(a.Target, register),
        _ => false
    };
}
