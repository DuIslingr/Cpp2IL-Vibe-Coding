using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (gap-e2e) A branch on a local whose only definition is a constant, through copies and Nots: after MethodInitFlagRecovery takes
// the initialized arm of an inlined init guard, the flag test clang kept as a value (`cset w8, eq` on one way in, `mov w8, wzr`
// on the other) has only the constant 0 left, and the branch on it still leads into the dead init arm (its flag store stays
// as an "Unmanaged memory store" marker: EvDataManager.CalcContactCheckPos). The condition becomes that constant, and
// ConstantBranchFolder then points the branch at the arm it always takes.
public static class ConstantConditionLocalFold
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var definitions = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.ToList());
        // (gap-e2e) a local whose address is taken is written through it (`HashSet s = null; TryGetVector(k, out s)`: &stack_-28
        // handed to the call - its one definition is not its only value), nor a frame slot at all
        var addressed = new HashSet<LocalVariable>();
        foreach (var instruction in graph.Instructions)
            foreach (var operand in instruction.Operands)
                if (operand is AddressOf { Target: LocalVariable taken }) addressed.Add(taken);
        long? Value(IOperand operand, int depth)
        {
            if (operand is Immediate immediate) return immediate.Value;
            if (depth > 8 || operand is not LocalVariable local || method.ParameterLocals.Contains(local) || addressed.Contains(local)
                || local.Register.Name?.StartsWith("stack", System.StringComparison.Ordinal) == true
                || !definitions.TryGetValue(local, out var defs) || defs.Count != 1) return null;
            return defs[0] switch
            {
                { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, var source] } when source is Immediate or LocalVariable => Value(source, depth + 1),
                { OpCode: OpCode.Not, NativeBitwiseNot: false, Operands: [_, var inner] } => Value(inner, depth + 1) is { } v ? (v == 0 ? 1 : 0) : null,
                // (gap-e2e) the flag value compared with 0 (`cbnz w8` after `mov w8, #1` on the only way left in: SetActiveForPofin)
                // (only against 0, in the compare's native width)
                { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var left, Immediate { Value: 0 }] } compare
                    when Value(left, depth + 1) is { } l => ((compare.NativeComparisonSize switch { 1 => (byte)l, 2 => (ushort)l, 4 => (uint)l, _ => l }) == 0) == (compare.OpCode == OpCode.CheckEqual) ? 1 : 0,
                _ => null,
            };
        }
        var count = 0;
        foreach (var branch in graph.Instructions)
        {
            if (branch is not { OpCode: OpCode.ConditionalJump, Operands: [_, LocalVariable condition] } || Value(condition, 0) is not { } value) continue;
            branch.SetOperand(1, new Immediate(value != 0 ? 1 : 0));
            count++;
        }
        if (count > 0) ConstantBranchFolder.Run(method, prune: true);
        return count;
    }
}
