using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) clang reuses a register across a null test: x21 = GetMemberPointer(0); if (x21 == 0) goto merge; ...
// num = GetLevel() -> x21; merge: phi(x21 ...). On the edge taken because x == 0, the phi input that IS x (or an SSA
// copy of it) is the constant 0 - substituting it keeps a pointer's type out of an integer web (`num` typed
// PokemonParam, "stores I4 into a O local"). Runs in SSA form, before typing. Only a 64-bit (or width-unknown)
// compare proves the whole register zero; the zero edge may pass through one forwarding block.
public static class NullEdgePhiConstant
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var defs = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .Where(g => g.Count() == 1).ToDictionary(g => g.Key, g => g.Single());
        IOperand Root(IOperand operand)
        {
            for (var depth = 0; depth < 8 && operand is LocalVariable local && defs.TryGetValue(local, out var d)
                 && d is { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0, Operands: [_, LocalVariable copied] }; depth++)
                operand = copied;
            return operand;
        }
        var binary = method.AppContext.Binary;
        bool Narrow(IOperand operand, int depth)
        {
            if (operand is Immediate { Value: not 0 }) return true;
            if (depth > 6 || operand is not LocalVariable local || !defs.TryGetValue(local, out var d)) return false;
            if (d.NativeReadSize is >= 1 and <= 4 || d.NativeArithmeticSize == 4) return true;
            if (d is not { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, LocalVariable copied] }) return false;
            if (d.NativeAddress > 0)
            {
                try
                {
                    var bytes = binary.GetRawBinaryContent().Slice(checked((int)binary.MapVirtualAddressToRaw(d.NativeAddress)), 4);
                    var word = (uint)(bytes[0] | bytes[1] << 8 | bytes[2] << 16 | bytes[3] << 24);
                    // MOV Wd, Wm = ORR (shifted register), sf = 0: bits 31..21 = 0b0_01_01010_00_0, Rn = WZR
                    if ((word & 0xFFE0FFE0) == 0x2A0003E0) return true;
                }
                catch (System.Exception) { }
            }
            return Narrow(copied, depth + 1);
        }
        // (gap-eh verify r3) the merged value is what a method returning a bool / integer / enum returns: an integer, never
        // the pointer (IsSwapWaitPokemon: `cbz x0, ret` with x0 = GetSelectedPokeParam() returns false)
        var scalarReturn = method.ReturnType is { } returnType && (returnType.IsEnumType || returnType.FullName is "System.Boolean"
            or "System.SByte" or "System.Byte" or "System.Int16" or "System.UInt16" or "System.Char" or "System.Int32" or "System.UInt32"
            or "System.Int64" or "System.UInt64");
        bool ReturnedAsScalar(Instruction phi) => scalarReturn && phi.Destination is LocalVariable merged
            && graph.Instructions.Any(i => i is { OpCode: OpCode.Return, Operands: [LocalVariable returned] } && ReferenceEquals(returned, merged));
        var count = 0;
        foreach (var guard in graph.Blocks)
        {
            if (guard.Successors.Count != 2 || guard.Successors.Distinct().Count() != 2
                || guard.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump, Operands: [Block target, LocalVariable condition] }
                || !guard.Successors.Contains(target)) continue;
            // the flag: (not)* CheckEqual/CheckNotEqual(x, 0)
            var inverted = false; IOperand flag = condition; Instruction? test = null;
            for (var depth = 0; depth < 6 && flag is LocalVariable f && defs.TryGetValue(f, out var d); depth++)
            {
                if (d is { OpCode: OpCode.Not, Operands: [_, LocalVariable inner] }) { inverted = !inverted; flag = inner; continue; }
                if (d is { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, LocalVariable copy] }) { flag = copy; continue; }
                test = d; break;
            }
            if (test is not { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var a, var b] }
                || test.NativeComparisonSize is not (0 or 8)) continue;
            var tested = a is Immediate { Value: 0 } ? b : b is Immediate { Value: 0 } ? a : null;
            if (tested is not LocalVariable) continue;
            var zeroOnTarget = (test.OpCode == OpCode.CheckEqual) != inverted;
            var zero = zeroOnTarget ? target : guard.Successors.Single(s => !ReferenceEquals(s, target));
            // the phi block: the zero successor itself, or through one forwarding block only the guard reaches
            Block edgeFrom = guard, phiBlock = zero;
            if (!zero.Instructions.Any(i => i.OpCode == OpCode.Phi)
                && zero.Predecessors.Count == 1 && zero.Successors.Count == 1
                && zero.Instructions.All(i => i.OpCode is OpCode.Nop or OpCode.Jump))
            { edgeFrom = zero; phiBlock = zero.Successors[0]; }
            if (phiBlock.Predecessors.Count(p => ReferenceEquals(p, edgeFrom)) != 1) continue;
            var slot = 1 + phiBlock.Predecessors.IndexOf(edgeFrom);
            var root = Root(tested);
            foreach (var phi in phiBlock.Instructions.Where(i => i.OpCode == OpCode.Phi))
            {
                if (slot >= phi.Operands.Count || phi.Operands[slot] is not LocalVariable input) continue;
                if (!ReferenceEquals(Root(input), root)) continue;
                // only where the register was reused for an INTEGER: another input is provably narrow (a 32-bit register
                // copy, a load of at most 4 bytes, 32-bit arithmetic, a non-zero constant). A phi of the same object on
                // every edge (null bypass + cast success) is a cast kernel's shape and stays as it is.
                if (!phi.Operands.Skip(1).Where((_, n) => n + 1 != slot).Any(o => Narrow(o, 0)) && !ReturnedAsScalar(phi)) continue;
                phi.SetOperand(slot, new Immediate(0));
                count++;
            }
        }
        return count;
    }
}
