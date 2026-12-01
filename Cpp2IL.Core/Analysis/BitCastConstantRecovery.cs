using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) `mov w8, #0x43B40000; fmov s1, w8` puts 360f in s1 (the bits); lifted as a Move whose constant the IL then
// CONVERTED (1.1358E+09f, every float compare/modulo against it wrong). A NativeBitCast move of an integer constant (directly
// or through a local defined once by that constant) becomes the float/double literal with those bits. NaN payloads stay.
public static class BitCastConstantRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        Dictionary<LocalVariable, Instruction>? defs = null;
        var count = 0;
        foreach (var move in graph.Instructions)
        {
            if (move is not { OpCode: OpCode.Move, NativeBitCast: 4 or 8, Operands: [var target, var source] }) continue;
            long? bits = source switch
            {
                Immediate immediate => immediate.Value,
                LocalVariable local when (defs ??= graph.Instructions.Where(i => i.Destination is LocalVariable)
                        .GroupBy(i => (LocalVariable)i.Destination!).Where(g => g.Count() == 1).ToDictionary(g => g.Key, g => g.Single()))
                    .TryGetValue(local, out var d) && d is { OpCode: OpCode.Move, Operands: [_, Immediate value] } => value.Value,
                _ => null,
            };
            if (bits == null) continue;
            IOperand literal;
            if (move.NativeBitCast == 8)
            {
                var d64 = BitConverter.Int64BitsToDouble(bits.Value);
                if (double.IsNaN(d64)) continue;
                literal = new DoubleLiteral(d64);
            }
            else
            {
                var f = BitConverter.Int32BitsToSingle(unchecked((int)(uint)bits.Value));
                if (float.IsNaN(f)) continue;
                literal = new FloatLiteral(f);
            }
            move.SetOperand(1, literal);
            move.NativeBitCast = 0;
            count++;
        }
        return count;
    }
}
