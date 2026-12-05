using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (gap-dispatch r11) clang builds a run of packed table elements from one constant and small steps (`mov x9, #0x200000001;
// str x9, [x0, #0x20]; add x10, x9, #2; str x10, [x0, #0x30]` - Section_Cheer / CalcTool .cctor element initializers). Copy
// propagation leaves the step as Add v, <constant>, <constant> after the constant folder ran, so the store's value is a local
// the constant-store passes do not see as a constant ("Unmanaged memory store"). A stored local whose one definition is such a
// sum (or difference) of two immediates, in the native width of the arithmetic, is that constant at the store.
// (gap-battlelogic r2) ... and through a short chain of single-definition integer steps over immediates, into a narrower store too:
// GShockEffectParam..cctor's 3-byte IsNeedSummarizeTableElem rows from w9 = 0x10009: `add w10, w9, #1; strh w10, [x1, #0x3e];
// lsr w10, w10, #16; strb w10, [x1, #0x40]` (effect / boss flag as one halfword, the player flag as the byte above). Each step
// is evaluated in its native width (a 32-bit add wraps and clears the upper half; shifts by an immediate; and / or; integer
// conversions keep the target's bits): the store gets the constant, its own width picks the bytes as it did natively.
public static class StoredConstantSumFold
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var count = 0;
        Dictionary<LocalVariable, Instruction?>? definitions = null;
        foreach (var store in graph.Instructions)
        {
            if (store is not { OpCode: OpCode.Move, Operands: [MemoryOperand, LocalVariable value] }) continue;
            if (store.NativeWriteSize is not (0 or 1 or 2 or 4 or 8)) continue;
            if (definitions == null)
            {
                definitions = new Dictionary<LocalVariable, Instruction?>(ReferenceEqualityComparer.Instance);
                foreach (var i in graph.Instructions)
                    if (i.Destination is LocalVariable d) definitions[d] = definitions.ContainsKey(d) ? null : i;
            }
            if (!definitions.TryGetValue(value, out var definition) || definition == null) continue;
            // the original rule: <immediate> +/- <immediate> into a 0/4/8-byte store
            if (definition is { OpCode: OpCode.Add or OpCode.Subtract, NativeFloatingPointSize: 0,
                    Operands: [_, Immediate { Value: var a }, Immediate { Value: var b }] }
                && definition.NativeArithmeticSize is 4 or 8 && store.NativeWriteSize is 0 or 4 or 8)
            {
                var sum = definition.OpCode == OpCode.Add ? unchecked(a + b) : unchecked(a - b);
                if (definition.NativeArithmeticSize == 4) sum = (long)(uint)sum;
                store.SetOperand(1, new Immediate(sum));
                count++;
                continue;
            }
            // the chain: only into a byte / halfword store (the wider ones keep the original rule's exact shape)
            if (store.NativeWriteSize is not (1 or 2)) continue;
            if (Evaluate(value, definitions, 0, out var constant, out var steps) && steps > 0)
            {
                store.SetOperand(1, new Immediate(constant));
                count++;
            }
        }
        return count;
    }

    private static bool Evaluate(IOperand operand, Dictionary<LocalVariable, Instruction?> definitions, int depth, out long value, out int steps)
    {
        value = 0; steps = 0;
        if (operand is Immediate immediate) { value = immediate.Value; return true; }
        if (depth > 6 || operand is not LocalVariable local || !definitions.TryGetValue(local, out var d) || d == null
            || d.NativeFloatingPointSize != 0) return false;
        int inner;
        switch (d)
        {
            case { OpCode: OpCode.Move, Operands: [_, var source] }:
                if (!Evaluate(source, definitions, depth + 1, out value, out inner)) return false;
                steps = inner; return true;
            case { OpCode: OpCode.Add or OpCode.Subtract or OpCode.And or OpCode.Or or OpCode.Xor, Operands: [_, var left, var right] }:
            {
                if (!Evaluate(left, definitions, depth + 1, out var l, out var sl) || !Evaluate(right, definitions, depth + 1, out var r, out var sr)) return false;
                if (d.NativeArithmeticSize is not (4 or 8)) return false;
                value = d.OpCode switch
                {
                    OpCode.Add => unchecked(l + r), OpCode.Subtract => unchecked(l - r),
                    OpCode.And => l & r, OpCode.Or => l | r, _ => l ^ r,
                };
                if (d.NativeArithmeticSize == 4) value = (long)(uint)value;
                steps = sl + sr + 1; return true;
            }
            case { OpCode: OpCode.ShiftRightUnsigned or OpCode.ShiftLeft, Operands: [_, var shifted, Immediate { Value: >= 0 and < 64 } by] }:
            {
                if (!Evaluate(shifted, definitions, depth + 1, out var v, out inner)) return false;
                var width = d.NativeArithmeticSize is 4 or 8 ? d.NativeArithmeticSize
                    : local.Type?.FullName is "System.UInt32" or "System.Int32" ? 4 : local.Type?.FullName is "System.UInt64" or "System.Int64" ? 8 : 0;
                if (width == 0 || width == 4 && by.Value >= 32) return false;
                if (width == 4) v = (long)(uint)v;
                value = d.OpCode == OpCode.ShiftLeft ? unchecked(v << (int)by.Value) : (long)((ulong)v >> (int)by.Value);
                if (width == 4) value = (long)(uint)value;
                steps = inner + 1; return true;
            }
            case { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext to, TypeAnalysisContext, var converted] }:
            {
                if (!Evaluate(converted, definitions, depth + 1, out var v, out inner)) return false;
                switch (to.FullName)
                {
                    case "System.UInt64": case "System.Int64": value = v; break;
                    case "System.UInt32": value = (long)(uint)v; break;
                    case "System.Int32": value = (int)v; break;
                    case "System.UInt16": value = (ushort)v; break;
                    case "System.Byte": value = (byte)v; break;
                    default: return false;
                }
                steps = inner; return true;
            }
            default: return false;
        }
    }
}
