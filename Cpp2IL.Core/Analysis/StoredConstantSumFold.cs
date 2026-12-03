using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (gap-dispatch r11) clang builds a run of packed table elements from one constant and small steps (`mov x9, #0x200000001;
// str x9, [x0, #0x20]; add x10, x9, #2; str x10, [x0, #0x30]` - Section_Cheer / CalcTool .cctor element initializers). Copy
// propagation leaves the step as Add v, <constant>, <constant> after the constant folder ran, so the store's value is a local
// the constant-store passes do not see as a constant ("Unmanaged memory store"). A stored local whose one definition is such a
// sum (or difference) of two immediates, in the native width of the arithmetic, is that constant at the store.
public static class StoredConstantSumFold
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var count = 0;
        foreach (var store in graph.Instructions)
        {
            if (store is not { OpCode: OpCode.Move, Operands: [MemoryOperand, LocalVariable value] }) continue;
            Instruction? definition = null;
            var single = true;
            foreach (var i in graph.Instructions)
                if (ReferenceEquals(i.Destination, value))
                {
                    if (definition != null) { single = false; break; }
                    definition = i;
                }
            if (!single || definition is not { OpCode: OpCode.Add or OpCode.Subtract, NativeFloatingPointSize: 0,
                    Operands: [_, Immediate { Value: var a }, Immediate { Value: var b }] }) continue;
            var width = definition.NativeArithmeticSize;
            if (width is not (4 or 8) || store.NativeWriteSize is not (0 or 4 or 8)) continue;
            var sum = definition.OpCode == OpCode.Add ? unchecked(a + b) : unchecked(a - b);
            if (width == 4) sum = (long)(uint)sum;
            store.SetOperand(1, new Immediate(sum));
            count++;
        }
        return count;
    }
}
