using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (gap-dispatch r11) `fixed (byte* p = arr)` followed by an inlined `if (p == null)`: clang folds the pointer and its test into
// one flag-setting `adds x20, x20, #0x20; b.eq` (Accessor.Deserialize_CoreData(byte[])). Arm64ScalarTestFlags lowers ADDS as
// unsigned 64-bit arithmetic on the array REFERENCE (verify "conv.u8 of O"). When the array is a value-type-element SzArray, the
// addend is the element data offset 0x20, and only the result and its Z flag are read, the result is the plain array + 0x20 (the
// element data address FixedArrayPointerRecovery pins) and Z its test against null; the carry / sign / overflow words go.
public static class FlagSettingArrayDataAddress
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var count = 0;
        foreach (var add in graph.Instructions.ToList())
        {
            if (add is not { OpCode: OpCode.Add, Operands: [LocalVariable raw, LocalVariable left, var right] }) continue;
            var leftDefinition = Single(graph, left);
            if (leftDefinition is not { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext { FullName: "System.UInt64" }, _,
                    LocalVariable { Type: SzArrayTypeAnalysisContext { ElementType.IsValueType: true } } array] }) continue;
            Instruction? rightDefinition = null;
            if (right is LocalVariable rightLocal)
            {
                rightDefinition = Single(graph, rightLocal);
                if (rightDefinition is not { OpCode: OpCode.NumericConvert, Operands: [_, _, _, Immediate { Value: 0x20 }] }) continue;
            }
            else if (right is not Immediate { Value: 0x20 }) continue;
            if (Single(graph, raw) == null) continue;
            var resultConversions = Uses(graph, raw).ToList();
            if (resultConversions is not [{ OpCode: OpCode.NumericConvert, Operands: [LocalVariable result, _, _, _] } resultConversion]
                || Single(graph, result) == null) continue;
            // the flag temporaries: everything computed from them, except the destination copy and the Z tests
            var temps = new HashSet<LocalVariable>(ReferenceEqualityComparer.Instance) { left, raw, result };
            if (right is LocalVariable r) temps.Add(r);
            var dead = new HashSet<Instruction>(ReferenceEqualityComparer.Instance) { leftDefinition, add, resultConversion };
            if (rightDefinition != null) dead.Add(rightDefinition);
            Instruction? destinationCopy = null;
            var zeroTests = new List<Instruction>();
            var ok = true;
            for (var grew = true; grew && ok;)
            {
                grew = false;
                foreach (var use in graph.Instructions)
                {
                    if (dead.Contains(use) || ReferenceEquals(use, destinationCopy) || zeroTests.Contains(use)) continue;
                    var sources = use.Operands.Skip(use.Destination != null ? 1 : 0).ToList();
                    if (!sources.Any(o => o is LocalVariable l && temps.Contains(l))) continue;
                    // the one plain 64-bit copy of the result: the instruction's destination register
                    if (use is { OpCode: OpCode.NumericConvert, Operands: [LocalVariable, TypeAnalysisContext { FullName: "System.UInt64" }, _, LocalVariable copied] }
                        && ReferenceEquals(copied, result))
                    {
                        if (destinationCopy != null) { ok = false; break; }
                        destinationCopy = use;
                        continue;
                    }
                    if (use is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [LocalVariable, LocalVariable tested, Immediate { Value: 0 }] }
                        && ReferenceEquals(tested, result))
                    {
                        zeroTests.Add(use);
                        continue;
                    }
                    // a flag word (carry / sign / overflow): computed only from the temporaries, and itself a temporary
                    if (use.Destination is LocalVariable flagWord && !use.IsCall
                        && sources.All(o => o is Immediate or TypeAnalysisContext || o is LocalVariable l && temps.Contains(l)))
                    {
                        dead.Add(use);
                        temps.Add(flagWord);
                        grew = true;
                        continue;
                    }
                    ok = false;
                    break;
                }
            }
            if (!ok || destinationCopy is not { Operands: [LocalVariable destination, ..] } || Single(graph, destination) == null) continue;
            // every flag word the chain made must be unread outside it (the dead words read only each other)
            if (dead.Where(d => d.Destination is LocalVariable).Any(d => Uses(graph, (LocalVariable)d.Destination!).Any(u => !dead.Contains(u)
                    && !ReferenceEquals(u, destinationCopy) && !zeroTests.Contains(u)))) continue;
            var block = graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(destinationCopy));
            if (block == null || zeroTests.Any(t => !block.Instructions.Contains(t)
                    || block.Instructions.IndexOf(t) < block.Instructions.IndexOf(destinationCopy))) continue;
            destinationCopy.OpCode = OpCode.Add;
            destinationCopy.SetOperands(destination, array, new Immediate(0x20));
            destinationCopy.NativeArithmeticSize = 8;
            destination.Type = null;
            foreach (var test in zeroTests) test.SetOperand(1, destination);
            foreach (var b in graph.Blocks) b.Instructions.RemoveAll(dead.Contains);
            count++;
        }
        return count;
    }

    private static Instruction? Single(Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, LocalVariable local)
    {
        Instruction? found = null;
        foreach (var i in graph.Instructions)
            if (ReferenceEquals(i.Destination, local))
            {
                if (found != null) return null;
                found = i;
            }
        return found;
    }

    private static IEnumerable<Instruction> Uses(Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, LocalVariable local)
        => graph.Instructions.Where(i => i.Operands.Skip(i.Destination != null ? 1 : 0).Any(o => ReferenceEquals(o, local)
            || o is MemoryOperand m && (ReferenceEquals(m.Base, local) || ReferenceEquals(m.Index, local))));
}
