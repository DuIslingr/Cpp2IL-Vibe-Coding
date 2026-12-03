using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-dispatch r11) Two arms that read `a[0]` and `b[i]` tail-merged by clang into one load: arm 1 leaves the array in x8, arm 2
// x8 = b + (i << log2(size)), and the join does `add x8, x8, #0x20; ldr x8, [x8]` (ContestViewSystem.CheckWazaDataPath_Particle:
// BallEffectData[0] for a strange ball, BallEffectData[(int)ballId] otherwise). Lifted, the one local P is the array on one path
// and array + scaled index on the other ("arithmetic on O and I4"); its reads were already taken as P[k]. When every definition
// of P is either an array of one element type (P = A, row 0) or A + (i << log2(size of that element)) with the shift defined
// once, and every other read of P is an element access P[k] with a constant k, P becomes the array alone and a new index local
// carries the row from each definition (0 or i), each access P[row + k].
public static class MergedRowArrayIndex
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var count = 0;
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        var defs = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.ToList());
        var int32 = method.AppContext.SystemTypes.SystemInt32Type;
        foreach (var (row, rowDefs) in defs)
        {
            if (row.Type is not SzArrayTypeAnalysisContext { ElementType: var element } arrayType || method.ParameterLocals.Contains(row)
                || rowDefs.Count < 2 || !rowDefs.Any(d => d.OpCode == OpCode.Add)) continue;
            var size = element.IsValueType ? TypeSizes.UnboxedSize(element.IsEnumType ? element.EnumUnderlyingType ?? element : element, 8) : 8;
            if (size is not (1 or 2 or 4 or 8 or 16)) continue;
            var log = System.Numerics.BitOperations.Log2((ulong)size);
            // each definition: (array, row index operand)
            var plan = new List<(Instruction Definition, IOperand Array, IOperand Index)>();
            foreach (var d in rowDefs)
            {
                if (d is { OpCode: OpCode.Move, NativeReadSize: 0 or 8, Operands: [_, var arraySource] }
                    && (Typed(arraySource, arrayType) != null || arraySource is FieldReference { Field.FieldType: SzArrayTypeAnalysisContext ft } && TrivialConstructorRecovery.SameType(ft, arrayType)))
                { plan.Add((d, arraySource, new Immediate(0))); continue; }
                if (d is { OpCode: OpCode.Add, Operands: [_, LocalVariable a, LocalVariable b] }
                    && (Typed(a, arrayType) is { } baseArray && Scaled(defs, b, log) is { } index1 ? (baseArray, index1)
                        : Typed(b, arrayType) is { } baseArray2 && Scaled(defs, a, log) is { } index2 ? (baseArray2, index2) : default) is ({ } array, { } index))
                { plan.Add((d, array, index)); continue; }
                plan.Clear();
                break;
            }
            if (plan.Count != rowDefs.Count) continue;
            // every other read: P[k] with a constant k (or P.Length, read natively only where P is the array: [P + 0x18])
            var reads = graph.Instructions.Where(i => !rowDefs.Contains(i) && i.Operands.Skip(i.Destination != null ? 1 : 0).Any(o => Mentions(o, row))).ToList();
            if (reads.Count == 0 || reads.Any(i => i.Operands.Skip(i.Destination != null ? 1 : 0).Any(o => Mentions(o, row) && o is not ArrayAccess { Index: Immediate } && o is not ArrayLength)
                    || i.Operands.Count > 0 && i.Destination == null && i.Operands[0] is var target && Mentions(target, row) && target is not ArrayAccess { Index: Immediate })) continue;
            var rowIndex = new LocalVariable("row_index_" + nextIndex, new Register(null, "row_index_" + nextIndex), int32);
            nextIndex++;
            method.Locals.Add(rowIndex);
            foreach (var (definition, array, index) in plan)
            {
                var block = graph.Blocks.First(bl => bl.Instructions.Contains(definition));
                if (definition.OpCode != OpCode.Move)
                {
                    definition.OpCode = OpCode.Move;
                    definition.SetOperands(row, array);
                    definition.NativeArithmeticSize = 0;
                }
                block.Instructions.Insert(block.Instructions.IndexOf(definition) + 1, new Instruction(nextIndex++, OpCode.Move, rowIndex, index));
            }
            foreach (var read in reads)
            {
                var block = graph.Blocks.First(bl => bl.Instructions.Contains(read));
                for (var k = 0; k < read.Operands.Count; k++)
                {
                    if (read.Operands[k] is not ArrayAccess { Index: Immediate { Value: var offset } } access || !ReferenceEquals(access.Array, row)) continue;
                    IOperand at = rowIndex;
                    if (offset != 0)
                    {
                        var sum = new LocalVariable("row_index_" + nextIndex, new Register(null, "row_index_" + nextIndex), int32);
                        method.Locals.Add(sum);
                        block.Instructions.Insert(block.Instructions.IndexOf(read), new Instruction(nextIndex++, OpCode.Add, sum, rowIndex, new Immediate(offset)));
                        at = sum;
                    }
                    read.SetOperand(k, new ArrayAccess(row, at));
                }
            }
            count++;
        }
        return count;
    }

    private static LocalVariable? Typed(IOperand operand, SzArrayTypeAnalysisContext arrayType)
        => operand is LocalVariable { Type: SzArrayTypeAnalysisContext t } l && TrivialConstructorRecovery.SameType(t, arrayType) ? l : null;

    // i where the operand's one definition is i << log (i an integral local or enum)
    private static LocalVariable? Scaled(Dictionary<LocalVariable, List<Instruction>> defs, LocalVariable shifted, int log)
    {
        if (!defs.TryGetValue(shifted, out var list) || list is not [{ OpCode: OpCode.ShiftLeft, Operands: [_, LocalVariable { Type: { } t } index, Immediate { Value: var amount }] }]
            || amount != log) return null;
        var scalar = t.IsEnumType ? t.EnumUnderlyingType : t;
        return scalar?.FullName is "System.Int32" or "System.UInt32" or "System.Int16" or "System.UInt16" or "System.Byte" or "System.SByte" ? index : null;
    }

    private static bool Mentions(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        ArrayAccess a => ReferenceEquals(a.Array, local) || Mentions(a.Index, local),
        ArrayLength l2 => ReferenceEquals(l2.Array, local),
        MemoryOperand m => m.Base != null && Mentions(m.Base, local) || m.Index != null && Mentions(m.Index, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Mentions(f.Parent, local),
        AddressOf a2 => Mentions(a2.Target, local),
        _ => false,
    };
}
