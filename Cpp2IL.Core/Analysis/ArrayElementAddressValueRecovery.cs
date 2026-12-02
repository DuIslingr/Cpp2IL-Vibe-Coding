using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) A value-type array element's ADDRESS kept as a value: `ref T Get(int i) => ref array[i]` (add x8, x8, w0, sxtw #3;
// add x0, x8, #0x20; ret), or passed on as a ref. After SSA that is `a = array + ((long)i << log2(size)); r = a + 32` with r
// typed `ref T` (a ref return, a ref argument). When r's only definition is that sum of exactly one T[] (once), one index
// scaled by exactly the element size (an integer local of at most 32 bits, widened, or a constant) and the elements offset,
// r becomes &array[i] (ldelema). The bounds check ldelema adds is the one the native code makes before the sum.
// Anything else (another element type, a partial offset, a 64-bit index, reference elements) keeps its arithmetic.
public static class ArrayElementAddressValueRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var definitions = graph.Instructions.Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.Count() == 1 ? g.Single() : null);
        var changed = 0;
        foreach (var add in graph.Instructions.ToArray())
        {
            if (add is not { OpCode: OpCode.Add, Operands: [LocalVariable { Type: ByRefTypeAnalysisContext { ElementType: { IsValueType: true } wanted } } result, _, _] }
                || definitions.GetValueOrDefault(result) == null) continue;
            var terms = new List<(IOperand Term, long Factor)>();
            long constant = 0;
            if (!Flatten(add.Operands[1], 1, terms, ref constant, definitions, 0)
                || !Flatten(add.Operands[2], 1, terms, ref constant, definitions, 0)) continue;
            var arrays = terms.Where(t => t.Term is LocalVariable { Type: SzArrayTypeAnalysisContext }).ToList();
            if (arrays is not [{ Factor: 1, Term: LocalVariable { Type: SzArrayTypeAnalysisContext arrayType } array }]
                || !TrivialConstructorRecovery.SameType(arrayType.ElementType, wanted)) continue;
            var size = wanted is GenericInstanceTypeAnalysisContext
                ? ClosedGenericValueLayout.TryGet(wanted, 8)?.Size ?? 0
                : TypeSizes.UnboxedSize(wanted, 8);
            if (size <= 0) continue;
            var rest = terms.Where(t => !ReferenceEquals(t.Term, array)).ToList();
            IOperand index;
            var delta = constant - 32;
            if (rest.Count == 0 && delta >= 0 && delta % size == 0 && delta / size <= int.MaxValue) index = new Immediate(delta / size);
            else if (rest is [{ Factor: var factor, Term: LocalVariable narrow }] && factor == size && delta == 0) index = narrow;
            else continue;
            add.OpCode = OpCode.Move;
            add.SetOperands(result, new AddressOf(new ArrayAccess(array, index)));
            add.NativeArithmeticSize = 0;
            changed++;
        }
        if (changed > 0) DeadCodeEliminator.Run(method);
        return changed;
    }

    // array + index*factor + constant through single-definition adds, shifts, constant multiplies and copies; an index is
    // an integer local of at most 32 bits reached through widening conversions (its value is the element number)
    private static bool Flatten(IOperand operand, long factor, List<(IOperand, long)> terms, ref long constant,
        Dictionary<LocalVariable, Instruction?> definitions, int depth)
    {
        if (depth > 12 || factor <= 0 || factor > int.MaxValue) return false;
        if (operand is Immediate immediate) { constant += factor * immediate.Value; return true; }
        if (operand is not LocalVariable local) return false;
        if (local.Type is SzArrayTypeAnalysisContext) { terms.Add((local, factor)); return true; }
        var definition = definitions.GetValueOrDefault(local);
        switch (definition)
        {
            case { OpCode: OpCode.Add, Operands: [_, var left, var right] }:
                return Flatten(left, factor, terms, ref constant, definitions, depth + 1)
                    && Flatten(right, factor, terms, ref constant, definitions, depth + 1);
            case { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, LocalVariable copied] }:
                return Flatten(copied, factor, terms, ref constant, definitions, depth + 1);
            case { OpCode: OpCode.ShiftLeft, Operands: [_, LocalVariable shifted, Immediate { Value: >= 0 and < 16 } shift] }:
                return Index(shifted, factor << (int)shift.Value, terms, definitions);
            case { OpCode: OpCode.Multiply, Operands: [_, LocalVariable multiplied, Immediate { Value: > 0 and < 65536 } multiplier] }:
                return Index(multiplied, factor * multiplier.Value, terms, definitions);
        }
        return Index(local, factor, terms, definitions);
    }

    private static bool Index(LocalVariable local, long factor, List<(IOperand, long)> terms, Dictionary<LocalVariable, Instruction?> definitions)
    {
        for (var depth = 0; depth < 8; depth++)
        {
            if (Narrow(local.Type)) { terms.Add((local, factor)); return true; }
            // (long)i, (ulong)b: a widening of a narrower integer is the same element number
            if (definitions.GetValueOrDefault(local) is { OpCode: OpCode.NumericConvert,
                    Operands: [_, TypeAnalysisContext { FullName: "System.Int64" or "System.UInt64" or "System.IntPtr" },
                        TypeAnalysisContext from, LocalVariable source] }
                && Narrow(from) && Narrow(source.Type) && TrivialConstructorRecovery.SameType(from, source.Type))
            { local = source; continue; }
            return false;
        }
        return false;
    }

    private static bool Narrow(TypeAnalysisContext? type) => type?.FullName is "System.Int32" or "System.UInt32" or "System.Int16"
        or "System.UInt16" or "System.Byte" or "System.SByte";
}
