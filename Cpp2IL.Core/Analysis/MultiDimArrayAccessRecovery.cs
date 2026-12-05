using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-memory r20) Elements of multi-dimensional arrays (`int[,] EggPercentRate; EggPercentRate[loveLevel, exIndex]`). IL2CPP inlines
// the accessor of a rank-r array A (Il2CppArray: bounds pointer at +0x10, each Il2CppArrayBounds {length (8 bytes), lower bound}
// 16 bytes apart, data at +0x20; C# arrays are zero-based):
//
//   B = [A + 0x10]; len_k = [B + 0x10 * k]                       (the bounds checks: (uint)i_k >= len_k -> IndexOutOfRange)
//   L = (...(i_0 * len_1 + i_1) * len_2 + ...) + i_(r-1)          (multiply-adds, indices sign-extended)
//   P = A + (L << log2(size));  element = [P + 0x20]
//
// An element read becomes `A.Get(i_0, .., i_(r-1))`, a write `A.Set(i_0, .., v)` (the array type's runtime methods), and each
// bounds length load `A.GetLength(k)` (System.Array). Only whole scalar / reference elements (the access width is the element
// size); anything else stays (a marker).
public static class MultiDimArrayAccessRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } cfg || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        if (!cfg.Instructions.Any(i => i.Operands.Any(o => o is LocalVariable { Type: ArrayTypeAnalysisContext { Rank: > 1 } }))) return 0;
        var defs = cfg.Instructions.Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!).Where(g => g.Count() == 1).ToDictionary(g => g.Key, g => g.Single());
        Instruction? Def(IOperand o) => o is LocalVariable l && defs.TryGetValue(l, out var d) ? d : null;
        // through copies to the defining value
        IOperand Copy(IOperand o)
        {
            for (var n = 0; n < 8 && Def(o) is { OpCode: OpCode.Move, Operands: [_, LocalVariable source] }; n++) o = source;
            return o;
        }
        // through copies and integer widenings/narrowings (an index sign-extended for the address arithmetic)
        IOperand Strip(IOperand o)
        {
            for (var n = 0; n < 8; n++)
            {
                var d = Def(o);
                if (d is { OpCode: OpCode.Move, Operands: [_, LocalVariable source] }) { o = source; continue; }
                // integer widenings only: a float -> int conversion ((int)cellPos.y) or a narrowing is part of the index's value
                if (d is { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext to, TypeAnalysisContext from, var value] }
                    && Integer(to) && Integer(from) && TypeSizes.UnboxedSize(to, 8) >= TypeSizes.UnboxedSize(from, 8)) { o = value; continue; }
                break;
            }
            return o;
        }
        static bool Integer(TypeAnalysisContext t) => t.IsEnumType || t.FullName is "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64"
            or "System.IntPtr" or "System.UIntPtr";
        LocalVariable? ArrayOf(IOperand o) => Copy(o) is LocalVariable { Type: ArrayTypeAnalysisContext { Rank: > 1 } } a ? a : null;
        // len_k = [B + 0x10 k], B = [A + 0x10]: (A, k)
        (LocalVariable Array, int Dimension)? Length(IOperand o)
        {
            if (Def(Strip(o)) is not { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: LocalVariable bounds, Index: null, Addend: var at }] }
                || at < 0 || at % 0x10 != 0
                || Def(Copy(bounds)) is not { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: LocalVariable owner, Index: null, Addend: 0x10 }] }
                || ArrayOf(owner) is not { } array || at / 0x10 >= ((ArrayTypeAnalysisContext)array.Type!).Rank) return null;
            return (array, (int)(at / 0x10));
        }
        // the indices of dimensions 0..k of a linear index for array A
        List<IOperand>? Linear(IOperand o, LocalVariable array, int k)
        {
            if (k == 0) return [Strip(o)];
            if (Def(Strip(o)) is not { OpCode: OpCode.Add, Operands: [_, var x, var y] }) return null;
            foreach (var (product, index) in new[] { (x, y), (y, x) })
            {
                if (Def(Strip(product)) is not { OpCode: OpCode.Multiply, Operands: [_, var m1, var m2] }) continue;
                foreach (var (length, rest) in new[] { (m1, m2), (m2, m1) })
                {
                    if (Length(length) is not { } l || !ReferenceEquals(l.Array, array) && !ReferenceEquals(Copy(l.Array), Copy(array)) || l.Dimension != k) continue;
                    if (Linear(rest, array, k - 1) is { } before) { before.Add(Strip(index)); return before; }
                }
            }
            return null;
        }
        long ElementSize(TypeAnalysisContext element) => element.IsValueType ? TypeSizes.UnboxedSize(element, 8) : 8;
        // P = A + scaled(L): (A, indices)
        (LocalVariable Array, List<IOperand> Indices)? Element(IOperand address)
        {
            if (Def(address) is not { OpCode: OpCode.Add, Operands: [_, var x, var y] }) return null;
            foreach (var (basis, offset) in new[] { (x, y), (y, x) })
            {
                if (ArrayOf(basis) is not { } array) continue;
                var type = (ArrayTypeAnalysisContext)array.Type!;
                var element = type.ElementType;
                if (element is GenericParameterTypeAnalysisContext || element.IsValueType && !TypeSizes.IsScalarValueType(element)) return null;
                var size = ElementSize(element);
                IOperand linear;
                if (size == 1) linear = offset;
                else if (Def(Strip(offset)) is { OpCode: OpCode.ShiftLeft, Operands: [_, var shifted, Immediate { Value: var shift }] } && (1L << (int)shift) == size) linear = shifted;
                else if (Def(Strip(offset)) is { OpCode: OpCode.Multiply, Operands: [_, var a, var b] } && (b is Immediate { Value: var s1 } && s1 == size || a is Immediate { Value: var s2 } && s2 == size))
                    linear = b is Immediate ? a : b;
                else continue;
                if (Linear(linear, array, type.Rank - 1) is { } indices && indices.Count == type.Rank) return (array, indices);
            }
            return null;
        }
        var count = 0;
        foreach (var instruction in cfg.Instructions.ToArray())
        {
            if (instruction.OpCode != OpCode.Move || instruction.Operands.Count != 2) continue;
            // (gap-memory r23) or through the data address itself, Q = P + 0x20 (a pre-indexed `ldr w12, [x11, #0x20]!` leaves Q in
            // the base register; DigBoard.DigMap's `map[y, x]--` then stores through [Q])
            IOperand? ElementBase(IOperand o) => o is MemoryOperand { Index: null, Base: LocalVariable b } m
                ? m.Addend == 0x20 ? b : Def(b) is { OpCode: OpCode.Add, Operands: [_, LocalVariable p, Immediate { Value: var c }] } && c + m.Addend == 0x20 ? p : null
                : null;
            var load = ElementBase(instruction.Operands[1]) != null && instruction.Operands[0] is LocalVariable;
            var store = !load && ElementBase(instruction.Operands[0]) != null;
            if (!load && !store) continue;
            if (Element(ElementBase(instruction.Operands[load ? 1 : 0])!) is not { } access) continue;
            var arrayType = (ArrayTypeAnalysisContext)access.Array.Type!;
            var size = ElementSize(arrayType.ElementType);
            var width = load ? instruction.NativeReadSize : instruction.NativeWriteSize;
            if (width > 0 && width != size) continue;
            if (load)
            {
                var destination = (LocalVariable)instruction.Operands[0];
                instruction.OpCode = OpCode.Call;
                instruction.SetOperands([new MultiDimArrayMethod(arrayType, "Get"), destination, access.Array, ..access.Indices]);
                destination.Type ??= arrayType.ElementType;
            }
            else
            {
                var value = instruction.Operands[1];
                instruction.OpCode = OpCode.CallVoid;
                instruction.SetOperands([new MultiDimArrayMethod(arrayType, "Set"), access.Array, ..access.Indices, value]);
            }
            count++;
        }
        // the bounds lengths: A.GetLength(k)
        var getLength = method.AppContext.SystemTypes.SystemObjectType.DeclaringAssembly.GetTypeByFullName("System.Array")?.Methods
            .FirstOrDefault(m => m.Name == "GetLength" && !m.IsStatic && m.Parameters.Count == 1);
        if (getLength != null)
            foreach (var instruction in cfg.Instructions.ToArray())
            {
                if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable destination, MemoryOperand] } || Length(destination) is not { } length
                    || !ReferenceEquals(Strip(destination), destination)) continue;
                instruction.OpCode = OpCode.Call;
                instruction.SetOperands([getLength, destination, length.Array, new Immediate(length.Dimension)]);
                destination.Type = method.AppContext.SystemTypes.SystemInt32Type;
                count++;
            }
        if (count > 0) DeadCodeEliminator.Run(cfg);
        return count;
    }
}
