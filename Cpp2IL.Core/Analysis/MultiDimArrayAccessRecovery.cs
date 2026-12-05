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
        // (gap-ssa) the instructions the address expression was matched through, recorded per access (see Unchanged below)
        HashSet<Instruction>? tree = null;
        Instruction? Def(IOperand o)
        {
            var d = o is LocalVariable l && defs.TryGetValue(l, out var found) ? found : null;
            if (d != null) tree?.Add(d);
            return d;
        }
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
            tree = new HashSet<Instruction>(ReferenceEqualityComparer.Instance);
            var matched = Element(ElementBase(instruction.Operands[load ? 1 : 0])!);
            var nodes = tree;
            tree = null;
            if (matched is not { } access) continue;
            if (Unchanged(method, cfg, nodes, instruction, access.Array, access.Indices) is not { } kept) continue;
            access = kept;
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

    // (gap-ssa) the array and the indices are read at the access instead of where the address arithmetic read them: only when no
    // path from such a read to the access writes the local again. After out-of-SSA coalescing an index and its increment share
    // one local (DigBoard.RandomDeposit: `madd x9, y, len, x` before `add x22, x22, #1`, the store after it) - forwarded, the
    // store hit map[y, x + 1]. A local written again in the access's own block after its reads (and before the access) is kept
    // in a copy made just before that write; anything else leaves the access unrecovered. Null = not recovered.
    private static (LocalVariable Array, List<IOperand> Indices)? Unchanged(MethodAnalysisContext method, Graphs.ISILControlFlowGraph cfg,
        HashSet<Instruction> nodes, Instruction access, LocalVariable array, List<IOperand> indices)
    {
        var homes = new Dictionary<Instruction, (Graphs.Block Block, int Index)>(ReferenceEqualityComparer.Instance);
        foreach (var block in cfg.Blocks)
            for (var n = 0; n < block.Instructions.Count; n++)
                homes.TryAdd(block.Instructions[n], (block, n));
        if (!homes.TryGetValue(access, out var at)) return null;
        // the blocks on some path to the access
        var toAccess = new HashSet<Graphs.Block>(ReferenceEqualityComparer.Instance) { at.Block };
        var back = new Stack<Graphs.Block>([at.Block]);
        while (back.Count > 0)
            foreach (var predecessor in back.Pop().Predecessors)
                if (toAccess.Add(predecessor)) back.Push(predecessor);

        var leaves = new List<IOperand>([array, ..indices]);
        var copies = new List<(int Before, LocalVariable Leaf)>();
        foreach (var leaf in leaves.OfType<LocalVariable>().Distinct())
        {
            var readers = nodes.Where(n => SsaForm.Reads(n).Any(l => ReferenceEquals(l, leaf))).ToList();
            var killed = false;
            foreach (var reader in readers)
            {
                if (!homes.TryGetValue(reader, out var from)) return null;
                // killed = a write of the leaf, then the access, without this read running again in between (a loop back to the
                // read reads the new value - that path is fine)
                var visited = new HashSet<(Graphs.Block, bool)>();
                var work = new Stack<(Graphs.Block Block, int Index, bool Written)>();
                work.Push((from.Block, from.Index + 1, false));
                while (work.Count > 0 && !killed)
                {
                    var (block, start, written) = work.Pop();
                    var ended = false;
                    for (var n = start; n < block.Instructions.Count; n++)
                    {
                        var instruction = block.Instructions[n];
                        if (ReferenceEquals(instruction, access)) { killed = written; ended = true; break; }
                        if (ReferenceEquals(instruction, reader)) { ended = true; break; }
                        if (ReferenceEquals(instruction.Destination, leaf)) written = true;
                    }
                    if (ended) continue;
                    foreach (var successor in block.Successors)
                        if (toAccess.Contains(successor) && visited.Add((successor, written)))
                            work.Push((successor, 0, written));
                }
                if (killed) break;
            }
            if (!killed) continue;
            // every read in the access's block, before the first write of the leaf that follows them, and that write before the access
            if (readers.Any(r => !ReferenceEquals(homes[r].Block, at.Block))) return null;
            var lastRead = readers.Max(r => homes[r].Index);
            var write = at.Block.Instructions.FindIndex(lastRead + 1, i => ReferenceEquals(i.Destination, leaf));
            if (write < 0 || write > at.Index || at.Block.Instructions.Take(lastRead).Skip(readers.Min(r => homes[r].Index))
                    .Any(i => ReferenceEquals(i.Destination, leaf))) return null;
            copies.Add((write, leaf));
        }
        if (copies.Count == 0) return (array, indices);
        foreach (var (before, leaf) in copies.OrderByDescending(c => c.Before))
        {
            var name = "index_before_write_" + method.Locals.Count;
            var copy = new LocalVariable(name, new Register(null, name), leaf.Type);
            method.Locals.Add(copy);
            at.Block.Instructions.Insert(before, new Instruction(-1, OpCode.Move, copy, leaf));
            if (ReferenceEquals(array, leaf)) array = copy;
            for (var k = 0; k < indices.Count; k++)
                if (ReferenceEquals(indices[k], leaf)) indices[k] = copy;
        }
        return (array, indices);
    }
}
