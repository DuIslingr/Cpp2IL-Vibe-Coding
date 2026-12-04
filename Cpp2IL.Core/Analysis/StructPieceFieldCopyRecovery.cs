using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-memory r14, the StackRegionHeapStoreCopy redo with the field-type check) A struct local copied into a field of the same
// struct type in raw pieces, one of which crosses into padding: `messageParam.wndAnchorPos = (Vector2?)v` is
// Nullable<Vector2>..ctor(&tmp, v); ldr x8, [tmp]; ldr w9, [tmp, #8]; str x8, [p, #0x30]; str w9, [p, #0x38] - the 8-byte piece
// is tmp.value, the 4-byte one has_value plus three padding bytes, an "Unmanaged memory" load and store. A piece is a load of w
// bytes at k inside a struct local S of type T (by value or ref) into a local r whose ONE definition it is and whose ONE use is a
// store of w bytes into [O + d], where O's field at d - k is exactly of type T (the field-type proof the old patch lacked: no
// array element, no static, no other type of the same size). When every leaf of T the piece touches lies wholly inside it
// (padding bytes are not values), the piece is those leaf copies: the reads where the load is, the writes where the store is.
public static class StructPieceFieldCopyRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var count = 0;
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        foreach (var block in graph.Blocks)
        for (var n = 0; n < block.Instructions.Count; n++)
        {
            var load = block.Instructions[n];
            // a run of zero stores over every leaf of a struct local: local = default(T) (no private BCL leaf named)
            if (WholeZeroRun(block, n) is { } run)
            {
                block.Instructions.RemoveRange(run.Start, run.Count - 1);
                n = run.Start;
                block.Instructions[n].SetOperands(run.Local, new DefaultStructValue(run.Local.Type!));
                block.Instructions[n].NativeWriteSize = 0;
                count++;
                continue;
            }
            if (ZeroPiece(method, load) is { } zeros)
            {
                block.Instructions.RemoveAt(n);
                block.Instructions.InsertRange(n, zeros);
                n += zeros.Count - 1;
                count++;
                continue;
            }
            if (load is not { OpCode: OpCode.Move, NativeReadSize: >= 1 and <= 16 and var width,
                    Operands: [LocalVariable piece, MemoryOperand { Base: LocalVariable source, Index: null, Addend: >= 0 } read] }
                || Owner(source) is not { IsValueType: true, IsEnumType: false } structType || TypeSizes.IsScalarValueType(structType)
                || structType.HasAnyGenericParameters()) continue;
            var defs = graph.Instructions.Where(i => ReferenceEquals(i.Destination, piece)).ToList();
            var uses = graph.Instructions.Where(i => !ReferenceEquals(i, load) && i.Operands.Any(o => Mentions(o, piece, 0))).ToList();
            if (defs.Count != 1 || uses is not [{ OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable target, Index: null } write, LocalVariable stored] } store]
                || !ReferenceEquals(stored, piece) || store.NativeWriteSize != width || block.Instructions.IndexOf(store) <= n
                || ReferenceEquals(target, source) || Owner(target) is not { } targetType) continue;
            var k = read.Addend; var fieldStart = write.Addend - k;
            if (fieldStart < 0) continue;
            // the destination's storage at fieldStart is a field of exactly the struct's type, wholly containing the piece
            if (NestedFieldAccess.FindInMemory(targetType, target, fieldStart, (int)Size(structType), method) is not { } whole
                || !TrivialConstructorRecovery.SameType(whole.Field.FieldType, structType)) continue;
            if (Leaves(structType, 0, 0) is not { } leaves) continue;
            var inside = new List<(long Offset, long Size)>();
            var ok = true;
            foreach (var leaf in leaves)
            {
                if (leaf.Offset + leaf.Size <= k || leaf.Offset >= k + width) continue;
                if (leaf.Offset < k || leaf.Offset + leaf.Size > k + width) { ok = false; break; }
                inside.Add(leaf);
            }
            if (!ok || inside.Count == 0) continue;
            var reads = new List<Instruction>(); var writes = new List<Instruction>();
            foreach (var leaf in inside)
            {
                if (NestedFieldAccess.FindInMemory(structType, source, leaf.Offset, (int)leaf.Size, method) is not { } from
                    || NestedFieldAccess.FindInMemory(targetType, target, fieldStart + leaf.Offset, (int)leaf.Size, method) is not { } to
                    || !TrivialConstructorRecovery.SameType(from.Field.FieldType, to.Field.FieldType)) { ok = false; break; }
                var name = "piece_leaf_" + nextIndex;
                var temp = new LocalVariable(name, new Register(null, name), from.Field.FieldType);
                method.Locals.Add(temp);
                reads.Add(new Instruction(nextIndex++, OpCode.Move, temp, from));
                writes.Add(new Instruction(nextIndex++, OpCode.Move, to, temp));
            }
            if (!ok) continue;
            var storeIndex = block.Instructions.IndexOf(store);
            block.Instructions.RemoveAt(storeIndex);
            block.Instructions.InsertRange(storeIndex, writes);
            block.Instructions.RemoveAt(n);
            block.Instructions.InsertRange(n, reads);
            n += reads.Count - 1;
            count++;
        }
        return count;
    }

    // the contiguous zero stores around index n into one struct local's bytes ([local + k] = 0 of a native width, or a field
    // chain on the local = 0 / 0f), when together they cover every leaf of its type and n's store is a raw memory one
    private static (int Start, int Count, LocalVariable Local)? WholeZeroRun(Graphs.Block block, int n)
    {
        static (LocalVariable Root, long Offset, long Size)? Zero(Instruction i)
        {
            if (i is not { OpCode: OpCode.Move, Operands: [var to, var value] }
                || value is not (Immediate { Value: 0 } or FloatLiteral { Value: 0 } or DoubleLiteral { Value: 0 })) return null;
            if (to is MemoryOperand { Base: LocalVariable root, Index: null, Addend: >= 0 and var k } && i.NativeWriteSize > 0) return (root, k, i.NativeWriteSize);
            if (to is not FieldReference field) return null;
            long offset = 0; var link = field; var depth = 0;
            for (; link.Parent != null && depth < 8; link = link.Parent, depth++) offset += link.Offset;
            offset += link.Offset;
            var leaf = field.Field.FieldType;
            var size = !leaf.IsValueType ? 0 : TypeSizes.UnboxedSize(leaf.IsEnumType ? leaf.EnumUnderlyingType ?? leaf : leaf, 8);
            return size > 0 && TypeSizes.IsScalarValueType(leaf.IsEnumType ? leaf.EnumUnderlyingType ?? leaf : leaf) ? (link.Local, offset, size) : null;
        }
        if (block.Instructions[n] is not { Operands: [MemoryOperand, _] } || Zero(block.Instructions[n]) is not { } here
            || here.Root.Type is not { IsValueType: true, IsEnumType: false } type || TypeSizes.IsScalarValueType(type) || type.HasAnyGenericParameters()
            || Leaves(type, 0, 0) is not { Count: > 0 } leaves) return null;
        var start = n; var end = n;
        while (start > 0 && Zero(block.Instructions[start - 1]) is { } a && ReferenceEquals(a.Root, here.Root)) start--;
        while (end + 1 < block.Instructions.Count && Zero(block.Instructions[end + 1]) is { } b && ReferenceEquals(b.Root, here.Root)) end++;
        var size = Size(type);
        var covered = new bool[size];
        for (var k = start; k <= end; k++)
        {
            var z = Zero(block.Instructions[k])!.Value;
            if (z.Offset + z.Size > size) return null;
            for (var b = z.Offset; b < z.Offset + z.Size; b++) covered[b] = true;
        }
        if (leaves.Any(l => Enumerable.Range((int)l.Offset, (int)l.Size).Any(b => b >= size || !covered[b]))) return null;
        return (start, end - start + 1, here.Root);
    }

    // a zero store of w bytes at k into a struct local / ref of type T over whole scalar leaves and padding (the zeroing of a
    // Nullable<Vector2> before its ctor: `str wzr, [tmp, #8]` over has_value + 3 padding bytes): each leaf set to its zero
    private static List<Instruction>? ZeroPiece(MethodAnalysisContext method, Instruction store)
    {
        if (store is not { OpCode: OpCode.Move, NativeWriteSize: >= 1 and <= 16 and var width,
                Operands: [MemoryOperand { Base: LocalVariable root, Index: null, Addend: >= 0 and var k }, Immediate { Value: 0 }] }
            || Owner(root) is not { IsValueType: true, IsEnumType: false } structType || TypeSizes.IsScalarValueType(structType)
            || structType.HasAnyGenericParameters() || k + width > Size(structType) || Leaves(structType, 0, 0) is not { } leaves) return null;
        var result = new List<Instruction>();
        foreach (var leaf in leaves)
        {
            if (leaf.Offset + leaf.Size <= k || leaf.Offset >= k + width) continue;
            if (leaf.Offset < k || leaf.Offset + leaf.Size > k + width
                || NestedFieldAccess.FindInMemory(structType, root, leaf.Offset, (int)leaf.Size, method) is not { } field) return null;
            var type = field.Field.FieldType.IsEnumType ? field.Field.FieldType.EnumUnderlyingType : field.Field.FieldType;
            if (type == null || !TypeSizes.IsScalarValueType(type) || type.FullName is "System.IntPtr" or "System.UIntPtr") return null;
            IOperand zero = type.FullName switch { "System.Single" => new FloatLiteral(0), "System.Double" => new DoubleLiteral(0), _ => new Immediate(0) };
            result.Add(new Instruction(store.Index, OpCode.Move, field, zero) { NativeWriteSize = (int)leaf.Size });
        }
        return result.Count > 0 ? result : null;
    }

    private static TypeAnalysisContext? Owner(LocalVariable local) => local.Type switch
    {
        ByRefTypeAnalysisContext r => r.ElementType,
        PointerTypeAnalysisContext => null,
        var t => t
    };

    private static bool Mentions(IOperand? operand, LocalVariable local, int depth = 0) => depth > 16 || operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        MemoryOperand m => Mentions(m.Base, local, depth + 1) || Mentions(m.Index, local, depth + 1),
        FieldReference f => ReferenceEquals(f.Local, local) || Mentions(f.Parent, local, depth + 1),
        ArrayAccess a => ReferenceEquals(a.Array, local) || Mentions(a.Index, local, depth + 1),
        ArrayLength a => ReferenceEquals(a.Array, local),
        AddressOf a => Mentions(a.Target, local, depth + 1),
        PointerAccess p => ReferenceEquals(p.Base, local) || Mentions(p.Index, local, depth + 1),
        PinnedArrayAddress p => ReferenceEquals(p.Array, local),
        PinnedStringAddress p => ReferenceEquals(p.Text, local),
        ConstantTable t => Mentions(t.Index, local, depth + 1),
        _ => false
    };

    private static long Size(TypeAnalysisContext type)
        => type is GenericInstanceTypeAnalysisContext ? ClosedGenericValueLayout.LayoutFields(type, 8)?.Size ?? 0 : TypeSizes.UnboxedSize(type, 8);

    // every scalar / reference leaf of a struct with its offset and size (closed generics by their computed layout)
    private static List<(long Offset, long Size)>? Leaves(TypeAnalysisContext type, long at, int depth)
    {
        if (depth > 6) return null;
        if (type is GenericInstanceTypeAnalysisContext)
        {
            if (ClosedGenericValueLayout.LayoutFields(type, 8) is not { } layout) return null;
            var result = new List<(long, long)>();
            foreach (var field in layout.Fields)
            {
                var fieldType = field.Field.FieldType;
                if (fieldType.IsValueType && !fieldType.IsEnumType && !TypeSizes.IsScalarValueType(fieldType))
                {
                    if (Leaves(fieldType, at + field.Offset, depth + 1) is not { } inner) return null;
                    result.AddRange(inner);
                }
                else result.Add((at + field.Offset, field.Size));
            }
            return result;
        }
        return ConstantStoreLaneRecovery.LeafRanges(type)?.Select(r => (r.Offset + at, r.Size)).ToList();
    }
}
