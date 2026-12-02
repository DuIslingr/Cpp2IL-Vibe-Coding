using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// (BDSP gap-classmeta) Accesses through Il2CppClass::static_fields (+0xB8) that field resolution leaves as raw memory:
/// <list type="bullet">
/// <item>Setting a static struct field piecewise to constants (`static T s = default(T)` / `new T(4)` folded in a .cctor:
/// `stp xzr, xzr, [x9]`, `str x10, [x9, #0x24]` with two packed ints). Some pieces resolve to the struct field or its
/// leaves, others stay [storage+k]. When one straight run of constant stores (nothing but loads of the storage pointer
/// between them) writes every byte of every leaf field of the struct, and none reaches outside it, the run is
/// `s = default(T)` followed by a store of each non-zero leaf (its bytes, little-endian; references only null).</item>
/// <item>A static field read through an address kept in a register (`p = storage + 0x100; return *p`, `return storage[0]`):
/// the field at exactly that offset, when the access is its full width (a scalar or a reference) or a return of its type.
/// Address uses (ref returns, ref arguments, struct receivers, selects) are FieldAddressValueRecovery's, which now also takes
/// static storage roots.</item>
/// </list>
/// </summary>
public static class StaticFieldStorageRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var changes = 0;
        foreach (var block in graph.Blocks)
            changes += ConstantRuns(method, block);
        changes += Addresses(method, graph);
        if (changes > 0) DeadCodeEliminator.Run(method);
        return changes;
    }

    private static TypeAnalysisContext? Owner(LocalVariable local) => (local.Type as StaticFieldStorageTypeAnalysisContext)?.OwnerType;

    private static IEnumerable<FieldAnalysisContext> StaticFields(TypeAnalysisContext owner)
        => owner.Fields.Where(f => f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0 && f.BackingData != null
            && f.BackingData.FieldOffset >= 0);

    // ---- constant runs ----

    private sealed record Piece(Instruction Store, LocalVariable Storage, TypeAnalysisContext Owner, long Start, int Width, long Value);

    // a constant store into static storage: its storage local, owner, absolute byte range and value (little-endian bytes)
    private static Piece? ConstantPiece(Instruction instruction)
    {
        if (instruction is not { OpCode: OpCode.Move, Operands: [var destination, var value] }) return null;
        long bits;
        switch (value)
        {
            case Immediate immediate: bits = immediate.Value; break;
            case DefaultStructValue: bits = 0; break;
            default: return null;
        }
        switch (destination)
        {
            case MemoryOperand { Base: LocalVariable storage, Index: null, Scale: 0, Addend: var addend }
                when Owner(storage) is { } owner && instruction.NativeWriteSize is 1 or 2 or 4 or 8 && value is Immediate:
                return new(instruction, storage, owner, addend, instruction.NativeWriteSize, bits);
            case MemoryOperand { Base: LocalVariable storage, Index: null, Scale: 0, Addend: var addend }
                when Owner(storage) is { } owner && instruction.NativeWriteSize == 16 && bits == 0:
                return new(instruction, storage, owner, addend, 16, 0);
            case FieldReference field:
            {
                // the path up to the static root: absolute offset = root's static offset + each level's offset inside its parent
                long start = 0;
                var current = field;
                var seen = new HashSet<FieldReference>();
                while (current.Parent != null && seen.Add(current)) { start += current.Offset; current = current.Parent; }
                if (current.Parent != null || !current.Field.IsStatic || current.Field.BackingData == null
                    || Owner(current.Local) is not { } owner || current.Offset != current.Field.BackingData.FieldOffset) return null;
                start += current.Offset;
                var width = instruction.NativeWriteSize;
                if (value is DefaultStructValue structValue)
                    width = (int)TypeSizes.UnboxedSize(structValue.Type, 8);
                else if (width == 0)
                {
                    var type = field.Field.FieldType.IsEnumType ? field.Field.FieldType.EnumUnderlyingType : field.Field.FieldType;
                    if (type == null) return null;
                    width = type.IsValueType ? TypeSizes.IsScalarValueType(type) ? (int)TypeSizes.UnboxedSize(type, 8) : 0 : 8;
                }
                if (width <= 0 || width > 8 && bits != 0) return null;
                return new(instruction, current.Local, owner, start, width, bits);
            }
        }
        return null;
    }

    private sealed record Leaf(long Offset, long Size, TypeAnalysisContext Type);

    // every scalar/reference leaf of a value type with its byte range (padding left out); null when unknown
    private static List<Leaf>? Leaves(TypeAnalysisContext type, long basis, int depth = 0)
    {
        if (depth > 8) return null;
        var list = new List<Leaf>();
        foreach (var field in type.Fields.Where(f => !f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0))
        {
            if (field.BackingData == null || field.Offset < 0) return null;
            var fieldType = field.FieldType.IsEnumType ? field.FieldType.EnumUnderlyingType : field.FieldType;
            if (fieldType == null) return null;
            // (a value type's field offsets are already relative to its own start, as NestedFieldAccess reads them)
            var offset = basis + field.Offset;
            if (!fieldType.IsValueType || fieldType.FullName is "System.IntPtr" or "System.UIntPtr") { list.Add(new(offset, 8, fieldType)); continue; }
            if (TypeSizes.IsScalarValueType(fieldType)) { list.Add(new(offset, TypeSizes.UnboxedSize(fieldType, 8), fieldType)); continue; }
            if (fieldType.HasAnyGenericParameters()) return null;
            var inner = Leaves(fieldType, offset, depth + 1);
            if (inner == null) return null;
            list.AddRange(inner);
        }
        return list;
    }

    private static int ConstantRuns(MethodAnalysisContext method, Block block)
    {
        var changes = 0;
        var run = new List<Piece>();
        for (var n = 0; n <= block.Instructions.Count; n++)
        {
            var instruction = n < block.Instructions.Count ? block.Instructions[n] : null;
            if (instruction != null && ConstantPiece(instruction) is { } piece
                && (run.Count == 0 || ReferenceEquals(run[0].Owner, piece.Owner)))
            {
                run.Add(piece);
                continue;
            }
            // only reloads of the storage pointer (or of the class) and constant setup may sit between the pieces
            if (instruction is { OpCode: OpCode.Nop } or { OpCode: OpCode.Move, NativeWriteSize: 0,
                    Operands: [LocalVariable { Type: StaticFieldStorageTypeAnalysisContext or RuntimeClassTypeAnalysisContext },
                        MemoryOperand or TypeAnalysisContext or LocalVariable] }) continue;
            if (run.Count > 0) changes += Collapse(method, block, run);
            run.Clear();
            if (instruction != null && ConstantPiece(instruction) is { } restart) run.Add(restart);
        }
        return changes;
    }

    // A run that sets every leaf byte of one static struct field: `F = default(T)` and a leaf store per non-zero leaf
    private static int Collapse(MethodAnalysisContext method, Block block, List<Piece> run)
    {
        var owner = run[0].Owner;
        var changes = 0;
        foreach (var field in StaticFields(owner))
        {
            var type = field.FieldType;
            if (!type.IsValueType || type.IsEnumType || TypeSizes.IsScalarValueType(type) || type.HasAnyGenericParameters()) continue;
            var start = (long)field.BackingData!.FieldOffset;
            var size = TypeSizes.UnboxedSize(type, 8);
            if (size <= 0 || size > 4096) continue;
            var inside = run.Where(p => p.Start < start + size && p.Start + p.Width > start).ToList();
            if (inside.Count == 0 || inside.Count == 1 && inside[0].Store.Operands is [FieldReference { Parent: null } whole, DefaultStructValue]
                    && ReferenceEquals(whole.Field, field)) continue;
            if (inside.Any(p => p.Start < start || p.Start + p.Width > start + size || p.Store.OpCode != OpCode.Move)) continue;
            if (Leaves(type, 0) is not { } leaves) continue;
            var bytes = new byte[size];
            var written = new bool[size];
            foreach (var p in inside)
                for (var b = 0; b < p.Width; b++)
                {
                    written[p.Start - start + b] = true;
                    bytes[p.Start - start + b] = b < 8 ? (byte)(p.Value >> (8 * b)) : (byte)0;
                }
            if (leaves.Any(l => l.Offset < 0 || l.Offset + l.Size > size
                    || Enumerable.Range((int)l.Offset, (int)l.Size).Any(b => !written[b]))) continue;
            // the non-zero leaves, as constants of their own type (references only null)
            var stores = new List<Instruction>();
            var ok = true;
            foreach (var leaf in leaves)
            {
                long value = 0;
                for (var b = (int)leaf.Size - 1; b >= 0; b--) value = value << 8 | bytes[leaf.Offset + b];
                if (value == 0) continue;
                if (!leaf.Type.IsValueType || leaf.Type.FullName is "System.IntPtr" or "System.UIntPtr" || leaf.Size is not (1 or 2 or 4 or 8)
                    || NestedFieldAccess.Find(type, first(inside).Storage, leaf.Offset, (int)leaf.Size, method) is not { } inner)
                { ok = false; break; }
                IOperand constant = leaf.Type.FullName switch
                {
                    "System.Single" => new FloatLiteral(System.BitConverter.Int32BitsToSingle((int)value)),
                    "System.Double" => new DoubleLiteral(System.BitConverter.Int64BitsToDouble(value)),
                    // sign-extend narrow signed integers so the managed constant is the stored bits' value
                    "System.SByte" => new Immediate((sbyte)value),
                    "System.Int16" => new Immediate((short)value),
                    "System.Int32" => new Immediate((int)value),
                    _ => new Immediate(value),
                };
                var top = inner;
                while (top.Parent != null) top = top.Parent;
                top.Parent = new FieldReference(field, first(inside).Storage, (int)start);
                stores.Add(new Instruction(first(inside).Store.Index, OpCode.Move, inner, constant) { NativeWriteSize = (int)leaf.Size });
            }
            if (!ok) continue;
            var head = first(inside);
            head.Store.SetOperands(new FieldReference(field, head.Storage, (int)start), new DefaultStructValue(type));
            head.Store.NativeWriteSize = 0;
            foreach (var other in inside.Skip(1)) { other.Store.OpCode = OpCode.Nop; other.Store.SetOperands(); other.Store.NativeWriteSize = 0; }
            block.Instructions.InsertRange(block.Instructions.IndexOf(head.Store) + 1, stores);
            run.RemoveAll(p => inside.Contains(p));
            changes++;
        }
        return changes;

        static Piece first(List<Piece> pieces) => pieces[0];
    }

    // ---- addresses ----

    /// <summary>The static field of <paramref name="owner"/> starting exactly at <paramref name="offset"/> in its storage.</summary>
    internal static FieldReference? FieldAt(TypeAnalysisContext owner, LocalVariable storage, long offset)
        => StaticFields(owner).Where(f => f.BackingData!.FieldOffset == offset).ToArray() is [var field]
            ? new FieldReference(field, storage, (int)offset) : null;

    private static long StorageSize(TypeAnalysisContext type)
    {
        var storage = type.IsEnumType ? type.EnumUnderlyingType ?? type : type;
        return storage.IsValueType ? TypeSizes.UnboxedSize(storage, 8) : 8;
    }

    // [A + d] with A = storage + c (one definition): the static field at c + d when the access is exactly its width (or a
    // returned value of exactly its type); [storage + k] read by a return likewise. The add then has no other use left or
    // keeps its address uses for FieldAddressValueRecovery.
    private static int Addresses(MethodAnalysisContext method, ISILControlFlowGraph graph)
    {
        var instructions = graph.Instructions.ToArray();
        var definitions = instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.ToArray());
        var changes = 0;
        foreach (var instruction in instructions)
            for (var slot = 0; slot < instruction.Operands.Count; slot++)
            {
                if (instruction.Operands[slot] is not MemoryOperand { Base: LocalVariable pointer, Index: null, Scale: 0, Addend: var addend }) continue;
                LocalVariable storage;
                long offset;
                if (Owner(pointer) is not null) { storage = pointer; offset = addend; }
                else if (definitions.TryGetValue(pointer, out var defs) && defs is [{ OpCode: OpCode.Add, NativeReadSize: 0,
                             Operands: [_, LocalVariable { Type: StaticFieldStorageTypeAnalysisContext } basis, Immediate { Value: var c }] }])
                { storage = basis; offset = c + addend; }
                else continue;
                if (offset < 0 || offset > int.MaxValue || FieldAt(Owner(storage)!, storage, offset) is not { } field) continue;
                var type = field.Field.FieldType;
                var width = instruction.OpCode == OpCode.Move ? slot == 0 ? instruction.NativeWriteSize : slot == 1 ? instruction.NativeReadSize : -1 : -1;
                var fits = instruction.OpCode == OpCode.Move && slot <= 1 && width == StorageSize(type)
                    && (type.IsValueType ? TypeSizes.IsScalarValueType(type.IsEnumType ? type.EnumUnderlyingType ?? type : type) : true)
                    || instruction is { OpCode: OpCode.Return } && slot == 0 && TrivialConstructorRecovery.SameType(method.ReturnType, type)
                        && (instruction.NativeReadSize == 0 || instruction.NativeReadSize == StorageSize(type));
                // a direct [storage + k] Move is ResolveFieldOffsets' to resolve; only the forms it leaves behind here
                if (!fits || ReferenceEquals(storage, pointer) && instruction.OpCode == OpCode.Move) continue;
                instruction.SetOperand(slot, field);
                changes++;
            }
        return changes;
    }
}
