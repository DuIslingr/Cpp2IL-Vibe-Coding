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
        changes += PaddedLeafAccesses(graph);
        foreach (var block in graph.Blocks)
            changes += PairCopies(block) + PieceCopies(block);
        changes += Receivers(method, graph);
        if (changes > 0) DeadCodeEliminator.Run(method);
        return changes;
    }

    private static TypeAnalysisContext? Owner(LocalVariable local) => (local.Type as StaticFieldStorageTypeAnalysisContext)?.OwnerType;

    private static IEnumerable<FieldAnalysisContext> StaticFields(TypeAnalysisContext owner)
        => owner.Fields.Where(f => f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0 && f.BackingData != null
            && f.BackingData.FieldOffset >= 0);

    // (gap-memory r17, e2e boot: GameController.UpdateNpadState) a raw access of a static struct field's bytes that are ONE scalar
    // leaf followed only by padding (`ldp x11, x8, [storage, #0x90]`: npadState.attributes, a 4-byte enum, and the 4 padding bytes
    // after it), whose value local is typed as that leaf (by its other uses): the leaf itself. Padding has no managed value, so
    // the access is exactly the leaf's. Loads and stores of a value of another type, or bytes reaching another leaf or outside
    // the field, stay as they were.
    private static int PaddedLeafAccesses(Cpp2IL.Core.Graphs.ISILControlFlowGraph graph)
    {
        var changes = 0;
        foreach (var access in graph.Instructions)
        {
            if (access is not { OpCode: OpCode.Move, Operands: [var to, var from] }) continue;
            var slot = to is MemoryOperand ? 0 : from is MemoryOperand ? 1 : -1;
            if (slot < 0 || access.Operands[slot] is not MemoryOperand { Base: LocalVariable storage, Index: null, Scale: 0, Addend: var addend }
                || Owner(storage) == null || access.Operands[1 - slot] is not LocalVariable { Type: { } valueType }) continue;
            var width = slot == 0 ? access.NativeWriteSize : access.NativeReadSize;
            if (width is not (2 or 4 or 8)) continue;
            FieldAnalysisContext? field = null; long fieldStart = 0;
            for (var start = addend; start >= 0 && start > addend - 256 && field == null; start--)
                if (StaticFieldStarting(storage, start) is { } f) { field = f; fieldStart = start; }
            if (field?.FieldType is not { IsValueType: true, IsEnumType: false } structType || TypeSizes.IsScalarValueType(structType)
                || structType.HasAnyGenericParameters() || structType is GenericInstanceTypeAnalysisContext) continue;
            var k = addend - fieldStart;
            if (k + width > TypeSizes.UnboxedSize(structType, 8) || ConstantStoreLaneRecovery.LeafRanges(structType) is not { } leaves) continue;
            if (leaves.Where(l => l.Offset < k + width && l.Offset + l.Size > k).ToList() is not [var leaf] || leaf.Offset != k || leaf.Size >= width) continue;
            if (LeafChain(structType, k, 0) is not { } chain || chain[^1].Field.FieldType is not { } leafType
                || !(TrivialConstructorRecovery.SameType(leafType, valueType)
                     || leafType.IsEnumType && leafType.EnumUnderlyingType is { } u && TrivialConstructorRecovery.SameType(u, valueType))) continue;
            var reference = new FieldReference(field, storage, (int)fieldStart);
            foreach (var (link, linkOffset) in chain) reference = new FieldReference(link, storage, (int)linkOffset) { Parent = reference };
            access.SetOperand(slot, reference);
            if (slot == 0) access.NativeWriteSize = (int)leaf.Size; else access.NativeReadSize = (int)leaf.Size;
            changes++;
        }
        return changes;
    }

    // the field chain from a struct to the scalar leaf starting at `offset` (each link with its offset in its own struct)
    private static List<(FieldAnalysisContext Field, long Offset)>? LeafChain(TypeAnalysisContext type, long offset, int depth)
    {
        if (depth > 6) return null;
        foreach (var f in type.Fields)
        {
            if (f.IsStatic || (f.Attributes & FieldAttributes.Literal) != 0) continue;
            var ft = f.FieldType;
            var size = !ft.IsValueType ? 8 : TypeSizes.UnboxedSize(ft.IsEnumType ? ft.EnumUnderlyingType ?? ft : ft, 8);
            if (size <= 0 || offset < f.Offset || offset >= f.Offset + size) continue;
            if (ft.IsValueType && !ft.IsEnumType && !TypeSizes.IsScalarValueType(ft))
            {
                if (LeafChain(ft, offset - f.Offset, depth + 1) is not { } inner) return null;
                inner.Insert(0, (f, f.Offset));
                return inner;
            }
            return offset == f.Offset ? [(f, f.Offset)] : null;
        }
        return null;
    }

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

    // ---- (round 3) whole struct copies and receivers ----

    private static bool Slot(LocalVariable local, out long offset)
    {
        offset = 0;
        var name = local.Register.Name;
        if (!name.StartsWith("stack_", System.StringComparison.Ordinal)) return false;
        var text = name.Substring(6); var negative = text.StartsWith("-", System.StringComparison.Ordinal);
        if (negative) text = text.Substring(1);
        if (!long.TryParse(text, System.Globalization.NumberStyles.AllowHexSpecifier, System.Globalization.CultureInfo.InvariantCulture, out var v)) return false;
        offset = negative ? -v : v; return true;
    }

    // A stack struct copied into a static struct field with one `ldp x10, x9, [sp]; stp x10, x9, [storage, #c]` (16 bytes as two
    // 8-byte pieces: LastUpdateTime = new DateTime?(..)): the first piece was named `F = slot` (the slot local is named after the
    // whole value), the rest stays [storage + c + k] = stack_(slot + k). When the pieces are one native store, each piece k is
    // read from slot + k by one native load, together they cover F's type exactly and the slot holds that type, it is `F = slot`.
    private static int PairCopies(Block block)
    {
        var changes = 0;
        var instructions = block.Instructions;
        for (var n = 0; n < instructions.Count; n++)
        {
            var head = instructions[n];
            if (head is not { OpCode: OpCode.Move, NativeWriteSize: > 0 and var width, Operands: [FieldReference leaf, LocalVariable first] }
                || head.NativeAddress == 0) continue;
            // the piece may have resolved to the first leaf of the static struct (LastUpdateTime.value): its top-level field, when
            // every link starts at offset 0 of its parent
            var field = leaf;
            while (field.Parent != null && field.Offset == 0) field = field.Parent;
            if (field.Parent != null || Owner(field.Local) is null) continue;
            var type = field.Field.FieldType;
            if (!type.IsValueType || type.IsEnumType || TypeSizes.IsScalarValueType(type)) continue;
            var size = TypeSizes.UnboxedSize(type, 8);
            if (size <= width || size > 64) continue;
            // the whole-slot source of the first piece: a load of `width` bytes from slot Z (typed exactly F's type)
            // natively one pair: the load right before the store (ldp at a, stp at a + 4)
            if (SourceSlot(instructions, n, first, width) is not { } whole || !TrivialConstructorRecovery.SameType(whole.Local.Type, type)
                || !Slot(whole.Local, out var slotStart) || whole.NativeAddress + 4 != head.NativeAddress) continue;
            var covered = new bool[size];
            for (var b = 0; b < width; b++) covered[b] = true;
            var rest = new List<Instruction>();
            var ok = true;
            for (var m = n + 1; m < instructions.Count && ok; m++)
            {
                var piece = instructions[m];
                if (piece.NativeAddress != head.NativeAddress) break;
                if (piece is not { OpCode: OpCode.Move, NativeWriteSize: > 0 and var pieceWidth, Operands: [MemoryOperand { Base: LocalVariable pBase, Index: null, Scale: 0, Addend: var addend }, LocalVariable value] }
                    || !ReferenceEquals(pBase, field.Local)) { ok = false; break; }
                var k = addend - field.Offset;
                // piece k: the slot at Z + k, read by the same native pair load (directly, or a register copied from it), unwritten since
                var part = value.Register.Name.StartsWith("stack_", System.StringComparison.Ordinal) ? value
                    : SourceSlot(instructions, m, value, (int)pieceWidth) is { } copied && copied.NativeAddress == whole.NativeAddress ? copied.Local : null;
                if (k <= 0 || k + pieceWidth > size || part == null || !Slot(part, out var partStart) || partStart != slotStart + k
                    || Enumerable.Range(whole.Index, m - whole.Index).Any(q => instructions[q].IsCall || ReferenceEquals(instructions[q].Destination, part)))
                { ok = false; break; }
                for (var b = k; b < k + pieceWidth; b++) { if (covered[b]) ok = false; covered[b] = true; }
                rest.Add(piece);
            }
            if (!ok || rest.Count == 0 || covered.Any(c => !c)) continue;
            head.SetOperands(field, whole.Local);
            head.NativeWriteSize = 0;
            foreach (var piece in rest) { piece.OpCode = OpCode.Nop; piece.SetOperands(); piece.NativeWriteSize = 0; }
            changes++;
        }
        return changes;
    }

    // `value`, stored at index `at`: a register copied from a stack slot local just before (same block, no call, no write of the slot
    // in between), read with exactly `width` bytes; the slot local, the read's native address and its index
    private static (LocalVariable Local, ulong NativeAddress, int Index)? SourceSlot(List<Instruction> instructions, int at, LocalVariable value, int width)
    {
        for (var m = at - 1; m >= 0; m--)
        {
            var i = instructions[m];
            if (i.IsCall) return null;
            if (!ReferenceEquals(i.Destination, value)) continue;
            if (i is not { OpCode: OpCode.Move, Operands: [_, LocalVariable src] } || i.NativeReadSize != width
                || !src.Register.Name.StartsWith("stack_", System.StringComparison.Ordinal)) return null;
            for (var q = m + 1; q < at; q++) if (ReferenceEquals(instructions[q].Destination, src)) return null;
            return (src, i.NativeAddress, m);
        }
        return null;
    }

    // A struct method called on a static struct field in place (`LastUpdateTime.Value`: `ldr x0, [klass, #0xb8]; bl get_Value`):
    // the receiver is the storage pointer itself, i.e. the address of the static field at offset 0 when that field has exactly the
    // method's declaring value type (ldsflda)
    private static int Receivers(MethodAnalysisContext method, ISILControlFlowGraph graph)
    {
        var changes = 0;
        foreach (var call in graph.Instructions)
        {
            if (call is not { OpCode: OpCode.Call or OpCode.CallVoid } || call.Operands.Count < 2 || call.Operands[0] is not MethodAnalysisContext target
                || target.IsStatic || target.DeclaringType is not { IsValueType: true } declaring) continue;
            var slot = call.OpCode == OpCode.Call ? 2 : 1;
            if (call.Operands.Count <= slot || call.Operands[slot] is not LocalVariable storage || Owner(storage) is not { } owner
                || FieldAt(owner, storage, 0) is not { } field
                || !(TrivialConstructorRecovery.SameType(field.Field.FieldType, declaring)
                    || declaring is not GenericInstanceTypeAnalysisContext && field.Field.FieldType is GenericInstanceTypeAnalysisContext gi
                        && TrivialConstructorRecovery.SameType(gi.GenericType, declaring))) continue;
            call.SetOperand(slot, new AddressOf(field));
            changes++;
        }
        return changes;
    }

    // Absolute offset of a field-reference chain within its root local (each link's offset is relative to its parent)
    private static long ChainOffset(FieldReference reference)
    {
        long offset = 0;
        for (var link = reference; link != null; link = link.Parent) offset += link.Offset;
        return offset;
    }

    private static FieldReference Root(FieldReference reference)
    {
        var link = reference;
        while (link.Parent != null) link = link.Parent;
        return link;
    }

    // The static field of `storage`'s owner starting at `offset` (generic owners by their recomputed layout)
    private static FieldAnalysisContext? StaticFieldStarting(LocalVariable storage, long offset)
    {
        if (Owner(storage) is not { } owner) return null;
        if (owner is GenericInstanceTypeAnalysisContext generic && GenericStaticFieldLayout.Fields(generic) is { } layout)
            return layout.Where(f => f.Offset == offset).Select(f => f.Field).FirstOrDefault();
        return StaticFields(owner).Where(f => f.BackingData!.FieldOffset == offset).ToArray() is [var only] ? only : null;
    }

    // A local struct Z copied into a static struct field F piece by piece in one block (`ldr x9, [sp]; ldp w11, w10, [sp, #8];
    // str x9, [x8]; stp w11, w10, [x8, #8]`: BUIButtonBase<T>.DisableColor = color): each store k of the run writes bytes k.. of F
    // with a value read from Z at the same offset (the slot local read with the store's width, a leaf of Z of exactly that width,
    // or the stack slot at Z + k), nothing calls or writes Z between the first read and the last store, and the stores cover F
    // exactly: `F = Z`
    private static int PieceCopies(Block block)
    {
        var changes = 0;
        var instructions = block.Instructions;
        for (var n = 0; n < instructions.Count; n++)
        {
            // (gap-memory r17) the run may start with any piece (NexAssets.Common.Awake: s_NexInitParam = GetNexInitParam() stored
            // through x0 = storage + 0x18 pre-indexed - the bytes at 8 and 0x10 go first, then the piece at 0)
            if (Target(instructions[n]) is not { } head) continue;
            var type = head.Field.FieldType;
            if (!type.IsValueType || type.IsEnumType || TypeSizes.IsScalarValueType(type) || type.HasAnyGenericParameters()) continue;
            var size = ValueSize(type);
            if (size <= instructions[n].NativeWriteSize || size > 64) continue;
            // a run starting later than its field's first piece is that piece's run (refused there or taken whole)
            if (head.K != 0 && n > 0 && Enumerable.Range(0, n).Any(q => Target(instructions[q]) is { } earlier
                    && ReferenceEquals(earlier.Storage, head.Storage) && earlier.FieldStart == head.FieldStart)) continue;
            LocalVariable? whole = null;
            var firstRead = int.MaxValue;
            var covered = new bool[size];
            var pieces = new List<int>();
            var ok = true;
            for (var m = n; m < instructions.Count && ok && covered.Any(c => !c); m++)
            {
                var store = instructions[m];
                if (store.IsCall) { ok = false; break; }
                if (Target(store) is not { } piece)
                {
                    if (whole != null && ReferenceEquals(store.Destination, whole)) ok = false;
                    // (r17) nothing between the pieces reads or writes the storage or other memory (the copy lands at the first piece)
                    if (store.Operands.Any(o => Mentions(o, head.Storage)) || store.NativeWriteSize > 0 || store.NativeReadSize > 0
                        && store.Operands.Skip(1).Any(o => o is MemoryOperand or FieldReference { Local.Type.IsValueType: false })) ok = false;
                    continue;
                }
                if (!ReferenceEquals(piece.Storage, head.Storage) || piece.FieldStart != head.FieldStart || store.NativeWriteSize >= size
                    || (store.Operands[1] switch
                    {
                        LocalVariable value => Source(instructions, m, value, store.NativeWriteSize),
                        // (r17) a piece read inline from a field chain of the stack struct (the load coalesced into the store:
                        // [storage + 0x38] = v.dispatchFlag, 8 bytes over dispatchFlag, autoLogin, autoLogout and padding)
                        FieldReference inline when Root(inline).Local is { Type.IsValueType: true } inlineRoot
                            && inlineRoot.Register.Name.StartsWith("stack_", System.StringComparison.Ordinal)
                            && (whole == null || ReferenceEquals(inlineRoot, whole))
                            && (store.NativeReadSize is 0 || store.NativeReadSize == store.NativeWriteSize) => (inlineRoot, ChainOffset(inline), m),
                        _ => null
                    }) is not { } source)
                { ok = false; break; }
                var (z, offset, readAt) = source;
                if (whole == null)
                {
                    // (r17) a bare slot piece names the whole value only at byte 0
                    if (offset == long.MinValue && piece.K != 0) { ok = false; break; }
                    whole = z;
                    if (!TrivialConstructorRecovery.SameType(z.Type, type)) { ok = false; break; }
                }
                if (offset == long.MinValue && ReferenceEquals(z, whole)) offset = 0;
                // a stack slot at Z + k stands for Z's bytes at k
                if (!ReferenceEquals(z, whole))
                {
                    if (!Slot(z, out var at) || !Slot(whole, out var start) || at - start != piece.K) { ok = false; break; }
                    offset = piece.K;
                }
                if (offset != piece.K || piece.K + store.NativeWriteSize > size) { ok = false; break; }
                for (var b = piece.K; b < piece.K + store.NativeWriteSize; b++) { if (covered[b]) ok = false; covered[b] = true; }
                firstRead = System.Math.Min(firstRead, readAt);
                pieces.Add(m);
            }
            if (!ok || whole == null || pieces.Count < 2 || covered.Any(c => !c)) continue;
            var last = pieces[^1];
            if (Enumerable.Range(firstRead, last - firstRead).Any(q => instructions[q].IsCall || ReferenceEquals(instructions[q].Destination, whole))) continue;
            var headStore = instructions[pieces[0]];
            headStore.SetOperands(new FieldReference(head.Field, head.Storage, (int)head.FieldStart), whole);
            headStore.NativeWriteSize = 0;
            foreach (var m in pieces.Skip(1)) { instructions[m].OpCode = OpCode.Nop; instructions[m].SetOperands(); instructions[m].NativeWriteSize = 0; }
            changes++;
        }
        return changes;
    }

    // (gap-memory r17) a struct's size, closed generics (ValueTuple<float, float>) by their per-instantiation layout
    private static long ValueSize(TypeAnalysisContext type)
        => type is GenericInstanceTypeAnalysisContext ? ClosedGenericValueLayout.LayoutFields(type, 8)?.Size ?? 0 : TypeSizes.UnboxedSize(type, 8);

    private static bool Mentions(IOperand? operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        MemoryOperand m => Mentions(m.Base, local) || Mentions(m.Index, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Mentions(f.Parent, local),
        ArrayAccess a => ReferenceEquals(a.Array, local) || Mentions(a.Index, local),
        AddressOf a => Mentions(a.Target, local),
        _ => false
    };

    private sealed record StoreTarget(LocalVariable Storage, FieldAnalysisContext Field, long FieldStart, long K);

    // a store into a static struct field: raw [storage + c] or a resolved (leaf) reference; the field and the byte offset in it
    private static StoreTarget? Target(Instruction store)
    {
        if (store is not { OpCode: OpCode.Move, NativeWriteSize: > 0 } || store.Operands.Count != 2) return null;
        switch (store.Operands[0])
        {
            case MemoryOperand { Base: LocalVariable storage, Index: null, Scale: 0, Addend: var addend } when Owner(storage) != null:
                // the static field containing [addend, addend + width)
                for (var start = addend; start >= 0 && start > addend - 64; start--)
                    if (StaticFieldStarting(storage, start) is { } field)
                        return field.FieldType.IsValueType && addend + store.NativeWriteSize <= start + ValueSize(field.FieldType)
                            ? new StoreTarget(storage, field, start, addend - start) : null;
                return null;
            case FieldReference reference when Root(reference) is var root && Owner(root.Local) != null:
                return new StoreTarget(root.Local, root.Field, root.Offset, ChainOffset(reference) - root.Offset);
            default:
                return null;
        }
    }

    // where a stored value came from: (Z, offset in Z, index of the read). Z read whole with `width` bytes (offset 0), a leaf of Z
    // of exactly `width` bytes, or a stack slot local itself (offset left to the caller: long.MinValue)
    private static (LocalVariable Z, long Offset, int Read)? Source(List<Instruction> instructions, int at, LocalVariable value, int width)
    {
        if (value.Register.Name.StartsWith("stack_", System.StringComparison.Ordinal)) return (value, long.MinValue, at);
        for (var m = at - 1; m >= 0; m--)
        {
            var i = instructions[m];
            if (i.IsCall) return null;
            if (!ReferenceEquals(i.Destination, value)) continue;
            switch (i)
            {
                case { OpCode: OpCode.Move, Operands: [_, LocalVariable z] } when i.NativeReadSize == width
                    && z.Register.Name.StartsWith("stack_", System.StringComparison.Ordinal):
                    return (z, 0, m);
                // (gap-memory r17, PoketchAppCalc..cctor) Z's bytes at k read raw, `width` of them ([tmp + 4] of a ValueTuple<float, float>)
                case { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: LocalVariable { Type.IsValueType: true } z, Index: null, Addend: >= 0 and var k }] }
                    when i.NativeReadSize == width && z.Register.Name.StartsWith("stack_", System.StringComparison.Ordinal):
                    return (z, k, m);
                case { OpCode: OpCode.Move, Operands: [_, FieldReference leaf] } when Root(leaf).Local.Register.Name.StartsWith("stack_", System.StringComparison.Ordinal)
                    && Root(leaf).Local.Type is { IsValueType: true } && leaf.Field.FieldType.IsValueType
                    && TypeSizes.UnboxedSize(leaf.Field.FieldType.IsEnumType ? leaf.Field.FieldType.EnumUnderlyingType ?? leaf.Field.FieldType : leaf.Field.FieldType, 8) == width:
                    return (Root(leaf).Local, ChainOffset(leaf) - 0, m);
                default:
                    return null;
            }
        }
        return null;
    }
}
