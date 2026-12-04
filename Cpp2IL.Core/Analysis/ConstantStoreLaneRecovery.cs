using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-typetail) A constant stored with one native store over several fields that PackedFieldConstantSplit could not split:
// it lines up with no lane sequence because the range includes PADDING (BTLV_WAZA_EFF_PARAM.Factory: sturh wzr, [x8, #0x15]
// clears the bytes after the bool at 0x14), cuts INTO a field (EventFactor.Data.Clear: stur xzr, [x20, #0x1a] = bytes
// 0x32..0x39, the upper half of numHandlers and six bools), or lands in an element of a struct ARRAY (a table initializer:
// str w8, [x0, #0x24] = new ITEM_TYPE_PARAM(item, type) in a .cctor) or a struct behind `this` / a ref / the hidden return
// buffer. The bytes are modelled exactly (little-endian):
//     a leaf scalar field the store covers whole       -> leaf = its bytes, as the field's type
//     a leaf integral field it covers in part           -> leaf = (leaf & ~mask) | (bytes << shift)   (read-modify-write)
//     padding                                          -> nothing (no managed code can read it)
// A reference leaf takes only zero (null), a bool only 0/1, a float no NaN payload; a generic or unknown layout anywhere in
// the range, or a store sticking out of an array element, refuses the whole store.
public static class ConstantStoreLaneRecovery
{
    private sealed record Leaf(long Offset, int Size, TypeAnalysisContext? Type, FieldReference? Access);

    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var system = method.AppContext.SystemTypes;
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        var count = 0;
        LocalVariable Temp(string stem, TypeAnalysisContext type)
        {
            var name = stem + nextIndex;
            var local = new LocalVariable(name, new Register(null, name), type);
            method.Locals.Add(local);
            return local;
        }
        foreach (var block in graph.Blocks)
        for (var index = 0; index < block.Instructions.Count; index++)
        {
            var store = block.Instructions[index];
            if (store is not { OpCode: OpCode.Move, Operands: [var target, Immediate bits] } || store.NativeWriteSize is not (1 or 2 or 4 or 8)) continue;
            // a store WIDER than the field it resolved to (str w9, [x8] of 0x505 over BtlPokePos m_atkPos, m_defPos and two
            // padding bytes read `m_atkPos = 1285`): the bytes from that field's address on
            if (target is FieldReference { Parent: null } narrowField && !narrowField.Field.IsStatic && narrowField.Local.Type != null
                && narrowField.Offset == narrowField.Field.Offset
                && (narrowField.Field.FieldType.IsValueType ? StorageSize(narrowField.Field.FieldType) : 8) is var fieldSize and > 0
                && fieldSize < store.NativeWriteSize)
                target = new MemoryOperand(narrowField.Local, null, narrowField.Offset, 0);
            if (target is not MemoryOperand { Base: LocalVariable { Type: { } baseType } root } memory || memory.Addend < 0) continue;
            var width = store.NativeWriteSize;
            // (gap-dispatch) one store over several elements of a SCALAR array (four BallId bytes set by `str w9, [x8, #0x20]` with
            // 0x04040404 after one length check): one element store per lane, the highest index first - its bounds check throws
            // before anything is written when the array is too short, as the native length check does
            if (memory.Index == null && baseType is SzArrayTypeAnalysisContext { ElementType: { IsValueType: true } scalarElement }
                && (scalarElement.IsEnumType ? scalarElement.EnumUnderlyingType : scalarElement) is { } scalarStorage
                && TypeSizes.IsScalarValueType(scalarStorage) && scalarStorage.FullName is not ("System.IntPtr" or "System.UIntPtr")
                && TypeSizes.UnboxedSize(scalarStorage, 8) is var laneSize and > 0 && laneSize < width && width % laneSize == 0
                && memory.Addend >= 0x20 && (memory.Addend - 0x20) % laneSize == 0)
            {
                var first = (memory.Addend - 0x20) / laneSize;
                var lanes = new List<Instruction>();
                for (var lane = width / laneSize - 1; lane >= 0; lane--)
                {
                    var value = Literal(scalarElement, scalarStorage, Bytes(unchecked((ulong)bits.Value), lane * laneSize, laneSize));
                    if (value == null) { lanes = null; break; }
                    lanes.Add(new Instruction(nextIndex++, OpCode.Move, new ArrayAccess(root, new Immediate(first + lane)), value));
                }
                if (lanes == null) continue;
                block.Instructions.RemoveAt(index);
                block.Instructions.InsertRange(index, lanes);
                foreach (var branch in graph.Instructions)
                for (var s = 0; s < branch.Operands.Count; s++)
                    if (ReferenceEquals(branch.Operands[s], store)) branch.SetOperand(s, lanes[0]);
                index += lanes.Count - 1;
                count++;
                continue;
            }
            var prefix = new List<Instruction>();
            LocalVariable storageRoot; TypeAnalysisContext owner; long start;
            if (baseType is SzArrayTypeAnalysisContext { ElementType: { IsValueType: true, IsEnumType: false } element }
                && !TypeSizes.IsScalarValueType(element) && !Generic(element))
            {
                var size = TypeSizes.UnboxedSize(element, 8);
                if (size <= 0 || memory.Addend < 0x20) continue;
                var rel = memory.Addend - 0x20;
                var k = rel / size; start = rel % size;
                if (start + width > size) continue;   // across two elements
                IOperand elementIndex = new Immediate(k);
                if (memory.Index != null)
                {
                    if (memory.Index is not LocalVariable { Type.FullName: "System.Int32" or "System.Int64" or "System.UInt32" or "System.UInt64" } scaled
                        || memory.Scale != size) continue;
                    IOperand i32 = scaled;
                    if (scaled.Type!.FullName != "System.Int32")
                    {
                        var narrow = Temp("laneIndex", system.SystemInt32Type);
                        prefix.Add(new Instruction(nextIndex++, OpCode.NumericConvert, narrow, system.SystemInt32Type, scaled.Type, scaled));
                        i32 = narrow;
                    }
                    if (k != 0)
                    {
                        var plus = Temp("laneIndex", system.SystemInt32Type);
                        prefix.Add(new Instruction(nextIndex++, OpCode.Add, plus, i32, new Immediate(k)));
                        i32 = plus;
                    }
                    elementIndex = i32;
                }
                storageRoot = Temp("laneElement", new ByRefTypeAnalysisContext(element));
                prefix.Add(new Instruction(nextIndex++, OpCode.Move, storageRoot, new AddressOf(new ArrayAccess(root, elementIndex))));
                owner = element;
            }
            else if (memory.Index == null && baseType is ByRefTypeAnalysisContext { ElementType: { IsValueType: true, IsEnumType: false } referent }
                     && !TypeSizes.IsScalarValueType(referent) && !Generic(referent))
            { storageRoot = root; owner = referent; start = memory.Addend; }
            // a struct-typed local a store goes THROUGH is a pointer to the struct (`this`, the hidden return buffer)
            else if (memory.Index == null && baseType is { IsValueType: true, IsEnumType: false } && !TypeSizes.IsScalarValueType(baseType)
                     && !Generic(baseType) && baseType is not (ByRefTypeAnalysisContext or PointerTypeAnalysisContext))
            { storageRoot = root; owner = baseType; start = memory.Addend; }
            else if (memory.Index == null && !baseType.IsValueType && memory.Addend >= 0x10 && !Generic(baseType)
                     && baseType is not (SzArrayTypeAnalysisContext or ArrayTypeAnalysisContext or PointerTypeAnalysisContext or ByRefTypeAnalysisContext
                         or RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext or RuntimeMethodInfoAnalysisContext
                         or RuntimeFieldInfoAnalysisContext) && baseType.FullName != "System.Object")
            { storageRoot = root; owner = baseType; start = memory.Addend; }
            else continue;

            var leaves = new List<Leaf>();
            if (!Flatten(owner, storageRoot, null, 0, leaves, 0) || leaves.Count == 0) continue;
            var touched = leaves.Where(l => l.Offset < start + width && start < l.Offset + l.Size).OrderBy(l => l.Offset).ToList();
            if (touched.Count == 0)
            {
                // only padding: inside a struct (its exact size), or between a class's own fields (a subclass's fields come
                // after the last of them, so bytes before it are padding in every runtime type)
                var limit = owner.IsValueType ? TypeSizes.UnboxedSize(owner, 8) : leaves.Max(l => l.Offset + l.Size);
                if (start + width > limit) continue;
                store.OpCode = OpCode.Nop;
                store.SetOperands();
                store.NativeWriteSize = 0;
                count++;
                continue;
            }
            if (touched.Any(l => l.Access == null || l.Type == null)) continue;
            // an ordinary single-field store is someone else's (and would already be resolved)
            if (touched is [var single] && single.Offset == start && single.Size == width) continue;
            var raw = unchecked((ulong)bits.Value);
            var replacements = new List<Instruction>(prefix);
            var ok = true;
            foreach (var leaf in touched)
            {
                var from = Math.Max(leaf.Offset, start); var to = Math.Min(leaf.Offset + leaf.Size, start + width);
                var laneBits = Bytes(raw, from - start, to - from);
                var storage = leaf.Type!.IsEnumType ? leaf.Type.EnumUnderlyingType : leaf.Type;
                if (storage == null) { ok = false; break; }
                if (from == leaf.Offset && to == leaf.Offset + leaf.Size)
                {
                    IOperand? value;
                    if (!leaf.Type.IsValueType) value = laneBits == 0 ? new Immediate(0) : null;
                    else value = Literal(leaf.Type, storage, laneBits);
                    if (value == null) { ok = false; break; }
                    replacements.Add(new Instruction(nextIndex++, OpCode.Move, leaf.Access!, value) { NativeWriteSize = leaf.Size });
                    continue;
                }
                // (gap-memory r20) part of a REFERENCE leaf zeroed here, its other bytes zeroed by neighbouring constant stores to the
                // same base (EventVar..ctor: stur xzr, [x19, #0x1c] = m_mulMax + the low half of m_address; str wzr, [x19, #0x24] its
                // high half, nothing between): the leaf is null once both have run and nothing reads it between - null here (the
                // neighbour writes it null again)
                if (!leaf.Type.IsValueType && laneBits == 0
                    && RestZeroed(block, index, root, memory.Addend + (leaf.Offset - start), leaf.Size, memory.Addend + (from - start), to - from))
                {
                    replacements.Add(new Instruction(nextIndex++, OpCode.Move, leaf.Access!, new Immediate(0)) { NativeWriteSize = leaf.Size });
                    continue;
                }
                // part of an integral field: read-modify-write in its unsigned width
                TypeAnalysisContext? unsignedType = storage.FullName switch
                {
                    "System.Int16" or "System.UInt16" or "System.Char" => system.SystemUInt16Type,
                    "System.Int32" or "System.UInt32" => system.SystemUInt32Type,
                    "System.Int64" or "System.UInt64" => system.SystemUInt64Type,
                    _ => null,
                };
                if (unsignedType == null) { ok = false; break; }
                var shift = (int)(from - leaf.Offset) * 8;
                var maskBits = (to - from) * 8;
                var mask = (maskBits >= 64 ? ulong.MaxValue : (1UL << (int)maskBits) - 1) << shift;
                var fieldMask = leaf.Size == 8 ? ulong.MaxValue : (1UL << (leaf.Size * 8)) - 1;
                var whole = Temp("laneWhole", storage);
                replacements.Add(new Instruction(nextIndex++, OpCode.Move, whole, leaf.Access!) { NativeReadSize = leaf.Size });
                var asUnsigned = Temp("laneBits", unsignedType);
                replacements.Add(new Instruction(nextIndex++, OpCode.NumericConvert, asUnsigned, unsignedType, storage, whole));
                var kept = Temp("laneKept", unsignedType);
                replacements.Add(new Instruction(nextIndex++, OpCode.And, kept, asUnsigned, UnsignedImmediate(~mask & fieldMask, leaf.Size)));
                IOperand merged = kept;
                if ((laneBits << shift) != 0)
                {
                    var or = Temp("laneMerged", unsignedType);
                    replacements.Add(new Instruction(nextIndex++, OpCode.Or, or, kept, UnsignedImmediate(laneBits << shift, leaf.Size)));
                    merged = or;
                }
                var back = Temp("laneValue", storage);
                replacements.Add(new Instruction(nextIndex++, OpCode.NumericConvert, back, storage, unsignedType, merged));
                replacements.Add(new Instruction(nextIndex++, OpCode.Move, leaf.Access!, back) { NativeWriteSize = leaf.Size });
            }
            if (!ok) continue;
            block.Instructions.RemoveAt(index);
            block.Instructions.InsertRange(index, replacements);
            foreach (var branch in graph.Instructions)
            for (var s = 0; s < branch.Operands.Count; s++)
                if (ReferenceEquals(branch.Operands[s], store)) branch.SetOperand(s, replacements[0]);
            index += replacements.Count - 1;
            count++;
        }
        return count;
    }

    // the bytes [leafAt, leafAt + leafSize) outside [ownAt, ownAt + ownSize) are all written with zero by constant stores to [root + k]
    // in the same block, each separated from this store only by other constant stores to root and moves between registers/locals
    private static bool RestZeroed(Graphs.Block block, int index, LocalVariable root, long leafAt, int leafSize, long ownAt, long ownSize)
    {
        var covered = new HashSet<long>();
        for (var b = ownAt; b < ownAt + ownSize; b++) covered.Add(b);
        foreach (var direction in new[] { -1, 1 })
            for (var k = index + direction; k >= 0 && k < block.Instructions.Count; k += direction)
            {
                var other = block.Instructions[k];
                if (other.OpCode == OpCode.Nop) continue;
                if (other is { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable otherRoot, Index: null, Addend: var at }, Immediate { Value: 0 }] }
                    && ReferenceEquals(otherRoot, root) && other.NativeWriteSize > 0)
                {
                    for (var b = at; b < at + other.NativeWriteSize; b++) covered.Add(b);
                    continue;
                }
                // a field store of a constant to the same root (already split / resolved) neither reads nor calls; a zero one covers
                // its field's bytes
                if (other is { OpCode: OpCode.Move, Operands: [FieldReference f, Immediate { Value: var fieldValue }] } && ReferenceEquals(f.Local, root) && f.Parent == null)
                {
                    if (fieldValue == 0 && f.Offset == f.Field.Offset)
                    {
                        var fieldSize = f.Field.FieldType.IsValueType ? StorageSize(f.Field.FieldType) : 8;
                        for (var b = f.Offset; b < f.Offset + fieldSize; b++) covered.Add(b);
                    }
                    continue;
                }
                if (other is { OpCode: OpCode.Move, Operands: [LocalVariable or Register, LocalVariable or Register or Immediate] }) continue;
                break;
            }
        for (var b = leafAt; b < leafAt + leafSize; b++) if (!covered.Contains(b)) return false;
        return true;
    }

    // (gap-typetail) leaf byte ranges of owner (scalars, references, opaque generic parts), no access paths; null = unknown layout
    public static List<(long Offset, long Size)>? LeafRanges(TypeAnalysisContext owner, int depth = 0)
    {
        if (depth > 6) return null;
        var ranges = new List<(long, long)>();
        for (var type = owner; type != null; type = owner.IsValueType ? null : type.BaseType)
        {
            if (Generic(type)) return null;
            foreach (var field in type.Fields)
            {
                if (field.IsStatic || (field.Attributes & FieldAttributes.Literal) != 0) continue;
                if (field.Offset < 0) return null;
                var fieldType = field.FieldType;
                if (fieldType.IsValueType && !fieldType.IsEnumType && !TypeSizes.IsScalarValueType(fieldType) && !Generic(fieldType))
                {
                    if (LeafRanges(fieldType, depth + 1) is not { } inner) return null;
                    ranges.AddRange(inner.Select(r => (r.Offset + field.Offset, r.Size)));
                    continue;
                }
                var size = !fieldType.IsValueType || fieldType is PointerTypeAnalysisContext ? 8
                    : TypeSizes.UnboxedSize(fieldType.IsEnumType ? fieldType.EnumUnderlyingType ?? fieldType : fieldType, 8);
                if (size <= 0) return null;
                ranges.Add((field.Offset, size));
            }
        }
        return ranges;
    }

    // (gap-typetail) an access of `width` bytes at `offset` that starts at a field but is wider than it: true when the extra
    // bytes belong to another field (the access is a packed multi-field value, not the field plus padding)
    public static bool WiderThanFieldOverlapsAnother(TypeAnalysisContext owner, long offset, int width, long fieldSize)
    {
        if (width <= fieldSize || LeafRanges(owner) is not { } ranges) return false;
        return ranges.Any(r => r.Offset >= offset + fieldSize && r.Offset < offset + width);
    }

    private static long StorageSize(TypeAnalysisContext type) => type.IsEnumType || TypeSizes.IsScalarValueType(type)
        ? TypeSizes.UnboxedSize(type.IsEnumType ? type.EnumUnderlyingType ?? type : type, 8) : TypeSizes.UnboxedSize(type, 8);

    private static bool Generic(TypeAnalysisContext type) => type.HasAnyGenericParameters() || type is GenericInstanceTypeAnalysisContext;

    private static ulong Bytes(ulong raw, long at, long length)
    {
        var shifted = at >= 8 ? 0 : raw >> (int)(at * 8);
        return length >= 8 ? shifted : shifted & ((1UL << (int)(length * 8)) - 1);
    }

    // a constant the IL emitter writes as the unsigned value of that width
    private static Immediate UnsignedImmediate(ulong value, int size) => new(size == 8 ? unchecked((long)value) : (long)value);

    // every leaf (scalar or reference) field of owner, with its byte range and the access path from root; false = a layout
    // that cannot be modelled (generic instances, too deep)
    private static bool Flatten(TypeAnalysisContext owner, LocalVariable root, FieldReference? parent, long baseOffset, List<Leaf> leaves, int depth)
    {
        if (depth > 6) return false;
        for (var type = owner; type != null; type = owner.IsValueType ? null : type.BaseType)
        {
            if (Generic(type))
            {
                // (gap-e2e) a class over a generic base (PlayerWork : PlayerPrefsProvider<PlayerWork>): the derived classes' fields
                // collected so far have exact metadata offsets and the base's storage lies below them - one opaque leaf there
                // (a store touching it refuses); a generic struct or a generic class itself stays refused
                if (owner.IsValueType || ReferenceEquals(type, owner) || depth != 0 || leaves.Count == 0) return false;
                var floor = leaves.Min(l => l.Offset);
                if (floor > 0) leaves.Add(new Leaf(0, (int)floor, null, null));
                break;
            }
            foreach (var field in type.Fields)
            {
                if (field.IsStatic || (field.Attributes & FieldAttributes.Literal) != 0) continue;
                if (field.Offset < 0) return false;
                var fieldType = field.FieldType;
                var offset = baseOffset + field.Offset;
                var access = new FieldReference(field, root, field.Offset) { Parent = parent };
                if (fieldType.IsValueType && !fieldType.IsEnumType && !TypeSizes.IsScalarValueType(fieldType))
                {
                    if (Generic(fieldType))
                    {
                        leaves.Add(new Leaf(offset, (int)Math.Max(1, TypeSizes.UnboxedSize(fieldType, 8)), null, null));
                        continue;
                    }
                    if (!Flatten(fieldType, root, access, offset, leaves, depth + 1)) return false;
                    continue;
                }
                if (fieldType is PointerTypeAnalysisContext || Generic(fieldType) && fieldType.IsValueType)
                {
                    leaves.Add(new Leaf(offset, 8, null, null));
                    continue;
                }
                var size = fieldType.IsValueType
                    ? (int)TypeSizes.UnboxedSize(fieldType.IsEnumType ? fieldType.EnumUnderlyingType ?? fieldType : fieldType, 8) : 8;
                if (size <= 0) return false;
                leaves.Add(new Leaf(offset, size, fieldType, access));
            }
        }
        return true;
    }

    private static IOperand? Literal(TypeAnalysisContext type, TypeAnalysisContext storage, ulong bits)
    {
        switch (storage.FullName)
        {
            case "System.Single":
            {
                var value = BitConverter.Int32BitsToSingle(unchecked((int)(uint)bits));
                return float.IsNaN(value) ? null : new FloatLiteral(value);
            }
            case "System.Double":
            {
                var value = BitConverter.Int64BitsToDouble(unchecked((long)bits));
                return double.IsNaN(value) ? null : new DoubleLiteral(value);
            }
            case "System.Boolean":
                return bits > 1 ? null : new Immediate((long)bits);
            case "System.SByte": return new Immediate(unchecked((sbyte)bits));
            case "System.Int16": return new Immediate(unchecked((short)bits));
            case "System.Int32": return new Immediate(unchecked((int)bits));
            case "System.Byte" or "System.UInt16" or "System.Char" or "System.UInt32": return new Immediate((long)bits);
            case "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr": return new Immediate(unchecked((long)bits));
            default: return null;
        }
    }
}
