using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-typetail) Memory accesses whose base had a type but the offset matched no field because the base's VALUE is not what
// its type says it points at.
public static class TypeTailRecovery
{
    // A struct whose first 8 bytes are a reference field travels in a register as that reference: a call returning
    // RECORD_ARRAY { RECORD[] records } leaves the array in x0, and `ldr w8, [x0, #0x18]` is records.Length; a struct loaded
    // from a stack slot by its first word (ldp x21, x22, [sp, #8] of ZUKAN_PERSONAL_RND_DATA) is its first field. An access at
    // or beyond the struct's own size cannot be one of its fields whatever the local is (a pointer to the struct or the struct
    // itself), so the local holds the first field's reference: read the field and access through it.
    //     [s + off]  ->  f = s.first; [f + off]        (off >= max(8, sizeof(S)), S not `this`)
    // Runs inside the type fixpoint, so the new base's accesses then resolve as fields / array lengths / elements.
    public static bool DerefWrappedReferences(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return false;
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        var changed = false;
        foreach (var block in graph.Blocks)
        foreach (var instruction in block.Instructions.ToArray())
        {
            if (instruction.OpCode is OpCode.Phi) continue;
            // (gap-memory r27) a register copy of an 8-byte one-reference wrapper into a local of that reference's type
            // (nn.oe.Language.GetDesired: `mov x1, x0` of the returned _LanguageCode { char[] _string } typed char[] by its use as
            // new string(char[], ..)): the copy is the field. Left as a plain copy, copy coalescing merged the char[] local into
            // the struct local and its element reads [s + 0x22..] became unmanaged loads
            if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable { Type: { IsValueType: false } toType } to, LocalVariable { Type: { IsValueType: true } wrapperType } wrapper] }
                && !ReferenceEquals(to, wrapper) && !wrapper.IsThis && TypeSizes.UnboxedSize(wrapperType, 8) == 8
                && FirstReferenceField(wrapperType) is { } wrapped && TrivialConstructorRecovery.SameType(wrapped.FieldType, toType))
            {
                instruction.SetOperand(1, new FieldReference(wrapped, wrapper, wrapped.Offset));
                changed = true;
                continue;
            }
            // the first word of a struct copied into a register by itself (ldp x21, x22, [sp, #8] of a 24-byte struct: an
            // 8-byte read of the slot that holds it): that word is the field at offset 0 when one field is exactly those bytes
            if (instruction is { OpCode: OpCode.Move, NativeReadSize: > 0 and var readSize,
                    Operands: [LocalVariable { Type: null } copy, LocalVariable { Type: { } wholeType } whole] }
                && !whole.IsThis && FirstField(wholeType) is { } firstField
                && readSize < TypeSizes.UnboxedSize(wholeType, 8) && FieldSize(firstField) == readSize)
            {
                instruction.SetOperand(1, new FieldReference(firstField, whole, firstField.Offset));
                instruction.NativeReadSize = 0;
                changed = true;
                continue;
            }
            // pointer arithmetic on such a struct (add x8, x0, x9, lsl #3 over RECORD_ARRAY in x0): on its first field
            if (instruction is { OpCode: OpCode.Add, Operands: [_, var left, var right] })
                for (var slot = 1; slot <= 2; slot++)
                {
                    if (instruction.Operands[slot] is not LocalVariable { Type: { } addType } added || added.IsThis
                        || FirstReferenceField(addType) is not { } addField) continue;
                    var other = slot == 1 ? right : left;
                    var addSize = TypeSizes.UnboxedSize(addType, 8);
                    if (!(other is Immediate { Value: var k } && k >= Math.Max(8, addSize)
                          || other is LocalVariable { Type: null }
                          || other is LocalVariable { Type: { } otherType } && otherType.FullName is "System.Int32" or "System.Int64"
                              or "System.UInt32" or "System.UInt64")) continue;
                    var addName = "wrappedReference" + nextIndex;
                    var addReference = new LocalVariable(addName, new Register(null, addName), addField.FieldType);
                    method.Locals.Add(addReference);
                    var addRead = new Instruction(nextIndex++, OpCode.Move, addReference, new FieldReference(addField, added, addField.Offset));
                    block.Instructions.Insert(block.Instructions.IndexOf(instruction), addRead);
                    foreach (var branch in graph.Instructions)
                    for (var s = 0; s < branch.Operands.Count; s++)
                        if (ReferenceEquals(branch.Operands[s], instruction)) branch.SetOperand(s, addRead);
                    instruction.SetOperand(slot, addReference);
                    changed = true;
                    break;
                }
            for (var slot = 0; slot < instruction.Operands.Count; slot++)
            {
                if (instruction.Operands[slot] is not MemoryOperand { Base: LocalVariable { Type: { } type } root } memory
                    || root.IsThis || FirstReferenceField(type) is not { } field) continue;
                var size = TypeSizes.UnboxedSize(type, 8);
                // (r7) or an INDEXED access through an 8-byte wrapper (strb wzr, [x0, x20] over _FIELDOBJ_SAVE { FIELD_OBJ_SAVE_DATA[] }
                // in x0, x20 an induction byte offset: FieldObjWork.Clear): a struct that small never travels by address, so the
                // register used as a base is its reference
                var indexed = size == 8 && memory.Index is LocalVariable { Type: null or { FullName: "System.Int32" or "System.Int64" or "System.UInt32" or "System.UInt64" } };
                if (size <= 0 || memory.Addend < Math.Max(8, size) && !indexed) continue;
                var name = "wrappedReference" + nextIndex;
                var reference = new LocalVariable(name, new Register(null, name), field.FieldType);
                method.Locals.Add(reference);
                var read = new Instruction(nextIndex++, OpCode.Move, reference, new FieldReference(field, root, field.Offset));
                block.Instructions.Insert(block.Instructions.IndexOf(instruction), read);
                foreach (var branch in graph.Instructions)
                for (var s = 0; s < branch.Operands.Count; s++)
                    if (ReferenceEquals(branch.Operands[s], instruction)) branch.SetOperand(s, read);
                memory.Base = reference;
                instruction.SetOperand(slot, memory);
                changed = true;
            }
        }
        return changed;
    }

    private static long FieldSize(FieldAnalysisContext field) => !field.FieldType.IsValueType ? 8
        : TypeSizes.UnboxedSize(field.FieldType.IsEnumType ? field.FieldType.EnumUnderlyingType ?? field.FieldType : field.FieldType, 8);

    // the one instance field at offset 0 of a non-generic struct: a reference or a scalar (not a nested struct)
    private static FieldAnalysisContext? FirstField(TypeAnalysisContext type)
    {
        if (FirstReferenceField(type) is { } reference) return reference;
        if (!type.IsValueType || type.IsEnumType || TypeSizes.IsScalarValueType(type) || type.HasAnyGenericParameters()
            || type is GenericInstanceTypeAnalysisContext or ByRefTypeAnalysisContext or PointerTypeAnalysisContext
                or RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext) return null;
        var first = type.Fields.Where(f => !f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0 && f.Offset == 0).ToList();
        return first is [var only] && only.FieldType.IsValueType && TypeSizes.IsScalarValueType(only.FieldType)
            && only.FieldType.FullName is not ("System.Single" or "System.Double") ? only : null;
    }

    // the instance field at offset 0 of a non-generic struct when it is a reference (class, array or string)
    private static FieldAnalysisContext? FirstReferenceField(TypeAnalysisContext type)
    {
        if (!type.IsValueType || type.IsEnumType || TypeSizes.IsScalarValueType(type) || type.HasAnyGenericParameters()
            || type is GenericInstanceTypeAnalysisContext or ByRefTypeAnalysisContext or PointerTypeAnalysisContext
                or RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext) return null;
        var fields = type.Fields.Where(f => !f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0 && f.Offset >= 0).ToList();
        var first = fields.Where(f => f.Offset == 0).ToList();
        if (first is not [var only] || only.FieldType.IsValueType || only.FieldType is PointerTypeAnalysisContext or ByRefTypeAnalysisContext
            || only.FieldType.HasAnyGenericParameters()) return null;
        return only;
    }

    // A zero-extending load narrower than a scalar array element, inside it (little-endian bytes): ldrb w8, [x8, #0x20] of a
    // ushort[] element is (byte)arr[i], ldrb [x8, #0x21] is (byte)(arr[i] >> 8). Returns the instructions computing the narrow
    // part into a new local (to be converted into the load's destination), or null.
    public static List<Instruction>? NarrowElementLoad(MethodAnalysisContext method, Instruction load, LocalVariable array,
        TypeAnalysisContext element, IOperand index, long inner, int width, ref int nextIndex, out LocalVariable? part,
        out TypeAnalysisContext? narrowType)
    {
        part = null; narrowType = null;
        var system = method.AppContext.SystemTypes;
        var storage = element.IsEnumType ? element.EnumUnderlyingType : element;
        TypeAnalysisContext? unsignedType = storage?.FullName switch
        {
            "System.Int16" or "System.UInt16" or "System.Char" => system.SystemUInt16Type,
            "System.Int32" or "System.UInt32" => system.SystemUInt32Type,
            "System.Int64" or "System.UInt64" => system.SystemUInt64Type,
            _ => null,
        };
        if (storage == null || unsignedType == null || width is not (1 or 2 or 4) || inner < 0
            || inner + width > TypeSizes.UnboxedSize(unsignedType, 8) || width >= TypeSizes.UnboxedSize(unsignedType, 8)
            || !UnsignedLoad(method.AppContext, load.NativeAddress)) return null;
        if (load.Operands[0] is not LocalVariable destination
            || destination.Type != null && destination.Type.FullName is not ("System.Byte" or "System.UInt16" or "System.UInt32"
                or "System.Int32" or "System.Int64" or "System.UInt64" or "System.SByte" or "System.Int16" or "System.Boolean")) return null;
        var counter = nextIndex;
        LocalVariable Temp(string stem, TypeAnalysisContext type)
        {
            var name = stem + counter;
            var local = new LocalVariable(name, new Register(null, name), type);
            method.Locals.Add(local);
            return local;
        }
        var prefix = new List<Instruction>();
        var whole = Temp("narrowElementWhole", storage);
        prefix.Add(new Instruction(counter++, OpCode.Move, whole, new ArrayAccess(array, index)));
        var bits = Temp("narrowElementBits", unsignedType);
        prefix.Add(new Instruction(counter++, OpCode.NumericConvert, bits, unsignedType, storage, whole));
        IOperand shifted = bits;
        if (inner > 0)
        {
            var s = Temp("narrowElementShifted", unsignedType);
            prefix.Add(new Instruction(counter++, OpCode.ShiftRightUnsigned, s, bits, new Immediate(inner * 8)));
            shifted = s;
        }
        narrowType = width switch { 1 => system.SystemByteType, 2 => system.SystemUInt16Type, _ => system.SystemUInt32Type };
        part = Temp("narrowElementPart", narrowType);
        prefix.Add(new Instruction(counter++, OpCode.NumericConvert, part, narrowType, unsignedType, shifted));
        nextIndex = counter;
        return prefix;
    }

    // A zero-extending load of `width` bytes at byte `inner` of an integral field (little-endian): the field's value shifted and
    // narrowed - the prefix computing it into a new local. The load is then ConvertLoad'ed (or its source replaced when the
    // load feeds a store directly).
    public static List<Instruction>? NarrowFieldLoad(MethodAnalysisContext method, Instruction load, FieldReference field,
        long inner, int width, ref int nextIndex, out LocalVariable? part, out TypeAnalysisContext? narrowType)
    {
        part = null; narrowType = null;
        var system = method.AppContext.SystemTypes;
        var storage = field.Field.FieldType.IsEnumType ? field.Field.FieldType.EnumUnderlyingType : field.Field.FieldType;
        TypeAnalysisContext? unsignedType = storage?.FullName switch
        {
            "System.Int16" or "System.UInt16" or "System.Char" => system.SystemUInt16Type,
            "System.Int32" or "System.UInt32" => system.SystemUInt32Type,
            "System.Int64" or "System.UInt64" => system.SystemUInt64Type,
            _ => null,
        };
        if (storage == null || unsignedType == null || width is not (1 or 2 or 4) || inner < 0
            || inner + width > TypeSizes.UnboxedSize(unsignedType, 8) || !UnsignedLoad(method.AppContext, load.NativeAddress)) return null;
        if (load.Operands[0] is LocalVariable destination && destination.Type != null && destination.Type.FullName is not ("System.Byte"
                or "System.UInt16" or "System.UInt32" or "System.Int32" or "System.Int64" or "System.UInt64" or "System.SByte"
                or "System.Int16" or "System.Boolean")) return null;
        var counter = nextIndex;
        LocalVariable Temp(string stem, TypeAnalysisContext type)
        {
            var name = stem + counter;
            var local = new LocalVariable(name, new Register(null, name), type);
            method.Locals.Add(local);
            return local;
        }
        var prefix = new List<Instruction>();
        var whole = Temp("narrowFieldWhole", storage);
        prefix.Add(new Instruction(counter++, OpCode.Move, whole, field));
        var bits = Temp("narrowFieldBits", unsignedType);
        prefix.Add(new Instruction(counter++, OpCode.NumericConvert, bits, unsignedType, storage, whole));
        IOperand shifted = bits;
        if (inner > 0)
        {
            var s = Temp("narrowFieldShifted", unsignedType);
            prefix.Add(new Instruction(counter++, OpCode.ShiftRightUnsigned, s, bits, new Immediate(inner * 8)));
            shifted = s;
        }
        narrowType = width switch { 1 => system.SystemByteType, 2 => system.SystemUInt16Type, _ => system.SystemUInt32Type };
        part = Temp("narrowFieldPart", narrowType);
        prefix.Add(new Instruction(counter++, OpCode.NumericConvert, part, narrowType, unsignedType, shifted));
        nextIndex = counter;
        return prefix;
    }

    // (gap-typetail r7) A store of the low `width` bytes of an integer register at byte `inner` of a wider integral field (str w9,
    // [elem + 0x20] into BTL_ACTION_PARAM.raw, a long): the other bytes keep their value - field = (field & ~(mask << 8*inner)) |
    // ((ulong)(narrow)value << 8*inner), computed in front of the store, which then writes the whole field.
    public static List<Instruction>? NarrowFieldStore(MethodAnalysisContext method, Instruction store, FieldReference field,
        long inner, int width, ref int nextIndex)
        => NarrowStore(method, store, () => new FieldReference(field.Field, field.Local, field.Offset) { Parent = field.Parent },
            field.Field.FieldType, inner, width, ref nextIndex, []);

    // the same into an array element of an integral type, or into the sole integral field of a wrapper element (arr[i].raw)
    public static List<Instruction>? NarrowElementStore(MethodAnalysisContext method, Instruction store, LocalVariable array,
        TypeAnalysisContext element, IOperand index, long inner, int width, ref int nextIndex)
    {
        if (element.IsEnumType || TypeSizes.IsScalarValueType(element))
            return NarrowStore(method, store, () => new ArrayAccess(array, index), element, inner, width, ref nextIndex, []);
        if (!element.IsValueType || element.HasAnyGenericParameters()
            || element.Fields.Where(f => !f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0).ToArray() is not [{ Offset: 0 } sole]
            || !(sole.FieldType.IsEnumType || TypeSizes.IsScalarValueType(sole.FieldType))) return null;
        var name = "narrowStoreElement" + nextIndex;
        var elementRef = new LocalVariable(name, new Register(null, name), new ByRefTypeAnalysisContext(element));
        var head = new List<Instruction> { new(nextIndex++, OpCode.Move, elementRef, new AddressOf(new ArrayAccess(array, index))) };
        var result = NarrowStore(method, store, () => new FieldReference(sole, elementRef, 0), sole.FieldType, inner, width, ref nextIndex, head);
        if (result != null) method.Locals.Add(elementRef);
        return result;
    }

    private static List<Instruction>? NarrowStore(MethodAnalysisContext method, Instruction store, Func<IOperand> target,
        TypeAnalysisContext fieldType, long inner, int width, ref int nextIndex, List<Instruction> head)
    {
        var system = method.AppContext.SystemTypes;
        var storage = fieldType.IsEnumType ? fieldType.EnumUnderlyingType : fieldType;
        TypeAnalysisContext? unsignedType = storage?.FullName switch
        {
            "System.Int16" or "System.UInt16" or "System.Char" => system.SystemUInt16Type,
            "System.Int32" or "System.UInt32" => system.SystemUInt32Type,
            "System.Int64" or "System.UInt64" => system.SystemUInt64Type,
            _ => null,
        };
        if (storage == null || unsignedType == null || width is not (1 or 2 or 4) || inner < 0
            || inner + width > TypeSizes.UnboxedSize(unsignedType, 8)
            || store.Operands[1] is not LocalVariable { Type: { } valueType } value
            || valueType.FullName is not ("System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16" or "System.Int32"
                or "System.UInt32" or "System.Int64" or "System.UInt64")) return null;
        var counter = nextIndex;
        LocalVariable Temp(string stem, TypeAnalysisContext type)
        {
            var name = stem + counter;
            var local = new LocalVariable(name, new Register(null, name), type);
            method.Locals.Add(local);
            return local;
        }
        var narrowType = width switch { 1 => system.SystemByteType, 2 => system.SystemUInt16Type, _ => system.SystemUInt32Type };
        var bitsWide = TypeSizes.UnboxedSize(unsignedType, 8) * 8;
        var mask = (width == 8 ? ulong.MaxValue : (1UL << (width * 8)) - 1) << (int)(inner * 8);
        var keep = bitsWide == 64 ? ~mask : ~mask & ((1UL << (int)bitsWide) - 1);
        var prefix = new List<Instruction>(head);
        var whole = Temp("narrowStoreWhole", storage);
        prefix.Add(new Instruction(counter++, OpCode.Move, whole, target()));
        var bits = Temp("narrowStoreBits", unsignedType);
        prefix.Add(new Instruction(counter++, OpCode.NumericConvert, bits, unsignedType, storage, whole));
        var kept = Temp("narrowStoreKept", unsignedType);
        prefix.Add(new Instruction(counter++, OpCode.And, kept, bits, new Immediate(unchecked((long)keep))));
        var part = Temp("narrowStorePart", narrowType);
        prefix.Add(new Instruction(counter++, OpCode.NumericConvert, part, narrowType, valueType, value));
        var widened = Temp("narrowStoreWide", unsignedType);
        prefix.Add(new Instruction(counter++, OpCode.NumericConvert, widened, unsignedType, narrowType, part));
        IOperand placed = widened;
        if (inner > 0)
        {
            var moved = Temp("narrowStoreShifted", unsignedType);
            prefix.Add(new Instruction(counter++, OpCode.ShiftLeft, moved, widened, new Immediate(inner * 8)));
            placed = moved;
        }
        var merged = Temp("narrowStoreMerged", unsignedType);
        prefix.Add(new Instruction(counter++, OpCode.Or, merged, kept, placed));
        var result = Temp("narrowStoreValue", storage);
        prefix.Add(new Instruction(counter++, OpCode.NumericConvert, result, storage, unsignedType, merged));
        store.SetOperands(target(), result);
        store.NativeWriteSize = 0;
        nextIndex = counter;
        return prefix;
    }

    // the load becomes destination = (T)part (zero extension, as ldrb/ldrh/ldr w do)
    public static void ConvertLoad(MethodAnalysisContext method, Instruction load, LocalVariable part, TypeAnalysisContext narrowType)
    {
        if (load.Operands[0] is not LocalVariable destination)
        {
            load.SetOperand(1, part);
            load.NativeReadSize = 0;
            return;
        }
        var target = destination.Type ?? method.AppContext.SystemTypes.SystemUInt32Type;
        destination.Type ??= target;
        load.OpCode = OpCode.NumericConvert;
        load.SetOperands(destination, target, narrowType, part);
        load.NativeReadSize = 0;
    }

    // (gap-typetail r5) A W-byte access whose other side is a typed scalar narrower than W, at a leaf of exactly that type whose
    // following bytes up to W are padding (no leaf there): the leaf (a struct copy's 8-byte piece over a 4-byte enum and its
    // padding, this.npadState.attributes = p.attributes in StatueVibration.UpdateState). The padding bytes are no value.
    public static FieldReference? PaddedLeaf(TypeAnalysisContext owner, LocalVariable root, long offset, int width, IOperand other,
        MethodAnalysisContext method, bool storageMatch = false)
    {
        // (gap-memory r18) a zero stored over one leaf and the padding after it (`str xzr, [sp, #0x48]` of a ValueTuple's
        // Item2 enum + 4 padding bytes, the second half of the stp that zeroes the tuple before its constructor): the leaf = 0
        if (other is Immediate { Value: 0 } && ZeroPaddedLeaf(owner, root, offset, width, method) is { } zeroed) return zeroed;
        if (other is not LocalVariable { Type: { } valueType } || valueType is PointerTypeAnalysisContext or ByRefTypeAnalysisContext) return null;
        var storage = valueType.IsEnumType ? valueType.EnumUnderlyingType : valueType;
        if (storage == null || !TypeSizes.IsScalarValueType(storage)) return null;
        var size = TypeSizes.UnboxedSize(storage, 8);
        if (size <= 0 || size >= width) return null;
        if (NestedFieldAccess.Find(owner, root, offset, (int)size, method) is not { } leaf
            || !(TrivialConstructorRecovery.SameType(leaf.Field.FieldType, valueType) || storageMatch && leaf.Field.FieldType.IsEnumType
                && leaf.Field.FieldType.EnumUnderlyingType is { } underlying && TrivialConstructorRecovery.SameType(underlying, storage))) return null;
        // (gap-memory r21) inside a class (PlayerWork._saveData.topMenuData.selectType): the padding is checked in the innermost
        // struct holding the leaf, at the offset relative to it
        // (each link's offset is its field's offset inside its own container)
        if (storageMatch && !owner.IsValueType && leaf.Parent is { Field.FieldType: { IsValueType: true } container })
        {
            owner = container; offset = leaf.Offset;
        }
        if (ConstantStoreLaneRecovery.LeafRanges(owner) is not { } ranges
            || ranges.Any(r => r.Offset < offset + width && offset + size < r.Offset + r.Size && !(r.Offset == offset && r.Size == size))) return null;
        return leaf;
    }

    // (gap-memory r21) v = zero-extension chain of a narrower integral N (NumericConvert to an unsigned wider / same-size type, each
    // link defined once): N, the first link narrower than v; null when v is no such chain
    public static LocalVariable? UnwidenedValue(LocalVariable value, Dictionary<LocalVariable, List<Instruction>> definitions)
    {
        var current = value; LocalVariable? narrowest = null;
        for (var depth = 0; depth < 4; depth++)
        {
            if (!definitions.TryGetValue(current, out var defs) || defs is not [{ OpCode: OpCode.NumericConvert,
                    Operands: [_, TypeAnalysisContext to, TypeAnalysisContext from, LocalVariable { Type: { } inner } source] }]
                || to.FullName is not ("System.UInt64" or "System.UInt32" or "System.UInt16")
                || !TypeSizes.IsScalarValueType(inner) || inner.FullName is "System.Single" or "System.Double"
                || TypeSizes.UnboxedSize(from, 8) > TypeSizes.UnboxedSize(to, 8) || TypeSizes.UnboxedSize(inner, 8) != TypeSizes.UnboxedSize(from, 8)) break;
            current = source;
            if (current.Type is { } t && TypeSizes.UnboxedSize(t, 8) < TypeSizes.UnboxedSize(value.Type ?? to, 8)) narrowest = current;
        }
        return narrowest != null && TypeSizes.UnboxedSize(current.Type!, 8) == TypeSizes.UnboxedSize(narrowest.Type!, 8) ? current : narrowest;
    }

    // the one integral/enum leaf at `offset` of a value type when everything else in [offset, offset + width) is padding
    private static FieldReference? ZeroPaddedLeaf(TypeAnalysisContext owner, LocalVariable root, long offset, int width, MethodAnalysisContext method)
    {
        if (!owner.IsValueType || owner.IsEnumType || TypeSizes.IsScalarValueType(owner) || width is not (2 or 4 or 8)
            || AddressedStackFieldStoreRecovery.PrivateFrameworkLayout(owner)) return null;
        var ranges = ConstantStoreLaneRecovery.LeafRanges(owner)
            ?? (owner is GenericInstanceTypeAnalysisContext ? AddressedStackFieldStoreRecovery.Layout(owner)?.Leaves : null);
        if (ranges == null || ranges.Where(r => r.Offset < offset + width && r.Offset + r.Size > offset).ToList() is not [var only]
            || only.Offset != offset || only.Size >= width) return null;
        if (NestedFieldAccess.Find(owner, root, offset, (int)only.Size, method) is not { } leaf) return null;
        var type = leaf.Field.FieldType.IsEnumType ? leaf.Field.FieldType.EnumUnderlyingType : leaf.Field.FieldType;
        return type != null && TypeSizes.IsScalarValueType(type) && type.FullName is not ("System.Single" or "System.Double") ? leaf : null;
    }

    // (gap-typetail r5) A struct copied between an array element and another struct of the same type in raw W-byte pieces that
    // cross field boundaries (FieldObjWork.Get: `return arr[i]` of a 68-byte struct as ldr/ldp x from [elem + 0x20 ...] and
    // str/stp x into the hidden return buffer; Set: arr[i] = data from [x19 ...] pieces): one piece is a load into a register
    // whose only use is one store of the same width at the same offset inside the other struct - or one memory-to-memory move.
    // When every leaf field the piece touches lies wholly inside it (padding bytes are not values), the piece is that many leaf
    // copies: the reads stay where the load is (the fields' values then), the writes where the store is. `access` is the
    // element-side instruction (slot 1: it reads the element, slot 0: it writes it); the other side is a base local typed S, S&
    // or S* (the return buffer, a struct parameter, `this` of a struct) at the same offset. Anything else: false, untouched.
    public static bool ElementPieceCopy(MethodAnalysisContext method, Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, Instruction access,
        int slot, LocalVariable array, IOperand index, TypeAnalysisContext element, long component, int width,
        Func<Instruction, Cpp2IL.Core.Graphs.Block?> home, ref int nextIndex, List<Instruction> prefixes)
    {
        if (access.OpCode != OpCode.Move || access.Operands.Count != 2 || width is < 1 or > 16) return false;
        // (gap-memory r18) closed generic elements (ValueTuple<string, ValueID>[]) by their per-instantiation layout
        if ((ConstantStoreLaneRecovery.LeafRanges(element) ?? (element is GenericInstanceTypeAnalysisContext
                && !AddressedStackFieldStoreRecovery.PrivateFrameworkLayout(element)
                ? AddressedStackFieldStoreRecovery.Layout(element)?.Leaves : null)) is not { } ranges) return false;
        var inside = new List<(long Offset, long Size)>();
        foreach (var (o, sz) in ranges.OrderBy(r => r.Offset))
        {
            if (o + sz <= component || o >= component + width) continue;
            if (o < component || o + sz > component + width) return false;
            inside.Add((o, sz));
        }
        if (inside.Count == 0) return false;
        // the other side: [X + component] of exactly `width` bytes, X a struct of the element's type (by value, ref or pointer)
        bool OtherSide(IOperand operand, int nativeWidth, out LocalVariable? root, out TypeAnalysisContext? owner)
        {
            root = null; owner = null;
            if (operand is not MemoryOperand { Index: null, Base: LocalVariable x } memory || memory.Addend != component || nativeWidth != width) return false;
            owner = x.Type switch
            {
                ByRefTypeAnalysisContext r => r.ElementType,
                PointerTypeAnalysisContext p => p.ElementType,
                { IsValueType: true, IsEnumType: false } v => v,
                _ => null,
            };
            if (owner == null || !TrivialConstructorRecovery.SameType(owner, element)) return false;
            root = x;
            return true;
        }
        static bool Mentions(IOperand operand, LocalVariable local) => operand switch
        {
            LocalVariable l => ReferenceEquals(l, local),
            MemoryOperand m => m.Base is { } b && Mentions(b, local) || m.Index is { } x && Mentions(x, local),
            FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Mentions(f.Parent, local),
            AddressOf a => Mentions(a.Target, local),
            ArrayAccess a => ReferenceEquals(a.Array, local) || Mentions(a.Index, local),
            ArrayLength a => ReferenceEquals(a.Array, local),
            _ => false,
        };
        // (r5c) only a frame COPY of another struct local (S = data: the stack copy of a by-value parameter) is a piece source of
        // its own here; a struct built field by field and stored whole in pieces (S.f = ..; arr[k] = S) is
        // ArrayElementPiecewiseCopyRecovery's whole-element store, which stays its job
        bool FrameCopyOfLocal(LocalVariable struct_)
        {
            var writes = graph.Instructions.Where(i => ReferenceEquals(i.Destination, struct_)
                || i.Operands.Count > 0 && i.Operands[0] is FieldReference f && ReferenceEquals(f.Local, struct_)).ToList();
            return writes is [{ OpCode: OpCode.Move, Operands: [_, LocalVariable { Type: { } copiedType } copied] }]
                && !ReferenceEquals(copied, struct_) && TrivialConstructorRecovery.SameType(copiedType, struct_.Type!);
        }
        // the carrying register: defined only by `definition`, read only by `use` (as its value operand)
        bool OnlyCarrier(LocalVariable value, Instruction definition, Instruction use)
        {
            foreach (var i in graph.Instructions)
            {
                if (ReferenceEquals(i, definition))
                {
                    if (i.Operands.Skip(1).Any(o => Mentions(o, value))) return false;
                    continue;
                }
                if (ReferenceEquals(i, use))
                {
                    if (!ReferenceEquals(i.Operands[1], value) || Mentions(i.Operands[0], value)) return false;
                    continue;
                }
                if (i.Operands.Any(o => Mentions(o, value))) return false;
            }
            return true;
        }
        Instruction? partner = null;
        var relays = new List<Instruction>();   // copies between the piece's load and its store (dropped with them)
        LocalVariable? otherRoot; TypeAnalysisContext? otherOwner;
        if (slot == 1)
        {
            if (access.Operands[0] is MemoryOperand)
            {
                if (!OtherSide(access.Operands[0], access.NativeWriteSize, out otherRoot, out otherOwner)) return false;
            }
            else
            {
                if (access.Operands[0] is not LocalVariable carried) return false;
                var uses = graph.Instructions.Where(i => !ReferenceEquals(i, access) && i.Operands.Any(o => Mentions(o, carried))).ToList();
                if (uses is not [{ OpCode: OpCode.Move, Operands.Count: 2 } use] || !OnlyCarrier(carried, access, use)
                    || !OtherSide(use.Operands[0], use.NativeWriteSize, out otherRoot, out otherOwner)) return false;
                partner = use;
            }
        }
        else
        {
            if (access.Operands[1] is MemoryOperand)
            {
                if (!OtherSide(access.Operands[1], access.NativeReadSize, out otherRoot, out otherOwner)) return false;
            }
            // (r5c) the first W bytes of a whole struct VALUE of the element's type (a frame copy recovered as `s = data`, then
            // its first 8 bytes stored at the element's start: FieldObjWork.Set after the stack copy became a struct local)
            else if (access.Operands[1] is LocalVariable { Type: { } valueType } wholeValue && component == 0
                && TrivialConstructorRecovery.SameType(valueType, element) && valueType.IsValueType && !valueType.IsEnumType
                && FrameCopyOfLocal(wholeValue))
            {
                otherRoot = wholeValue; otherOwner = valueType;
            }
            else
            {
                if (access.Operands[1] is not LocalVariable carried) return false;
                var defs = graph.Instructions.Where(i => ReferenceEquals(i.Destination, carried) || i.Operands.Count > 0 && ReferenceEquals(i.Operands[0], carried)).ToList();
                if (defs is not [{ OpCode: OpCode.Move, Operands.Count: 2 } definition] || !OnlyCarrier(carried, definition, access)) return false;
                // (r5c) through plain register / frame-slot copies of the piece (x9 = slot; slot = [x19]: the stack copy of a
                // by-value struct parameter): each local defined once and read only by the next copy
                for (var hop = 0; hop < 4 && definition.Operands[1] is LocalVariable { Type: null } relay && (definition.NativeReadSize == 0 || definition.NativeReadSize == width)
                     && !method.ParameterLocals.Contains(relay); hop++)
                {
                    var relayDefs = graph.Instructions.Where(i => ReferenceEquals(i.Destination, relay) || i.Operands.Count > 0 && ReferenceEquals(i.Operands[0], relay)).ToList();
                    if (relayDefs is not [{ OpCode: OpCode.Move, Operands.Count: 2 } relayDefinition] || !OnlyCarrier(relay, relayDefinition, definition)) break;
                    relays.Add(definition);
                    definition = relayDefinition;
                }
                // (r5c) the register holds the first W bytes of a frame struct of the element's type read narrowly (`ldr x9,
                // [sp, #0x48]` of a stack copy the frame recovery made a whole FIELD_OBJ_SAVE_DATA local): its leaves
                if (definition.Operands[1] is LocalVariable { Type: { } slotType } slotValue && component == 0
                    && definition.NativeReadSize == width && TrivialConstructorRecovery.SameType(slotType, element)
                    && slotType.IsValueType && !slotType.IsEnumType && FrameCopyOfLocal(slotValue))
                { otherRoot = slotValue; otherOwner = slotType; }
                // a WIDER load whose low W bytes are stored (directly, or through a relay that read W bytes of it): HeapFieldStackCopy's
                // whole-struct slot = [x19], then ldr x9, [slot] / str x9, [elem]: the piece is [X + d, X + d + W) (little-endian)
                else if (!OtherSide(definition.Operands[1], definition.NativeReadSize > width ? width : definition.NativeReadSize,
                             out otherRoot, out otherOwner)) return false;
                partner = definition;
            }
        }
        if (partner != null && home(partner) is null) return false;
        var counter = nextIndex;
        var elementName = "arrayElementAddress" + counter;
        var elementAddress = new LocalVariable(elementName, new Register(null, elementName), new ByRefTypeAnalysisContext(element));
        var leaves = new List<(FieldReference Element, FieldReference Other)>();
        foreach (var (o, sz) in inside)
        {
            if (NestedFieldAccess.FindInMemory(element, elementAddress, o, (int)sz, method) is not { } elementLeaf
                || NestedFieldAccess.FindInMemory(otherOwner!, otherRoot!, o, (int)sz, method) is not { } otherLeaf
                || !TrivialConstructorRecovery.SameType(elementLeaf.Field.FieldType, otherLeaf.Field.FieldType)) return false;
            leaves.Add((elementLeaf, otherLeaf));
        }
        method.Locals.Add(elementAddress);
        var reads = new List<Instruction>(); var writes = new List<Instruction>();
        foreach (var (elementLeaf, otherLeaf) in leaves)
        {
            var name = "pieceCopy" + counter;
            var t = new LocalVariable(name, new Register(null, name), elementLeaf.Field.FieldType);
            method.Locals.Add(t);
            var (from, to) = slot == 1 ? (elementLeaf, otherLeaf) : (otherLeaf, elementLeaf);
            reads.Add(new Instruction(counter++, OpCode.Move, t, from));
            writes.Add(new Instruction(counter++, OpCode.Move, to, t));
        }
        var addressOf = new Instruction(counter++, OpCode.Move, elementAddress, new AddressOf(new ArrayAccess(array, index)));
        static void Drop(Instruction i) { i.OpCode = OpCode.Nop; i.SetOperands(); i.NativeReadSize = i.NativeWriteSize = 0; }
        prefixes.Add(addressOf);
        if (partner == null)
        {
            prefixes.AddRange(reads);
            prefixes.AddRange(writes);
        }
        else if (slot == 1)
        {
            prefixes.AddRange(reads);
            var block = home(partner)!;
            block.Instructions.InsertRange(block.Instructions.IndexOf(partner), writes);
            Drop(partner);
        }
        else
        {
            var block = home(partner)!;
            block.Instructions.InsertRange(block.Instructions.IndexOf(partner) + 1, reads);
            Drop(partner);
            foreach (var relay in relays) Drop(relay);
            prefixes.AddRange(writes);
        }
        Drop(access);
        nextIndex = counter;
        return true;
    }

    // LDR (unsigned immediate / register / unscaled) integer with opc = 01: a zero-extending load
    public static bool UnsignedLoad(ApplicationAnalysisContext app, ulong address)
    {
        if (address == 0 || address % 4 != 0) return false;
        byte[]? word;
        if (app.Binary is LibCpp2IL.NintendoSwitch.NsoFile nso) word = nso.ReadOnlyMappedData(address, 4);
        else if (app.Binary.TryMapVirtualAddressToRaw(address, out var raw) && raw >= 0 && raw <= app.Binary.RawLength - 4)
            word = app.Binary.GetRawBinaryContent().Slice((int)raw, 4).ToArray();
        else word = null;
        if (word == null) return false;
        var w = BitConverter.ToUInt32(word, 0);
        return ((w >> 27) & 7) == 7 && ((w >> 26) & 1) == 0 && ((w >> 22) & 3) == 1;
    }
}
