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
                if (size <= 0 || memory.Addend < Math.Max(8, size)) continue;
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
