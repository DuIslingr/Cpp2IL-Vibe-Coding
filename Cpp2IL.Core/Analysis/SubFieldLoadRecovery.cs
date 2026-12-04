using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) clang tests one bit of an integer field by loading only the byte that holds it:
// `(GameController.push & ButtonMask.ZL) != 0` (bit 9) -> ldrb w8, [static_fields, #0x1D]; tbnz w8, #1 - the field is
// at 0x1C, so no field starts at the address and the read stayed "Unmanaged memory load". A LOAD of width w at byte
// offset d inside an integral field (static, or of a reference-type object) is exactly
//     (narrow_w)((unsigned field) >> 8*d)            (little-endian)
// Only loads: a partial store would need a read-modify-write of the other bytes.
public static class SubFieldLoadRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var system = method.AppContext.SystemTypes;
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        var count = WideLoadExtracts(method, ref nextIndex);
        foreach (var block in graph.Blocks)
        foreach (var load in block.Instructions.ToArray())
        {
            if (load is not { OpCode: OpCode.Move, NativeReadSize: 1 or 2 or 4, Operands: [var loadTarget,
                    MemoryOperand { Index: null, Scale: 0, Base: LocalVariable { Type: { } baseType } root, Addend: > 0 and <= int.MaxValue } memory] })
                continue;
            // (gap-typetail) a load folded straight into a store ([out] = [ref+4]): the part goes through a new local
            // (gap-memory r21) or a field the part is stored into whole ([out] = [ref+4] as high.m_value = ..., SICKCONT.Split32bit)
            var fieldTargetWidth = loadTarget is FieldReference { Field.FieldType: { IsValueType: true } targetType }
                && (targetType.IsEnumType ? targetType.EnumUnderlyingType : targetType) is { } targetScalar && TypeSizes.IsScalarValueType(targetScalar)
                ? TypeSizes.UnboxedSize(targetScalar, 8) : 0;
            if (loadTarget is not (LocalVariable or MemoryOperand) && fieldTargetWidth == 0) continue;
            var destination = loadTarget as LocalVariable;
            var width = load.NativeReadSize;
            // ISIL does not keep LDRSB/LDRSH apart from LDRB/LDRH: read the word, require opc=01 (zero-extending load).
            // (gap-memory r21) a load folded into a store of the same width copies the bytes whatever the extension (SICKCONT
            // .Split32bit: `ldr w8, [x0, #4]; str w8, [x1]`, the move carrying the store's address)
            if (!(loadTarget is MemoryOperand && load.NativeWriteSize == width || fieldTargetWidth == width) && !UnsignedLoad(method.AppContext, load.NativeAddress)) continue;
            if (loadTarget is FieldReference && fieldTargetWidth != width) continue;
            var isStatic = baseType is StaticFieldStorageTypeAnalysisContext;
            var owner = baseType is StaticFieldStorageTypeAnalysisContext storage ? storage.OwnerType : baseType;
            // (gap-typetail) a pointer to a struct: a ref to it, or `this` of the struct's own instance method (BTL_SICKCONT
            // { long raw } getters: ldrb w8, [x0, #1] = (byte)(raw >> 8)). A struct-typed local that is not `this` may be the
            // struct's VALUE in a register, so it stays excluded.
            var structPointer = false;
            if (!isStatic && baseType is ByRefTypeAnalysisContext { ElementType: { IsValueType: true, IsEnumType: false } referent }
                && !TypeSizes.IsScalarValueType(referent))
            { owner = referent; structPointer = true; }
            else if (!isStatic && root.IsThis && owner.IsValueType && !owner.IsEnumType && method.DeclaringType is { } declaring
                && TrivialConstructorRecovery.SameType(declaring, owner))
                structPointer = true;
            if (owner.HasAnyGenericParameters() || owner is GenericInstanceTypeAnalysisContext
                || !isStatic && !structPointer && (owner.IsValueType || owner is SzArrayTypeAnalysisContext or PointerTypeAnalysisContext
                    or ByRefTypeAnalysisContext or RuntimeClassTypeAnalysisContext)) continue;
            FieldAnalysisContext? container = null; var containerOffset = 0L; var ambiguous = false;
            for (var type = owner; type != null; type = isStatic || structPointer ? null : type.BaseType)
            foreach (var field in type.Fields)
            {
                if (field.IsStatic != isStatic || (field.Attributes & FieldAttributes.Literal) != 0 || field.BackingData == null) continue;
                var offset = (long)field.BackingData.FieldOffset;
                var fieldType = field.FieldType.IsEnumType ? field.FieldType.EnumUnderlyingType : field.FieldType;
                var size = fieldType == null || !field.FieldType.IsValueType ? 8 : TypeSizes.UnboxedSize(fieldType, 8);
                if (offset + size <= memory.Addend || offset >= memory.Addend + width) continue;   // disjoint
                if (container != null || offset == memory.Addend) { ambiguous = true; break; }        // a field starts here, or overlap
                container = field; containerOffset = offset;
            }
            if (ambiguous || container == null) continue;
            // (gap-memory r17, e2e boot: NexAssets.Common.LateUpdate) the field is a STRUCT: the integral leaf inside it that holds
            // the bytes (`ldrb w9, [storage, #0x30]; tst w9, #2` = (s_NexInitParam.callDispatch & LATEUPDATE), a 4-byte enum
            // at 0x30 read one byte wide); a byte at the leaf's own start too (no field of the OWNER starts there)
            FieldReference? leafAccess = null;
            if (container.FieldType is { IsValueType: true, IsEnumType: false } structField && !TypeSizes.IsScalarValueType(structField))
            {
                if (LeafAt(structField, memory.Addend - containerOffset, width, 0) is not { } found) continue;
                var (leaf, leafStart, chain) = found;
                leafAccess = new FieldReference(container, root, (int)containerOffset);
                foreach (var (link, linkOffset) in chain) leafAccess = new FieldReference(link, root, (int)linkOffset) { Parent = leafAccess };
                container = leaf; containerOffset += leafStart;
            }
            var storageType = container.FieldType.IsEnumType ? container.FieldType.EnumUnderlyingType : container.FieldType;
            TypeAnalysisContext? unsignedType = storageType?.FullName switch
            {
                "System.Int16" or "System.UInt16" or "System.Char" => system.SystemUInt16Type,
                "System.Int32" or "System.UInt32" => system.SystemUInt32Type,
                "System.Int64" or "System.UInt64" => system.SystemUInt64Type,
                _ => null,
            };
            TypeAnalysisContext? narrowType = width switch { 1 => system.SystemByteType, 2 => system.SystemUInt16Type, _ => system.SystemUInt32Type };
            var delta = memory.Addend - containerOffset;
            if (unsignedType == null || storageType == null || delta < 0 || delta == 0 && leafAccess == null
                || delta + width > TypeSizes.UnboxedSize(unsignedType, 8)) continue;
            if (destination?.Type != null && destination.Type.FullName is not ("System.Byte" or "System.UInt16" or "System.UInt32"
                    or "System.Int32" or "System.Int64" or "System.UInt64" or "System.SByte" or "System.Int16" or "System.Boolean")) continue;
            LocalVariable Temp(string stem, TypeAnalysisContext type)
            {
                var name = stem + nextIndex;
                var local = new LocalVariable(name, new Register(null, name), type);
                method.Locals.Add(local);
                return local;
            }
            var prefixes = new List<Instruction>();
            var whole = Temp("subFieldWhole", storageType);
            prefixes.Add(new Instruction(nextIndex++, OpCode.Move, whole, leafAccess ?? new FieldReference(container, root, (int)containerOffset)));
            var bits = Temp("subFieldBits", unsignedType);
            prefixes.Add(new Instruction(nextIndex++, OpCode.NumericConvert, bits, unsignedType, storageType, whole));
            var shifted = Temp("subFieldShifted", unsignedType);
            prefixes.Add(new Instruction(nextIndex++, OpCode.ShiftRightUnsigned, shifted, bits, new Immediate(delta * 8)));
            var narrow = Temp("subFieldPart", narrowType);
            prefixes.Add(new Instruction(nextIndex++, OpCode.NumericConvert, narrow, narrowType, unsignedType, shifted));
            block.Instructions.InsertRange(block.Instructions.IndexOf(load), prefixes);
            // ldrb/ldrh/ldr w zero-extend into the register.
            if (destination == null)
            {
                load.SetOperand(1, narrow);
                load.NativeReadSize = 0;
            }
            else
            {
                var target = destination.Type ?? system.SystemUInt32Type;
                if (destination.Type == null) destination.Type = target;
                load.OpCode = OpCode.NumericConvert;
                load.SetOperands(destination, target, narrowType, narrow);
                load.NativeReadSize = 0;
            }
            foreach (var branch in graph.Instructions)
            for (var slot = 0; slot < branch.Operands.Count; slot++)
                if (ReferenceEquals(branch.Operands[slot], load)) branch.SetOperand(slot, prefixes[0]);
            count++;
        }
        if (count > 0) DeadCodeEliminator.Run(method);
        return count;
    }

    // (gap-memory r19, e2e boot: PlayerWork.SetWarp) an 8-byte raw read of an object's memory used only to extract one leaf from
    // it: `ldr x10, [x0, #0x7e8]; ubfx x8, x10, #32, #8` - (byte)(piece >> 32) is _transitionLocation.has_value (a Nullable's tail
    // dir / has_value / padding read as one piece of a whole-struct copy). The load L, read by a chain of single-use same-width
    // conversions, at most one constant unsigned shift right by whole bytes s and an And with 0xFF / 0xFFFF / 0xFFFFFFFF, is
    // exactly the scalar leaf of that width at [obj + a + s/8] (a field path through nested structs; the bytes must be the whole
    // leaf): L becomes that leaf's read and the And its widening. NullableFieldReadRecovery then makes a Nullable field read public.
    private static int WideLoadExtracts(MethodAnalysisContext method, ref int nextIndex)
    {
        var graph = method.ControlFlowGraph!;
        var count = 0;
        var defs = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.ToList());
        var uses = new Dictionary<LocalVariable, List<Instruction>>();
        foreach (var instruction in graph.Instructions)
        for (var k = instruction.Destination != null ? 1 : 0; k < instruction.Operands.Count; k++)
            if (instruction.Operands[k] is LocalVariable used) { if (!uses.TryGetValue(used, out var list)) uses[used] = list = []; list.Add(instruction); }
        foreach (var load in graph.Instructions.ToList())
        {
            if (load is not { OpCode: OpCode.Move, NativeReadSize: 8, Operands: [LocalVariable loaded,
                    MemoryOperand { Index: null, Scale: 0, Base: LocalVariable { Type: { IsValueType: false } owner } root, Addend: > 0 and <= int.MaxValue } memory] }
                || owner is SzArrayTypeAnalysisContext or PointerTypeAnalysisContext or ByRefTypeAnalysisContext or RuntimeClassTypeAnalysisContext
                    or StaticFieldStorageTypeAnalysisContext || owner.HasAnyGenericParameters() || owner is GenericInstanceTypeAnalysisContext
                || defs.GetValueOrDefault(loaded)?.Count != 1) continue;
            // the single-use chain from the load to the And
            var current = loaded; long shift = 0; Instruction? and = null;
            var chain = new List<Instruction>();
            for (var hop = 0; hop < 6 && and == null; hop++)
            {
                if (uses.GetValueOrDefault(current) is not [var next] || next.Destination is not LocalVariable produced || defs.GetValueOrDefault(produced)?.Count != 1) break;
                if (next is { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext to, _, LocalVariable] }
                    && to.FullName is "System.UInt64" or "System.Int64") { current = produced; chain.Add(next); continue; }
                if (next is { OpCode: OpCode.ShiftRightUnsigned, Operands: [_, LocalVariable, Immediate { Value: > 0 and < 64 } by] } && shift == 0 && by.Value % 8 == 0)
                { shift = by.Value; current = produced; chain.Add(next); continue; }
                if (next is { OpCode: OpCode.And, Operands: [_, LocalVariable, Immediate { Value: 0xFF or 0xFFFF or 0xFFFFFFFF }] }) { and = next; break; }
                // (gap-memory r20) a truncation to a 1/2/4-byte integer keeps the low bytes as the And does (the X1 half of a
                // PlayableGraph pair argument read as `ldp x0, x1, [this + 0x30]`: (uint)x1 = this._graph.m_Version)
                if (next is { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext narrow, TypeAnalysisContext, LocalVariable] }
                    && narrow.FullName is "System.Byte" or "System.SByte" or "System.UInt16" or "System.Int16" or "System.UInt32" or "System.Int32") { and = next; break; }
                break;
            }
            if (and == null) continue;
            var width = and.OpCode == OpCode.NumericConvert ? (int)TypeSizes.UnboxedSize((TypeAnalysisContext)and.Operands[1], 8)
                : ((Immediate)and.Operands[2]).Value switch { 0xFF => 1, 0xFFFF => 2, _ => 4 };
            if (shift / 8 + width > 8) continue;
            if (NestedFieldAccess.Find(owner, root, memory.Addend + shift / 8, width, method) is not { } leaf) continue;
            var leafType = leaf.Field.FieldType.IsEnumType ? leaf.Field.FieldType.EnumUnderlyingType : leaf.Field.FieldType;
            if (leafType == null || !leaf.Field.FieldType.IsValueType || !TypeSizes.IsScalarValueType(leafType) || TypeSizes.UnboxedSize(leafType, 8) != width
                || leafType.FullName is "System.Single" or "System.Double") continue;
            var name = "wide_leaf_" + nextIndex++;
            var part = new LocalVariable(name, new Register(null, name), leaf.Field.FieldType);
            method.Locals.Add(part);
            load.SetOperands(part, leaf);
            load.NativeReadSize = 0;
            var target = (LocalVariable)and.Destination!;
            var targetType = target.Type ?? method.AppContext.SystemTypes.SystemUInt64Type;
            and.OpCode = OpCode.NumericConvert;
            and.SetOperands(target, targetType, leafType, part);
            // the chain between read only the old piece (single uses): it goes with it
            foreach (var link in chain) { link.OpCode = OpCode.Nop; link.SetOperands(); }
            count++;
        }
        if (count > 0) DeadCodeEliminator.Run(method);
        return count;
    }

    // the scalar leaf of a (non-generic) struct holding [offset, offset + width): the leaf, its start in the struct and the field
    // chain to it (each link with its offset in its own struct); null when the bytes cut leaves, padding or a generic layout
    private static (FieldAnalysisContext Leaf, long Start, List<(FieldAnalysisContext, long)> Chain)? LeafAt(TypeAnalysisContext type, long offset, int width, int depth)
    {
        if (depth > 6 || type.HasAnyGenericParameters() || type is GenericInstanceTypeAnalysisContext) return null;
        foreach (var field in type.Fields)
        {
            if (field.IsStatic || (field.Attributes & FieldAttributes.Literal) != 0) continue;
            var start = (long)field.Offset;
            var fieldType = field.FieldType;
            var size = !fieldType.IsValueType ? 8 : TypeSizes.UnboxedSize(fieldType.IsEnumType ? fieldType.EnumUnderlyingType ?? fieldType : fieldType, 8);
            if (size <= 0 || offset < start || offset + width > start + size) continue;
            if (fieldType.IsValueType && !fieldType.IsEnumType && !TypeSizes.IsScalarValueType(fieldType))
            {
                if (LeafAt(fieldType, offset - start, width, depth + 1) is not { } nested) return null;
                var (leaf, inner, chain) = nested;
                chain.Insert(0, (field, start));
                return (leaf, start + inner, chain);
            }
            return (field, start, [(field, start)]);
        }
        return null;
    }

    private static bool UnsignedLoad(ApplicationAnalysisContext app, ulong address)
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
