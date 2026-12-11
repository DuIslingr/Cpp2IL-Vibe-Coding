using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) A field of a struct ARRAY element at a constant element, or a scaled index: [arr + c] or [arr + i*size + c]
// with c - 0x20 = k*size + inner (BTL_SICKCONT[] sickCont: ldr w8, [x8, #0x28] = (uint)sickCont[1].raw). The access becomes
//     ref S e = ref arr[i + k];  e.F                       (exactly the field: load or store)
//     (narrow)((unsigned)e.F >> 8*(inner - F.offset))       (an unsigned load inside an integral field; loads only)
// IL's array access does the bounds check IL2CPP always emits before it.
public static class StructArrayFieldRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var system = method.AppContext.SystemTypes;
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        var count = 0;
        var singleDefinitions = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .Where(g => g.Count() == 1).ToDictionary(g => g.Key, g => g.Single());
        LocalVariable Temp(string stem, TypeAnalysisContext type)
        {
            var name = stem + nextIndex;
            var local = new LocalVariable(name, new Register(null, name), type);
            method.Locals.Add(local);
            return local;
        }
        count += WholeElementCopies(graph, singleDefinitions);
        count += ElementPieceCopies(method, graph, (stem, type) => { nextIndex++; return Temp(stem, type); }, () => nextIndex++);
        foreach (var block in graph.Blocks)
        foreach (var access in block.Instructions.ToArray())
        {
            if (access.OpCode != OpCode.Move || access.Operands.Count != 2) continue;
            var slot = access.Operands[0] is MemoryOperand ? 0 : access.Operands[1] is MemoryOperand ? 1 : -1;
            if (slot < 0) continue;
            var width = slot == 0 ? access.NativeWriteSize : access.NativeReadSize;
            if (width is not (1 or 2 or 4 or 8)) continue;
            // (BDSP fork) through an interior pointer p = arr + c0 (a pre-indexed store `str x8, [x20, #0x28]!` then
            // `stur x9, [x20, #-8]`: GET_FUNC_TABLE_ELEM[] tables in the battle handler .cctors): [p + d] is [arr + c0 + d]
            if (access.Operands[slot] is MemoryOperand { Base: LocalVariable interior, Index: null } through && interior.Type is not SzArrayTypeAnalysisContext
                && singleDefinitions.TryGetValue(interior, out var interiorDefinition)
                && interiorDefinition is { OpCode: OpCode.Add, Operands: [_, LocalVariable { Type: SzArrayTypeAnalysisContext } interiorArray, Immediate { Value: >= 0x20 and <= int.MaxValue } interiorOffset] }
                && interiorOffset.Value + through.Addend >= 0x20)
                access.SetOperand(slot, new MemoryOperand(interiorArray, addend: interiorOffset.Value + through.Addend));
            // (gap-memory r21) or p = arr + (i << k) with 1 << k the element size (BattleUnmanagedMem.Free: m_Elems[i].pAddr of the
            // inlined List<ELEM>.get_Item - `add x8, x8, x20, sxtw #4; ldr x8, [x8, #0x20]`): [p + d] is [arr + i*size + d]
            else if (access.Operands[slot] is MemoryOperand { Base: LocalVariable scaledInterior, Index: null } scaledThrough && scaledInterior.Type is not SzArrayTypeAnalysisContext
                && singleDefinitions.TryGetValue(scaledInterior, out var scaledDefinition)
                && scaledDefinition is { OpCode: OpCode.Add, Operands: [_, var addLeft, var addRight] }
                && (addLeft is LocalVariable { Type: SzArrayTypeAnalysisContext } ? (addLeft, addRight) : (addRight, addLeft))
                    is (LocalVariable { Type: SzArrayTypeAnalysisContext { ElementType: { IsValueType: true, IsEnumType: false } elementOfScaled } } scaledArray, LocalVariable shifted)
                && singleDefinitions.TryGetValue(shifted, out var shiftDefinition)
                && shiftDefinition is { OpCode: OpCode.ShiftLeft, Operands: [_, LocalVariable { Type.FullName: "System.Int32" or "System.Int64" or "System.UInt32" or "System.UInt64" } shiftedIndex, Immediate { Value: > 0 and < 16 } shiftAmount] }
                && !TypeSizes.IsScalarValueType(elementOfScaled) && !elementOfScaled.HasAnyGenericParameters() && elementOfScaled is not GenericInstanceTypeAnalysisContext
                && TypeSizes.UnboxedSize(elementOfScaled, 8) == 1L << (int)shiftAmount.Value && scaledThrough.Addend >= 0x20
                // only a READ of exactly one scalar / reference field (the piecewise element copies stay with their own rules)
                && slot == 1 && scaledThrough.Addend - 0x20 < (1L << (int)shiftAmount.Value)
                && elementOfScaled.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0
                    && f.Offset == scaledThrough.Addend - 0x20).ToList() is [var scaledField]
                && (scaledField.FieldType.IsValueType ? TypeSizes.IsScalarValueType(scaledField.FieldType.IsEnumType ? scaledField.FieldType.EnumUnderlyingType ?? scaledField.FieldType : scaledField.FieldType)
                    && TypeSizes.UnboxedSize(scaledField.FieldType.IsEnumType ? scaledField.FieldType.EnumUnderlyingType ?? scaledField.FieldType : scaledField.FieldType, 8) == width : width == 8))
                access.SetOperand(slot, new MemoryOperand(scaledArray, shiftedIndex, scaledThrough.Addend, (int)(1L << (int)shiftAmount.Value)));
            if (access.Operands[slot] is not MemoryOperand { Base: LocalVariable { Type: SzArrayTypeAnalysisContext arrayType } array } memory) continue;
            var element = arrayType.ElementType;
            if (!element.IsValueType || element.IsEnumType || TypeSizes.IsScalarValueType(element)
                || element.HasAnyGenericParameters() || element is GenericInstanceTypeAnalysisContext) continue;
            var size = TypeSizes.UnboxedSize(element, 8);
            if (size <= 0 || memory.Addend < 0x20) continue;
            LocalVariable? index = null;
            if (memory.Index != null)
            {
                if (memory.Index is not LocalVariable { Type.FullName: "System.Int32" or "System.Int64" or "System.UInt32" or "System.UInt64" } scaled
                    || memory.Scale != size) continue;
                index = scaled;
            }
            var rel = memory.Addend - 0x20;
            var k = rel / size; var inner = rel % size;
            // the one instance field containing [inner, inner + width)
            var containers = element.Fields.Where(f => !f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0 && f.Offset >= 0)
                .Select(f => (Field: f, Size: f.FieldType.IsValueType ? TypeSizes.UnboxedSize(f.FieldType.IsEnumType ? f.FieldType.EnumUnderlyingType! : f.FieldType, 8) : 8))
                .Where(f => f.Size > 0 && f.Field.Offset < inner + width && inner < f.Field.Offset + f.Size).ToList();
            if (containers is not [var (field, fieldSize)] || inner < field.Offset) continue;
            var fieldType = field.FieldType.IsEnumType ? field.FieldType.EnumUnderlyingType! : field.FieldType;
            // (BDSP fork) a STORE wider than its field whose extra bytes are padding (no other field there): an 8-byte half of
            // a struct copy into a 4-byte enum field + padding (GET_FUNC_TABLE_ELEM.tokusei) stores the low part
            var padded = slot == 0 && inner == field.Offset && width > fieldSize && inner + width <= size
                && TypeSizes.IsScalarValueType(fieldType) && fieldType.FullName is not ("System.Single" or "System.Double")
                && access.Operands[1] is Immediate or LocalVariable;
            if (inner + width > field.Offset + fieldSize && !padded) continue;
            var exact = inner == field.Offset && width == fieldSize || padded;
            if (!exact)
            {
                // a narrower unsigned LOAD of an integral field (little-endian bytes)
                if (slot != 1 || !TypeSizes.IsScalarValueType(fieldType) || fieldType.FullName is "System.Single" or "System.Double"
                    || !UnsignedLoad(method.AppContext, access.NativeAddress)
                    || access.Operands[0] is not LocalVariable { } narrowTarget
                    || narrowTarget.Type != null && narrowTarget.Type.FullName is not ("System.Byte" or "System.UInt16" or "System.UInt32"
                        or "System.Int32" or "System.Int64" or "System.UInt64" or "System.SByte" or "System.Int16" or "System.Boolean")) continue;
            }
            else if (!TypeSizes.IsScalarValueType(fieldType) && field.FieldType.IsValueType) continue;
            var prefix = new List<Instruction>();
            // the element index: i + k, as Int32
            IOperand final = new Immediate(k);
            if (index != null)
            {
                IOperand i32 = index;
                if (index.Type!.FullName != "System.Int32")
                {
                    var narrow = Temp("structArrayIndex", system.SystemInt32Type);
                    prefix.Add(new Instruction(nextIndex++, OpCode.NumericConvert, narrow, system.SystemInt32Type, index.Type, index));
                    i32 = narrow;
                }
                if (k != 0)
                {
                    var plus = Temp("structArrayIndex", system.SystemInt32Type);
                    prefix.Add(new Instruction(nextIndex++, OpCode.Add, plus, i32, new Immediate(k)));
                    i32 = plus;
                }
                final = i32;
            }
            var elementRef = Temp("structArrayElement", new ByRefTypeAnalysisContext(element));
            prefix.Add(new Instruction(nextIndex++, OpCode.Move, elementRef, new AddressOf(new ArrayAccess(array, final))));
            var fieldRef = new FieldReference(field, elementRef, field.Offset);
            if (padded)
            {
                if (access.Operands[1] is Immediate wide)
                    access.SetOperand(1, new Immediate(fieldSize switch { 1 => (long)(byte)wide.Value, 2 => (long)(ushort)wide.Value, 4 => (long)(int)wide.Value, _ => wide.Value }));
                else
                {
                    var low = Temp("structArrayLow", fieldType);
                    // (gap-memory r22) an untyped value whose every definition is a read of one field type (phi copies of
                    // v.sealCnt in two arms, made after the type fixpoint) is that type
                    if (access.Operands[1] is LocalVariable { Type: null } untyped && !method.ParameterLocals.Contains(untyped)
                        && graph.Instructions.Where(i => i.Destination is LocalVariable d && ReferenceEquals(d, untyped)).ToList() is { Count: > 0 } valueDefinitions
                        && valueDefinitions.All(d => d is { OpCode: OpCode.Move, Operands: [_, FieldReference { Field.FieldType: { } } ] })
                        && valueDefinitions.Select(d => ((FieldReference)d.Operands[1]).Field.FieldType).Distinct().ToList() is [{ IsValueType: true } readType]
                        && TypeSizes.IsScalarValueType(readType))
                        untyped.Type = readType;
                    var from = ((LocalVariable)access.Operands[1]).Type ?? system.SystemInt64Type;
                    prefix.Add(new Instruction(nextIndex++, OpCode.NumericConvert, low, fieldType, from, access.Operands[1]));
                    access.SetOperand(1, low);
                }
            }
            if (exact)
            {
                access.SetOperand(slot, fieldRef);
                if (slot == 0) access.NativeWriteSize = 0; else access.NativeReadSize = 0;
                // (gap-memory r21) this runs after the type fixpoint: an untyped single-definition destination is the field's type
                if (slot == 1 && access.Operands[0] is LocalVariable { Type: null } loaded && singleDefinitions.ContainsKey(loaded)
                    && !method.ParameterLocals.Contains(loaded)) loaded.Type = field.FieldType;
            }
            else
            {
                TypeAnalysisContext? unsignedType = fieldSize switch { 2 => system.SystemUInt16Type, 4 => system.SystemUInt32Type, 8 => system.SystemUInt64Type, _ => null };
                TypeAnalysisContext narrowType = width switch { 1 => system.SystemByteType, 2 => system.SystemUInt16Type, _ => system.SystemUInt32Type };
                if (unsignedType == null) continue;
                var whole = Temp("structArrayWhole", fieldType);
                prefix.Add(new Instruction(nextIndex++, OpCode.Move, whole, fieldRef));
                var bits = Temp("structArrayBits", unsignedType);
                prefix.Add(new Instruction(nextIndex++, OpCode.NumericConvert, bits, unsignedType, fieldType, whole));
                IOperand shifted = bits;
                if (inner > field.Offset)
                {
                    var s = Temp("structArrayShifted", unsignedType);
                    prefix.Add(new Instruction(nextIndex++, OpCode.ShiftRightUnsigned, s, bits, new Immediate((inner - field.Offset) * 8)));
                    shifted = s;
                }
                var part = Temp("structArrayPart", narrowType);
                prefix.Add(new Instruction(nextIndex++, OpCode.NumericConvert, part, narrowType, unsignedType, shifted));
                var destination = (LocalVariable)access.Operands[0];
                var target = destination.Type ?? system.SystemUInt32Type;
                destination.Type ??= target;
                access.OpCode = OpCode.NumericConvert;
                access.SetOperands(destination, target, narrowType, part);
                access.NativeReadSize = 0;
            }
            block.Instructions.InsertRange(block.Instructions.IndexOf(access), prefix);
            foreach (var branch in graph.Instructions)
            for (var s = 0; s < branch.Operands.Count; s++)
                if (ReferenceEquals(branch.Operands[s], access)) branch.SetOperand(s, prefix[0]);
            count++;
        }
        if (count > 0) DeadCodeEliminator.Run(method);
        return count;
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
        // LDR (unsigned immediate / register / unscaled) integer, opc = 01: a zero-extending load
        return ((w >> 27) & 7) == 7 && ((w >> 26) & 1) == 0 && ((w >> 22) & 3) == 1;
    }

    // (BDSP fork) A struct built on the stack and copied into an array element in 8/4-byte pieces that cross its fields
    // (Waza .cctor: GetCombiWazaTypeTableElem { WazaNo waza1, waza2; CombiEffectType effect } stored as an 8-byte and a 4-byte
    // piece loaded from the constructed slot): when the stores into one constant element in one block take every byte of the
    // element from one stack slot of the element type at the same offsets, the element is that struct: arr[k] = slot.
    private static int WholeElementCopies(ISILControlFlowGraph graph, Dictionary<LocalVariable, Instruction> singleDefinitions)
    {
        var count = 0;
        var slots = graph.Instructions.SelectMany(i => i.Operands).OfType<LocalVariable>()
            .Where(l => l.Register.Name.StartsWith("stack_", StringComparison.Ordinal) && l.Type is { IsValueType: true })
            .GroupBy(l => l.Register.Name).ToDictionary(g => g.Key, g => g.First());
        static int? SlotOffset(string name)
        {
            if (!name.StartsWith("stack_", StringComparison.Ordinal)) return null;
            var text = name.Substring(6); var negative = text.StartsWith("-", StringComparison.Ordinal);
            if (negative) text = text.Substring(1);
            return int.TryParse(text, System.Globalization.NumberStyles.AllowHexSpecifier, null, out var v) ? (negative ? -v : v) : null;
        }
        var joined = new List<(Block Block, Instruction Store, LocalVariable Array, long Element, long Inner, int Width, LocalVariable Value)>();
        foreach (var block in graph.Blocks)
        {
            var groups = new Dictionary<(LocalVariable Array, long Element), List<(Instruction Store, long Inner, int Width, int Source)>>();
            foreach (var store in block.Instructions)
            {
                if (store is not { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable { Type: SzArrayTypeAnalysisContext arrayType } array, Index: null } target, var stored] }
                    || store.NativeWriteSize is not (1 or 2 or 4 or 8)) continue;
                // (gap-memory r18) the piece's load already named by the first field it starts at (`stp x10, x9, [x20, #0x28]` of a
                // Keyframe's m_InTangent+m_OutTangent read as v.m_InTangent - 8 bytes from the slot at that field's offset)
                int? namedSource = stored is FieldReference { Parent: null, Local: { } namedSlot } named && named.Offset >= 0
                    && SlotOffset(namedSlot.Register.Name) is { } namedBase ? namedBase + named.Offset : null;
                if (stored is not LocalVariable value)
                {
                    if (namedSource == null) continue;
                    value = ((FieldReference)stored).Local;
                }
                var element = arrayType.ElementType;
                if (!element.IsValueType || element.IsEnumType || TypeSizes.IsScalarValueType(element) || element.HasAnyGenericParameters()
                    || element is GenericInstanceTypeAnalysisContext || target.Addend < 0x20) continue;
                var size = TypeSizes.UnboxedSize(element, 8);
                if (size <= 8) continue;
                // the stored value: a load of the same width from a stack slot
                int? source = namedSource ?? SlotOffset(value.Register.Name);
                if (source == null && namedSource == null && singleDefinitions.TryGetValue(value, out var load) && load is { OpCode: OpCode.Move, Operands: [_, LocalVariable loaded] }
                    && (load.NativeReadSize == store.NativeWriteSize || load.NativeReadSize == 0)) source = SlotOffset(loaded.Register.Name);
                // (gap-memory r22) a value joined from several arms, each a whole copy of a stack slot of the element type read from
                // its start (BattleViewSystem.StartSetup: m_effectBallInfo[3] = GetBallInfo(..) in a tail shared by two arms - the
                // 8-byte prefix of the element stored from a phi of two struct locals): the value IS a copy of the element type,
                // so the piece is the fields it holds, read from the value
                if (source == null && namedSource == null && !singleDefinitions.ContainsKey(value)
                    && (value.Type == null || TrivialConstructorRecovery.SameType(value.Type, element)))
                {
                    var definitions = graph.Instructions.Where(i => i.Destination is LocalVariable d && ReferenceEquals(d, value)).ToList();
                    if (definitions.Count >= 2 && definitions.All(d => d is { OpCode: OpCode.Move, Operands: [_, LocalVariable { Type: { } slotType } whole] }
                            && SlotOffset(whole.Register.Name) != null && TrivialConstructorRecovery.SameType(slotType, element)
                            && (d.NativeReadSize == store.NativeWriteSize || d.NativeReadSize == 0)))
                        joined.Add((block, store, array, (target.Addend - 0x20) / size, (target.Addend - 0x20) % size, store.NativeWriteSize, value));
                    continue;
                }
                if (source == null) continue;
                var key = (array, (target.Addend - 0x20) / size);
                if (!groups.TryGetValue(key, out var list)) groups[key] = list = [];
                list.Add((store, (target.Addend - 0x20) % size, store.NativeWriteSize, source.Value));
            }
            foreach (var ((array, k), pieces) in groups)
            {
                var element = ((SzArrayTypeAnalysisContext)array.Type!).ElementType;
                var size = (int)TypeSizes.UnboxedSize(element, 8);
                var bases = pieces.Select(p => p.Source - p.Inner).Distinct().ToList();
                if (bases.Count != 1 || !slots.TryGetValue(bases[0] < 0 ? "stack_-" + (-bases[0]).ToString("X") : "stack_" + bases[0].ToString("X"), out var slot)
                    || !TrivialConstructorRecovery.SameType(slot.Type, element)) continue;
                var covered = new bool[size];
                foreach (var p in pieces) for (var b = p.Inner; b < p.Inner + p.Width && b < size; b++) covered[b] = true;
                // every byte of every field (padding may stay uncovered)
                var fieldBytes = element.Fields.Where(f => !f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0 && f.Offset >= 0)
                    .SelectMany(f => Enumerable.Range(f.Offset, (int)(f.FieldType.IsValueType ? TypeSizes.UnboxedSize(f.FieldType.IsEnumType ? f.FieldType.EnumUnderlyingType! : f.FieldType, 8) : 8)));
                if (fieldBytes.Any(b => b >= size || !covered[b]))
                {
                    // not the whole element here (another piece is already a field store): each piece becomes copies of the
                    // fields it holds, field by field from the source slot (fields wholly inside it; the rest is padding)
                    foreach (var piece in pieces)
                    {
                        var inside = element.Fields.Where(f => !f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0 && f.Offset >= 0)
                            .Select(f => (Field: f, Size: (int)(f.FieldType.IsValueType ? TypeSizes.UnboxedSize(f.FieldType.IsEnumType ? f.FieldType.EnumUnderlyingType! : f.FieldType, 8) : 8)))
                            .Where(f => f.Field.Offset < piece.Inner + piece.Width && piece.Inner < f.Field.Offset + f.Size).ToList();
                        if (inside.Count == 0 || inside.Any(f => f.Field.Offset < piece.Inner || f.Field.Offset + f.Size > piece.Inner + piece.Width)) continue;
                        var at = block.Instructions.IndexOf(piece.Store);
                        if (at < 0) continue;
                        var moves = new List<Instruction>();
                        var elementName = "structArrayPieceElement" + piece.Store.Index;
                        var elementRef = new LocalVariable(elementName, new Register(null, elementName), new ByRefTypeAnalysisContext(element));
                        moves.Add(new Instruction(piece.Store.Index, OpCode.Move, elementRef, new AddressOf(new ArrayAccess(array, new Immediate(k)))));
                        foreach (var (field, _) in inside)
                        {
                            var name = "structArrayPieceField" + piece.Store.Index + "_" + field.Offset;
                            var value = new LocalVariable(name, new Register(null, name), field.FieldType);
                            moves.Add(new Instruction(piece.Store.Index, OpCode.Move, value, new FieldReference(field, slot, field.Offset)));
                            moves.Add(new Instruction(piece.Store.Index, OpCode.Move, new FieldReference(field, elementRef, field.Offset), value));
                        }
                        block.Instructions.RemoveAt(at);
                        block.Instructions.InsertRange(at, moves);
                        count++;
                    }
                    continue;
                }
                var first = pieces[0].Store;
                first.SetOperands(new ArrayAccess(array, new Immediate(k)), slot);
                first.NativeWriteSize = 0;
                foreach (var other in pieces.Skip(1)) { other.Store.OpCode = OpCode.Nop; other.Store.SetOperands(); other.Store.NativeWriteSize = 0; }
                count++;
            }
        }
        foreach (var (block, store, array, k, inner, width, value) in joined)
        {
            var element = ((SzArrayTypeAnalysisContext)array.Type!).ElementType;
            var inside = element.Fields.Where(f => !f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0 && f.Offset >= 0)
                .Select(f => (Field: f, Size: (int)(f.FieldType.IsValueType ? TypeSizes.UnboxedSize(f.FieldType.IsEnumType ? f.FieldType.EnumUnderlyingType! : f.FieldType, 8) : 8)))
                .Where(f => f.Field.Offset < inner + width && inner < f.Field.Offset + f.Size).ToList();
            if (inside.Count == 0 || inside.Any(f => f.Field.Offset < inner || f.Field.Offset + f.Size > inner + width)) continue;
            var at = block.Instructions.IndexOf(store);
            if (at < 0) continue;
            value.Type ??= element;
            var elementName = "structArrayPieceElement" + store.Index;
            var elementRef = new LocalVariable(elementName, new Register(null, elementName), new ByRefTypeAnalysisContext(element));
            var moves = new List<Instruction> { new(store.Index, OpCode.Move, elementRef, new AddressOf(new ArrayAccess(array, new Immediate(k)))) };
            foreach (var (field, _) in inside)
            {
                var name = "structArrayPieceField" + store.Index + "_" + field.Offset;
                var piece = new LocalVariable(name, new Register(null, name), field.FieldType);
                moves.Add(new Instruction(store.Index, OpCode.Move, piece, new FieldReference(field, value, field.Offset)));
                moves.Add(new Instruction(store.Index, OpCode.Move, new FieldReference(field, elementRef, field.Offset), piece));
            }
            block.Instructions.RemoveAt(at);
            block.Instructions.InsertRange(at, moves);
            count++;
        }
        return count;
    }

    // (gap-g1) A struct array element copied to or from another struct in register-sized pieces, each piece spanning several
    // fields (FieldEncount.FieldEncount_Check: enc_data[TIME_ENC_1] = data.day[0] for a 12-byte MonsLv is
    // `ldr x8, [src, #0x20]; ldr w10, [src, #0x28]; str x8, [dst, #0x38]; str w10, [dst, #0x40]` - the 8-byte piece holds maxlv
    // and minlv, so no single field names it; PofinManager.Start: this.color = colors[0] as `ldr x9, [arr, #0x20]; str x9,
    // [this, #0x98]`). A load of width w from a struct location - an element [arr + 0x20 + k*size + inner] (or a scaled index)
    // or a struct-typed field of an object - whose value has that one definition and is only stored, with the same width, at
    // the same inner offset of another location of the same struct type (one of the two an array element, unless the copy is
    // one memory-to-memory instruction) becomes one field
    // read per field the piece holds (all wholly inside it; the rest is padding) at the load, and one field write per field at
    // each store: the values are read where the native code reads them, so nothing between the load and the store can change
    // what is copied.
    private sealed record PieceLocation(TypeAnalysisContext Element, long Inner, LocalVariable? Array, long K, LocalVariable? Index,
        FieldReference? StructField, LocalVariable? Root);

    private static int ElementPieceCopies(MethodAnalysisContext method, ISILControlFlowGraph graph,
        Func<string, TypeAnalysisContext, LocalVariable> temp, Func<int> next)
    {
        var count = 0;
        var system = method.AppContext.SystemTypes;
        var definitionCounts = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.Count());
        foreach (var block in graph.Blocks)
        foreach (var load in block.Instructions.ToArray())
        {
            if (load is not { OpCode: OpCode.Move, Operands: [var destination, var source] } || load.NativeReadSize is not (2 or 4 or 8 or 16)) continue;
            var width = load.NativeReadSize;
            // (a piece READ already named as the whole struct field - BUIWazaList.Initialize's colors[0] = _ppColorNormal - is left to
            // the whole-copy passes after this one, which rebuild it as one struct copy)
            if (source is not MemoryOperand || Locate(method, source, width) is not { } from) continue;
            if (PieceFields(from.Element, from.Inner, width) is not { } inside) continue;
            // copied memory to memory in one instruction (the piece's temporary coalesced away)
            if (destination is MemoryOperand or FieldReference)
            {
                // (here also object to object: Demo_Trade.Main's evolve.TradeAfter_RealPokeParam = FriendPokeParam, whose 8-byte
                // piece at +8 holds isTeam and teamIndex)
                if (load.NativeWriteSize != width || Locate(method, destination, width) is not { } direct || direct.Inner != from.Inner
                    || !TrivialConstructorRecovery.SameType(direct.Element, from.Element)) continue;
                var copy = new List<Instruction>();
                var copyFrom = StructReference(from, copy, system, temp, next);
                var copyTo = StructReference(direct, copy, system, temp, next);
                foreach (var field in inside)
                {
                    var piece = temp("structArrayPiece", field.FieldType);
                    copy.Add(new Instruction(next(), OpCode.Move, piece, copyFrom(field)));
                    copy.Add(new Instruction(next(), OpCode.Move, copyTo(field), piece));
                }
                Replace(graph, block, load, copy);
                count++;
                continue;
            }
            if (destination is not LocalVariable value || load.NativeWriteSize != 0) continue;
            if (method.ParameterLocals.Contains(value) || value.IsThis || definitionCounts.GetValueOrDefault(value) != 1) continue;
            var uses = graph.Instructions.Where(i => !ReferenceEquals(i, load) && i.Operands.Any(o => MentionsLocal(o, value))).ToList();
            if (uses.Count == 0) continue;
            var stores = new List<(Instruction Store, Block Block, PieceLocation To)>();
            foreach (var use in uses)
            {
                if (use is not { OpCode: OpCode.Move, Operands: [var target and (MemoryOperand or FieldReference), LocalVariable stored] } || !ReferenceEquals(stored, value)
                    || use.NativeWriteSize != width || Locate(method, target, width) is not { } to || to.Inner != from.Inner
                    || from.Array == null && to.Array == null
                    || !TrivialConstructorRecovery.SameType(to.Element, from.Element)
                    || graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(use)) is not { } useBlock) { stores.Clear(); break; }
                stores.Add((use, useBlock, to));
            }
            if (stores.Count == 0 || stores.Count != uses.Count) continue;
            // the reads, at the load
            var reads = new List<Instruction>();
            var sourceAt = StructReference(from, reads, system, temp, next);
            var values = new List<(FieldAnalysisContext Field, LocalVariable Value)>();
            foreach (var field in inside)
            {
                var piece = temp("structArrayPiece", field.FieldType);
                reads.Add(new Instruction(next(), OpCode.Move, piece, sourceAt(field)));
                values.Add((field, piece));
            }
            Replace(graph, block, load, reads);
            // the writes, at each store
            foreach (var (store, storeBlock, to) in stores)
            {
                var writes = new List<Instruction>();
                var targetAt = StructReference(to, writes, system, temp, next);
                foreach (var (field, piece) in values)
                    writes.Add(new Instruction(next(), OpCode.Move, targetAt(field), piece));
                Replace(graph, storeBlock, store, writes);
            }
            count++;
        }
        return count;
    }

    // [arr + c] / [arr + i*size + c] into a non-generic struct array: the element (constant k, or index i + k) and the offset in
    // it; or [obj + c] inside a field of a non-generic struct type of a heap object
    private static PieceLocation? Locate(MethodAnalysisContext method, IOperand operand, int width)
    {
        static bool PlainStruct(TypeAnalysisContext type) => type.IsValueType && !type.IsEnumType && !TypeSizes.IsScalarValueType(type)
            && !type.HasAnyGenericParameters() && type is not GenericInstanceTypeAnalysisContext && TypeSizes.UnboxedSize(type, 8) > 0;
        // a struct-typed field already named by the piece's start (the first piece of `this.color = colors[0]` read as a store
        // of the whole Color, 8 of its 16 bytes)
        if (operand is FieldReference named)
            return PlainStruct(named.Field.FieldType) && TypeSizes.UnboxedSize(named.Field.FieldType, 8) > width
                ? new(named.Field.FieldType, 0, null, 0, null, named, named.Local) : null;
        if (operand is not MemoryOperand memory || memory.Base is not LocalVariable root) return null;
        if (root.Type is SzArrayTypeAnalysisContext arrayType)
        {
            var element = arrayType.ElementType;
            if (!PlainStruct(element) || memory.Addend < 0x20) return null;
            var size = TypeSizes.UnboxedSize(element, 8);
            LocalVariable? index = null;
            if (memory.Index != null)
            {
                if (memory.Index is not LocalVariable { Type.FullName: "System.Int32" or "System.Int64" or "System.UInt32" or "System.UInt64" } scaled
                    || memory.Scale != size) return null;
                index = scaled;
            }
            var rel = memory.Addend - 0x20;
            return new(element, rel % size, root, rel / size, index, null, null);
        }
        // a struct field of an object: the one field whose storage holds the whole piece, of a struct type
        if (memory.Index != null || root.Type is not { IsValueType: false } owner
            || owner is ByRefTypeAnalysisContext or PointerTypeAnalysisContext or RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext
            || owner.HasAnyGenericParameters()) return null;
        for (var type = owner; type != null; type = type.BaseType)
        {
            if (type is GenericInstanceTypeAnalysisContext) return null;
            foreach (var field in type.Fields)
            {
                if (field.IsStatic || (field.Attributes & FieldAttributes.Literal) != 0 || field.Offset < 0x10 || !PlainStruct(field.FieldType)) continue;
                var size = TypeSizes.UnboxedSize(field.FieldType, 8);
                if (memory.Addend < field.Offset || memory.Addend + width > field.Offset + size) continue;
                return new(field.FieldType, memory.Addend - field.Offset, null, 0, null, new FieldReference(field, root, field.Offset), root);
            }
        }
        return null;
    }

    // the instance fields a piece [inner, inner + width) of the element holds: every field it touches wholly inside it, and
    // more than one field or one field plus padding (exactly one field is a plain field access, done by the main rule)
    private static List<FieldAnalysisContext>? PieceFields(TypeAnalysisContext element, long inner, int width)
    {
        var size = TypeSizes.UnboxedSize(element, 8);
        if (inner + width > size) return null;
        var touched = element.Fields.Where(f => !f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0 && f.Offset >= 0)
            .Select(f => (Field: f, Size: f.FieldType.IsValueType ? TypeSizes.UnboxedSize(f.FieldType.IsEnumType ? f.FieldType.EnumUnderlyingType! : f.FieldType, 8) : 8))
            .Where(f => f.Field.Offset < inner + width && inner < f.Field.Offset + f.Size).ToList();
        if (touched.Count == 0 || touched.Any(f => f.Size <= 0 || f.Field.Offset < inner || f.Field.Offset + f.Size > inner + width)) return null;
        if (touched is [var only] && only.Field.Offset == inner && only.Size == width) return null;
        // padding only where no field is (an overlapping union layout is not a piece copy)
        var covered = new bool[width];
        foreach (var (field, fieldSize) in touched)
            for (var b = field.Offset - inner; b < field.Offset - inner + fieldSize; b++)
            {
                if (covered[b]) return null;
                covered[b] = true;
            }
        return touched.Select(f => f.Field).ToList();
    }

    // where the piece's fields are: ref S e = ref arr[i + k] (the index as Int32), then e.F; or obj.S.F
    private static Func<FieldAnalysisContext, FieldReference> StructReference(PieceLocation at, List<Instruction> into, SystemTypesContext system,
        Func<string, TypeAnalysisContext, LocalVariable> temp, Func<int> next)
    {
        if (at.StructField is { } structField)
            return field => new FieldReference(field, structField.Local, field.Offset)
                { Parent = new FieldReference(structField.Field, structField.Local, structField.Offset) { Parent = structField.Parent } };
        IOperand final = new Immediate(at.K);
        if (at.Index != null)
        {
            IOperand i32 = at.Index;
            if (at.Index.Type!.FullName != "System.Int32")
            {
                var narrow = temp("structArrayIndex", system.SystemInt32Type);
                into.Add(new Instruction(next(), OpCode.NumericConvert, narrow, system.SystemInt32Type, at.Index.Type, at.Index));
                i32 = narrow;
            }
            if (at.K != 0)
            {
                var plus = temp("structArrayIndex", system.SystemInt32Type);
                into.Add(new Instruction(next(), OpCode.Add, plus, i32, new Immediate(at.K)));
                i32 = plus;
            }
            final = i32;
        }
        var elementRef = temp("structArrayElement", new ByRefTypeAnalysisContext(at.Element));
        into.Add(new Instruction(next(), OpCode.Move, elementRef, new AddressOf(new ArrayAccess(at.Array!, final))));
        return field => new FieldReference(field, elementRef, field.Offset);
    }

    private static void Replace(ISILControlFlowGraph graph, Block block, Instruction old, List<Instruction> replacement)
    {
        var at = block.Instructions.IndexOf(old);
        block.Instructions.RemoveAt(at);
        block.Instructions.InsertRange(at, replacement);
        foreach (var branch in graph.Instructions)
        for (var s = 0; s < branch.Operands.Count; s++)
            if (ReferenceEquals(branch.Operands[s], old)) branch.SetOperand(s, replacement[0]);
    }

    private static bool MentionsLocal(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        MemoryOperand m => m.Base is { } b && MentionsLocal(b, local) || m.Index is { } x && MentionsLocal(x, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && MentionsLocal(f.Parent, local),
        AddressOf a => MentionsLocal(a.Target, local),
        ArrayAccess a => ReferenceEquals(a.Array, local) || MentionsLocal(a.Index, local),
        ArrayLength a => ReferenceEquals(a.Array, local),
        _ => false,
    };
}
