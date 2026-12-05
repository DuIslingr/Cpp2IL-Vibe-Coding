using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-calls r3) A struct of at most 8 bytes passed by value travels in ONE X register, its fields packed little-endian
// (EvData.Aregment { ArgType argType @0; int data @4 } in x1). Native code reads a field straight from the register:
//   cmp w1, #2            the 4-byte field at offset 0 (a 32-bit compare sees bytes 0..3 only)
//   lsr x8, x1, #32       the field at offset 4 that ends the struct (the shift leaves exactly its bytes, zero-extended)
// Both lifted as integer work on the struct-typed value ("Unresolved native aggregate comparison", a conversion of a struct).
// Each becomes a read of that field. Only for structs whose every instance field is an integral / bool / enum scalar inside
// the struct (PackedStructArgumentRecovery.Lanes), and only when the bytes the native instruction sees are exactly one field.
// Runs in SSA form, after typing.
public static class PackedStructLaneRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var system = method.AppContext.SystemTypes;
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        var uses = new Dictionary<LocalVariable, List<Instruction>>();
        foreach (var instruction in graph.Instructions)
            foreach (var source in instruction.Sources.OfType<LocalVariable>())
            {
                if (!uses.TryGetValue(source, out var list)) uses[source] = list = [];
                list.Add(instruction);
            }
        // a register copy of the struct (mov x20, x2 - typed as the integer it is natively) is still the struct
        var definitions = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .Where(g => g.Count() == 1).ToDictionary(g => g.Key, g => g.Single());
        LocalVariable? StructOf(IOperand operand, bool views = false)
        {
            for (var depth = 0; depth < 8 && operand is LocalVariable local; depth++)
            {
                if (local.Type is { IsValueType: true, IsEnumType: false } t && !TypeSizes.IsScalarValueType(t)) return local;
                if (!definitions.TryGetValue(local, out var d)) return null;
                // (gap-dispatch r5) or a 64-bit identity conversion of it (tst x20, #0xff00000000: the flag test's (ulong) view)
                // (and gap-rejects r10's shape: the (ulong) conversion of the struct itself, (ulong)s & (0xff.. << 8k) - tst x1,
                // #0xff00000000 of a ValidateCheckResult parameter: res.bIsSuccess)
                if (views && d is { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext { FullName: "System.UInt64" or "System.Int64" },
                        _, LocalVariable viewed] })
                { operand = viewed; continue; }
                if (d is not { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0, NativeBitCast: 0, Operands: [_, LocalVariable copied] }
                    || d.NativeRegisterCopySize is not (0 or 8))
                    return null;
                operand = copied;
            }
            return null;
        }
        // (gap-memory r23) the struct a (uint) / (int) conversion views (its low 4 bytes)
        LocalVariable? View32Struct(IOperand operand) => operand is LocalVariable view && definitions.TryGetValue(view, out var viewDefinition)
            && viewDefinition is { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext { FullName: "System.UInt32" or "System.Int32" }, _, LocalVariable viewed] }
            ? StructOf(viewed) : null;
        // a constant that does not fit 32 bits, directly or through single-definition copies (mov x8, #-0x100000001; cmp x20, x8)
        Immediate? Wide(IOperand operand)
        {
            for (var depth = 0; depth < 6; depth++)
            {
                if (operand is Immediate { Value: < int.MinValue or > uint.MaxValue } immediate) return immediate;
                if (operand is not LocalVariable local || !definitions.TryGetValue(local, out var d)
                    || d is not { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, var inner] }) return null;
                operand = inner;
            }
            return null;
        }
        // a constant directly or through single-definition copies / 64-bit identity conversions
        Immediate? Constant(IOperand operand)
        {
            for (var depth = 0; depth < 6; depth++)
            {
                if (operand is Immediate immediate) return immediate;
                if (operand is not LocalVariable local || !definitions.TryGetValue(local, out var d)) return null;
                if (d is { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, var inner] }) { operand = inner; continue; }
                if (d is { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext { FullName: "System.UInt64" or "System.Int64" },
                        TypeAnalysisContext { FullName: "System.UInt64" or "System.Int64" }, var converted] }) { operand = converted; continue; }
                // (gap-memory r23) a 32-bit view of a constant that fits it (tst w12, #0xffff lowered as (uint)0xffff)
                if (d is { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext { FullName: "System.UInt32" or "System.Int32" } to32,
                        _, Immediate { Value: >= 0 } small] } && small.Value <= (to32.FullName == "System.UInt32" ? uint.MaxValue : int.MaxValue)) { operand = small; continue; }
                return null;
            }
            return null;
        }
        // (gap-memory r22) a struct wider than 8 bytes whose register holds its FIRST 8 bytes: loaded as one 8-byte read from the
        // start of a value of its type (`ldp x11, x10, [sp]` of a 32-byte PokemonStatus built on the frame, LevelUpPokemonPanel
        // .AddExp: `and x8, x11, #0xffffffff` is its Level) - a mask inside those bytes is a lane like a small struct's
        bool PrefixRegister(LocalVariable local) => local.Type is { } wide && Size(wide) > 8 && definitions.TryGetValue(local, out var load)
            && load is { OpCode: OpCode.Move, NativeReadSize: 8, Operands: [_, var from] }
            && (from is LocalVariable { Type: { } fromType } && TrivialConstructorRecovery.SameType(fromType, wide)
                || from is FieldReference { Field.FieldType: { } fieldType } && TrivialConstructorRecovery.SameType(fieldType, wide));
        var count = 0;
        // (2026-12-04 gap-boot) a whole read of a small packed struct field into a local typed as the integer of its size (ldr w8,
        // [x0, #0x70] of PLAYER_DATA.playtime, typed by its integer uses): the local holds the struct - IL cannot store the struct
        // into the integer local anyway (verify refuses it), so typing it as the struct only lets the lane rules below read fields.
        // A one-field struct only when the local just moves it whole into locals of that type (GameManager._nowTime into the
        // DateTime receiver of get_Day, `ldr x8, [x8, #0x10]; str x8, [sp, #8]`): otherwise its integer is its field (SingleField
        // StructIntegerRecovery reads the leaf: ANetData<JoinDigPermission>.data.isOK)
        // (gap-memory r20) the same whole read out of an ARRAY of such structs (LogicalInput.Remap: `ldr x24, [maps + (i << 3) +
        // 0x20]` of a ValueTuple<int, Condition>, then `cbz w24` = Item1 and `lsr x, x24, #32` = Item2): the element read whole
        // (arr[i], i the shifted index) into the integer local, typed as the struct - the lane rules below then read its fields
        foreach (var definition in definitions.Values.ToList())
        {
            // (gap-memory r21) the holder may be untyped (TrainerWork.GetBattleSearcher: `ldrh w8, [x8, #0x20]` of a
            // TR_BATTLE_DATA {bool IsWin; bool IsBattleSearcher}, only compared), and the index a 64-bit widening of a 32-bit one
            if (definition is not { OpCode: OpCode.Move, Operands: [LocalVariable elementHolder,
                    MemoryOperand { Base: LocalVariable address, Index: null, Addend: 0x20 }] }
                || elementHolder.Type is { } elementHeld && (!TypeSizes.IsScalarValueType(elementHeld) || !Integral(elementHeld))
                || !definitions.TryGetValue(address, out var addressDef)
                || addressDef is not { OpCode: OpCode.Add, Operands: [_, var left, var right] }) continue;
            foreach (var (arrayOperand, offsetOperand) in new[] { (left, right), (right, left) })
            {
                if (arrayOperand is not LocalVariable { Type: SzArrayTypeAnalysisContext { ElementType: { IsValueType: true, IsEnumType: false } element } } array
                    || TypeSizes.IsScalarValueType(element) || element.HasAnyGenericParameters() || Size(element) is not (> 0 and <= 8) || Size(element) != definition.NativeReadSize
                    || elementHolder.Type is { } heldType && TypeSizes.UnboxedSize(heldType, 8) != Size(element) || AllLanes(element, Size(element)) is not { Count: >= 2 }
                    || offsetOperand is not LocalVariable offset || !definitions.TryGetValue(offset, out var offsetDef)
                    || offsetDef is not { OpCode: OpCode.ShiftLeft, Operands: [_, LocalVariable index, Immediate { Value: var shift }] }
                    || (1L << (int)shift) != Size(element)) continue;
                // sxtw / uxtw of a 32-bit index (add x8, x0, w19, sxtw #1): the 32-bit index itself
                if (index.Type is { } wideIndex && TypeSizes.UnboxedSize(wideIndex, 8) == 8 && definitions.TryGetValue(index, out var widening)
                    && widening is { OpCode: OpCode.NumericConvert, Operands: [_, _, _, LocalVariable { Type: { } narrowIndex } narrowed] }
                    && Integral(narrowIndex) && TypeSizes.UnboxedSize(narrowIndex, 8) <= 4) index = narrowed;
                if (index.Type is not { } indexType || !Integral(indexType) || TypeSizes.UnboxedSize(indexType, 8) > 4) continue;
                definition.SetOperand(1, new ArrayAccess(array, index));
                definition.NativeReadSize = 0;
                elementHolder.Type = element;
                count++;
                break;
            }
        }
        foreach (var definition in definitions.Values)
        {
            if (definition is { OpCode: OpCode.Move, Operands: [LocalVariable { Type: { } held } holder, FieldReference { Field.FieldType: { IsValueType: true, IsEnumType: false } fieldType }] }
                && TypeSizes.IsScalarValueType(held) && Integral(held) && !TypeSizes.IsScalarValueType(fieldType) && !fieldType.HasAnyGenericParameters()
                && Size(fieldType) is > 0 and <= 8 && TypeSizes.UnboxedSize(held, 8) == Size(fieldType) && AllLanes(fieldType, Size(fieldType)) is { } holderLanes
                && (holderLanes.Count >= 2 || uses.TryGetValue(holder, out var holderUses) && holderUses.All(u => WholeStoreOf(u, holder, fieldType) != null)))
            {
                holder.Type = fieldType;
                // the one-field struct's moves: `dest.onlyField = holder` is the whole struct again
                if (holderLanes.Count == 1)
                    foreach (var store in uses[holder])
                        if (WholeStoreOf(store, holder, fieldType) is LocalVariable whole && store.Operands[0] is FieldReference)
                            store.SetOperands(whole, holder);
            }
        }
        foreach (var block in graph.Blocks)
        foreach (var instruction in block.Instructions.ToArray())
        {
            // cmp wS, #imm on the struct: the 4-byte field at offset 0
            // (and the subs / adds / logical op of a 32-bit flag test - sub w8, w1, #1 - on the struct)
            var firstLane = false;
            if ((instruction.OpCode is OpCode.CheckEqual or OpCode.CheckNotEqual or OpCode.CheckLess or OpCode.CheckGreater
                    or OpCode.CheckLessOrEqual or OpCode.CheckGreaterOrEqual && instruction.NativeComparisonSize == 4
                    || instruction.OpCode is OpCode.Add or OpCode.Subtract or OpCode.And or OpCode.Or or OpCode.Xor
                    && instruction.NativeArithmeticSize == 4)
                && instruction.Operands.Count == 3)
            {
                for (var slot = 1; slot <= 2; slot++)
                {
                    // the other side a constant or a scalar (cmp w21, w9 against an array length), never the struct again
                    if (StructOf(instruction.Operands[slot]) is not { } value
                        || instruction.Operands[3 - slot] is not (Immediate or LocalVariable)
                        || instruction.Operands[3 - slot] is LocalVariable other && StructOf(other) != null
                        || Lane(value.Type, 0, 4) is not { } lane) continue;
                    instruction.SetOperand(slot, Read(lane.Field, value, lane.Storage));
                    count++;
                    firstLane = true;
                }
                // (gap-memory r21) a 32-bit compare / subtract of a struct of at most 3 bytes, every byte a field's, read whole from
                // memory (ldrh / ldrb zero-extend it: no unknown bits above it), against a non-negative 32-bit constant: the
                // struct's packed integer rebuilt from its fields, compared as the native code does (TR_BATTLE_DATA element
                // `> 0xff`: IsWin | IsBattleSearcher << 8 > 255)
                if (!firstLane && instruction.OpCode is not (OpCode.And or OpCode.Or or OpCode.Xor or OpCode.Add))
                {
                    for (var slot = 1; slot <= 2; slot++)
                    {
                        if (StructOf(instruction.Operands[slot]) is not { Type: { } smallType } small || Size(smallType) is not (> 0 and < 4)
                            || Constant(instruction.Operands[3 - slot]) is not { Value: >= 0 and <= int.MaxValue } smallConstant
                            || !definitions.TryGetValue(small, out var smallDef)
                            || smallDef is not { OpCode: OpCode.Move, Operands: [_, ArrayAccess or FieldReference] }
                            // (two fields at least: a one-field struct's integer is its field - SingleFieldStructIntegerRecovery)
                            || FullLanes(smallType) is not { Count: >= 2 } smallFields || smallFields.Any(f => !Accessible(f.Field, method))) continue;
                        instruction.SetOperand(slot, Packed(smallFields, small));
                        instruction.SetOperand(3 - slot, smallConstant);
                        count++;
                        firstLane = true;
                        break;
                    }
                    if (firstLane) continue;
                }
                // (2026-12-04 gap-boot) a 32-bit and of a struct with a mask no 4-byte lane takes goes on to the mask rule below
                // (and w9, w8, #0xffff of PLAYTIME {ushort hour; byte minute; byte second}: hour)
                // (gap-memory r23) or of the struct's (uint) view (tst w12, #0xffff lowered (uint)element & (uint)0xffff)
                if (firstLane || instruction.OpCode != OpCode.And
                    || !instruction.Operands.Skip(1).Any(o => (StructOf(o) ?? View32Struct(o)) is { Type: { } t } && AllLanes(t, Size(t)) is { Count: >= 2 })) continue;
            }
            // (gap-calls r4) a 64-bit compare / subtract of a fully packed 8-byte struct against a constant that does not fit 32 bits
            // (CancelModel {reason, fromStationIndex}: cmp x20, #0xFFFFFFFEFFFFFFFF; b.ls - fromStationIndex != -1): the struct's
            // packed integer, rebuilt from its fields (each zero-extended, shifted to its offset, or-ed)
            if (instruction.OpCode is OpCode.CheckEqual or OpCode.CheckNotEqual or OpCode.CheckLess or OpCode.CheckGreater
                    or OpCode.CheckLessOrEqual or OpCode.CheckGreaterOrEqual or OpCode.Subtract
                && instruction.Operands.Count == 3 && instruction.NativeComparisonSize != 4 && instruction.NativeArithmeticSize != 4)
            {
                for (var slot = 1; slot <= 2; slot++)
                {
                    if (StructOf(instruction.Operands[slot]) is not { Type: { } packedType } packedValue
                        || Wide(instruction.Operands[3 - slot]) is not { } wideConstant
                        || Size(packedType) != 8 || FullLanes(packedType) is not { } fields) continue;
                    instruction.SetOperand(slot, Packed(fields, packedValue));
                    instruction.SetOperand(3 - slot, wideConstant);
                    count++;
                }
                continue;
            }
            // (gap-dispatch r6) a bitfield extract of the struct register: ((ulong)s >> 8k) & (2^8w - 1) (ubfx x8, x1, #32, #8 -
            // StartSessionResult / ValidateCheckResult's bool at offset 4 under padding) whose bytes [k, k + w) lie in one field
            // starting at k: that field, zero-extended (the shift becomes a copy, the mask stays)
            // (2026-12-04 gap-boot) also the 32-bit view of a struct of at most 4 bytes (ubfx w11, w8, #16, #8 of a PLAYTIME
            // {ushort hour; byte minute; byte second} loaded by ldr w8: the minute)
            if (instruction is { OpCode: OpCode.NumericConvert, Operands: [LocalVariable extractInput, TypeAnalysisContext { FullName: "System.UInt64" or "System.Int64" or "System.UInt32" or "System.Int32" } extractView, _, LocalVariable extracted] }
                && StructOf(extracted) is { Type: { } extractedType } extractedStruct
                && (extractView.FullName is "System.UInt64" or "System.Int64" || Size(extractedType) is > 0 and <= 4)
                && uses.TryGetValue(extractInput, out var extractUses) && extractUses is [{ OpCode: OpCode.ShiftRightUnsigned,
                    Operands: [LocalVariable extractShifted, LocalVariable shiftSource, Immediate { Value: > 0 and < 64 } extractAmount] } extractShift]
                && (extractView.FullName is "System.UInt64" or "System.Int64" || extractAmount.Value < 32)
                && ReferenceEquals(shiftSource, extractInput) && extractAmount.Value % 8 == 0
                && uses.TryGetValue(extractShifted, out var shiftedUses) && shiftedUses is [{ OpCode: OpCode.And, Operands: [_, var andLeft, var andRight] }]
                && (ReferenceEquals(andLeft, extractShifted) ? Constant(andRight) : ReferenceEquals(andRight, extractShifted) ? Constant(andLeft) : null) is { Value: > 0 } fieldMask
                && (fieldMask.Value & (fieldMask.Value + 1)) == 0
                && MaskLane(extractedType, fieldMask.Value << (int)extractAmount.Value) is { } extractLane
                && extractLane.Offset == extractAmount.Value / 8 && Accessible(extractLane.Field, method)
                && Unsigned(extractLane.Storage) is { } extractStorage)
            {
                instruction.SetOperand(2, extractStorage);
                instruction.SetOperand(3, Read(extractLane.Field, extractedStruct, extractLane.Storage));
                extractShift.OpCode = OpCode.Move;
                extractShift.SetOperands(extractShifted, extractInput);
                extractShift.NativeArithmeticSize = 0;
                count++;
                continue;
            }
            // (gap-dispatch r5, one path with gap-rejects r10's) a constant mask on the struct - or on its (ulong) view - whose set
            // bits all lie in one field: that field, zero-extended and moved to its offset (the other bits the mask clears)
            // never an and whose result is the struct again (and x0, x8, #0xffff zero-extending a returned 2-byte struct)
            // (2026-12-04 gap-boot) except a 32-bit and of a struct of at most 4 bytes whose mask is one field strictly inside it
            // (and w9, w8, #0xffff of a PLAYTIME: hour): the result typed as the struct by propagation is that field's (uint) value
            var structResult = instruction.Destination is LocalVariable { Type: { IsValueType: true, IsEnumType: false } andType } && !TypeSizes.IsScalarValueType(andType);
            if (instruction is { OpCode: OpCode.And, Operands.Count: 3 }
                && (!structResult || instruction.NativeLogicalSize == 4))
            {
                for (var slot = 1; slot <= 2; slot++)
                {
                    // (gap-memory r23) or the (uint) view of a struct the register holds from its first byte (tst w12, #0xffff of an
                    // 8-byte AffixSealData array element, lowered (uint)element & (uint)0xffff: SealId) - a mask within the low 4 bytes
                    var low32 = !structResult && instruction.Operands[slot] is LocalVariable view32 && definitions.TryGetValue(view32, out var view32Definition)
                        && view32Definition is { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext { FullName: "System.UInt32" or "System.Int32" }, _, LocalVariable viewed32] }
                        && StructOf(viewed32) is { } struct32 && (Size(struct32.Type!) <= 8 || PrefixRegister(struct32))
                        && Constant(instruction.Operands[3 - slot]) is { Value: > 0 and <= uint.MaxValue }
                        ? struct32 : null;
                    if ((low32 ?? StructOf(instruction.Operands[slot], views: true)) is not { } masked || Constant(instruction.Operands[3 - slot]) is not { } mask
                        || MaskLane(masked.Type, mask.Value, PrefixRegister(masked)) is not { } maskLane || !Accessible(maskLane.Field, method)
                        // a mask over the whole struct is the struct itself, not one field of it
                        || (ulong)mask.Value >= (Size(masked.Type!) >= 8 ? ulong.MaxValue : (1UL << (int)(8 * Size(masked.Type!))) - 1)) continue;
                    if (structResult && (Size(masked.Type!) > 4 || !ReferenceEquals(((LocalVariable)instruction.Destination!).Type, masked.Type))) continue;
                    var unsignedStorage = Unsigned(maskLane.Storage);
                    if (unsignedStorage == null) continue;
                    var u64 = structResult || low32 != null ? method.AppContext.SystemTypes.SystemUInt32Type : method.AppContext.SystemTypes.SystemUInt64Type;
                    if (structResult) ((LocalVariable)instruction.Destination!).Type = u64;
                    var lane = Read(maskLane.Field, masked, maskLane.Storage);
                    var wide = Temp(u64);
                    Insert(new Instruction(nextIndex++, OpCode.NumericConvert, wide, u64, unsignedStorage, lane));
                    var placed = wide;
                    if (maskLane.Offset > 0) { placed = Temp(u64); Insert(new Instruction(nextIndex++, OpCode.ShiftLeft, placed, wide, new Immediate(8 * maskLane.Offset))); }
                    var replaced = instruction.Operands[slot];
                    instruction.SetOperand(slot, placed);
                    // the (ulong) view of the struct it read is dead now (a conversion of a struct IL cannot hold)
                    if (replaced is LocalVariable view && definitions.TryGetValue(view, out var viewDefinition)
                        && viewDefinition.OpCode == OpCode.NumericConvert && !graph.Instructions.Any(i => i.Sources.Any(o => ReferenceEquals(o, view))))
                    { viewDefinition.OpCode = OpCode.Nop; viewDefinition.SetOperands(); }
                    // the 64-bit mask applies to the 64-bit lane value
                    if (instruction.NativeLogicalSize == 0 && instruction.NativeArithmeticSize == 0) instruction.NativeLogicalSize = structResult || low32 != null ? 4 : 8;
                    count++;
                    break;
                }
                continue;
            }
            // (gap-dispatch r5) a narrowing of the struct to its low n bytes (uxtb w19 of a KeyValuePair<int, int>): the field at
            // offset 0 holding those bytes, narrowed the same way
            if (instruction is { OpCode: OpCode.NumericConvert, Operands: [LocalVariable, TypeAnalysisContext { FullName: "System.Byte" or "System.SByte"
                    or "System.UInt16" or "System.Int16" or "System.UInt32" or "System.Int32" } narrowTo, _, LocalVariable narrowed] }
                && StructOf(narrowed) is { } narrowedStruct
                && MaskLane(narrowedStruct.Type, TypeSizes.UnboxedSize(narrowTo, 8) == 4 ? 0xFFFFFFFFL : (1L << (8 * (int)TypeSizes.UnboxedSize(narrowTo, 8))) - 1) is { Offset: 0 } low
                && Accessible(low.Field, method) && TypeSizes.UnboxedSize(narrowTo, 8) < Size(narrowedStruct.Type!))
            {
                instruction.SetOperand(2, low.Storage);
                instruction.SetOperand(3, Read(low.Field, narrowedStruct, low.Storage));
                count++;
                continue;
            }
            // (ulong)s >> 8*offset: the field ending the struct, zero-extended
            // (2026-12-04 gap-boot) or (uint)s >> 8*offset of a 4-byte struct (add w8, w20, w8, lsr #24: PLAYTIME.second)
            if (instruction is { OpCode: OpCode.NumericConvert, Operands: [LocalVariable converted, TypeAnalysisContext { FullName: "System.UInt64" or "System.Int64" or "System.UInt32" or "System.Int32" } topView, _, LocalVariable copyOrStruct] }
                && StructOf(copyOrStruct) is { } structValue
                && uses.TryGetValue(converted, out var convertedUses) && convertedUses.Count == 1
                && convertedUses[0] is { OpCode: OpCode.ShiftRightUnsigned or OpCode.ShiftLeft or OpCode.ShiftRight, Operands: [LocalVariable shifted, LocalVariable shiftInput, Immediate { Value: > 0 and < 64 } amount] } shift
                && ReferenceEquals(shiftInput, converted) && amount.Value % 8 == 0
                && (topView.FullName is "System.UInt64" or "System.Int64" ? 8 : 4) is var bytes && amount.Value < 8 * bytes
                && structValue.Type is { } type && (bytes == 8 ? Size(type) >= 8 : Size(type) == 4)
                // lsr #k: the field filling bytes k/8..7 of the register; lsl #k: the field filling bytes 0..(64-k)/8-1, whose
                // upper bits the shift discards
                && (shift.OpCode is OpCode.ShiftRightUnsigned or OpCode.ShiftRight ? Lane(type, amount.Value / 8, bytes - amount.Value / 8)
                    : Lane(type, 0, (8 * bytes - amount.Value) / 8)) is { } top)
            {
                // (gap-verify r5) asr #k of the (long) view: the field ending the struct, SIGN-extended - only for a signed field
                // (BattleViewSystem.CheckWazaDataPath_Particle: effects[(long)m_attrEffParam >> 32] = streamLineEffectID, an int enum)
                if (shift.OpCode == OpCode.ShiftRight)
                {
                    if (bytes != 8 || TypeSizes.UnboxedSize(top.Storage, 8) == 8
                        || top.Storage.FullName is not ("System.SByte" or "System.Int16" or "System.Int32")) continue;
                    instruction.SetOperand(2, top.Storage);
                    instruction.SetOperand(3, Read(top.Field, structValue, top.Storage));
                    shift.OpCode = OpCode.Move;
                    shift.SetOperands(shifted, converted);
                    shift.NativeArithmeticSize = 0;
                    count++;
                    continue;
                }
                if (shift.OpCode == OpCode.ShiftLeft)
                {
                    instruction.SetOperand(2, top.Storage);
                    instruction.SetOperand(3, Read(top.Field, structValue, top.Storage));
                    count++;
                    continue;
                }
                // the field as its unsigned storage, widened by conv.u8 (zero-extension, as the shift leaves it)
                var unsigned = TypeSizes.UnboxedSize(top.Storage, 8) switch
                {
                    1 => method.AppContext.SystemTypes.SystemByteType,
                    2 => method.AppContext.SystemTypes.SystemUInt16Type,
                    4 => method.AppContext.SystemTypes.SystemUInt32Type,
                    _ => null,
                };
                if (unsigned == null) continue;
                instruction.SetOperand(2, unsigned);
                instruction.SetOperand(3, Read(top.Field, structValue, top.Storage));
                shift.OpCode = OpCode.Move;
                shift.SetOperands(shifted, converted);
                shift.NativeArithmeticSize = 0;
                count++;
            }

            TypeAnalysisContext? Unsigned(TypeAnalysisContext storage) => TypeSizes.UnboxedSize(storage, 8) switch
            {
                1 => method.AppContext.SystemTypes.SystemByteType, 2 => method.AppContext.SystemTypes.SystemUInt16Type,
                4 => method.AppContext.SystemTypes.SystemUInt32Type, 8 => method.AppContext.SystemTypes.SystemUInt64Type, _ => null,
            };
            LocalVariable Packed(List<(FieldAnalysisContext Field, long Offset, TypeAnalysisContext Storage)> fields, LocalVariable owner)
            {
                var u64 = method.AppContext.SystemTypes.SystemUInt64Type;
                LocalVariable? acc = null;
                foreach (var (field, offset, storage) in fields)
                {
                    var read = Read(field, owner, storage);
                    var unsigned = TypeSizes.UnboxedSize(storage, 8) switch
                    {
                        1 => method.AppContext.SystemTypes.SystemByteType, 2 => method.AppContext.SystemTypes.SystemUInt16Type,
                        4 => method.AppContext.SystemTypes.SystemUInt32Type, _ => u64,
                    };
                    var wide = Temp(u64);
                    Insert(new Instruction(nextIndex++, OpCode.NumericConvert, wide, u64, unsigned, read));
                    var placed = wide;
                    if (offset > 0) { placed = Temp(u64); Insert(new Instruction(nextIndex++, OpCode.ShiftLeft, placed, wide, new Immediate(8 * offset))); }
                    if (acc == null) acc = placed;
                    else { var or = Temp(u64); Insert(new Instruction(nextIndex++, OpCode.Or, or, acc, placed)); acc = or; }
                }
                return acc!;
            }
            LocalVariable Temp(TypeAnalysisContext type)
            {
                var name = "struct_packed_" + nextIndex;
                var local = new LocalVariable(name, new Register(null, name), type);
                method.Locals.Add(local);
                return local;
            }
            void Insert(Instruction added) => block.Instructions.Insert(block.Instructions.IndexOf(instruction), added);

            LocalVariable Read(FieldAnalysisContext field, LocalVariable owner, TypeAnalysisContext storage)
            {
                var name = "struct_lane_" + nextIndex;
                var read = new LocalVariable(name, new Register(null, name), storage);
                method.Locals.Add(read);
                block.Instructions.Insert(block.Instructions.IndexOf(instruction),
                    new Instruction(nextIndex++, OpCode.Move, read, new FieldReference(field, owner, (int)field.Offset)));
                return read;
            }
        }
        return count;
    }

    // (2026-12-04 gap-boot) a move of the holder into a local of the struct type, or into that local's only field (the store the
    // typing made of `str x8, [sp, #8]`: v48.dateData = holder): that local; else null
    private static LocalVariable? WholeStoreOf(Instruction use, LocalVariable holder, TypeAnalysisContext type)
    {
        if (use is not { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [var target, LocalVariable moved] } || !ReferenceEquals(moved, holder)) return null;
        if (target is LocalVariable { Type: { } t } local && !ReferenceEquals(local, holder) && TrivialConstructorRecovery.SameType(t, type)) return local;
        if (target is FieldReference { Parent: null, Local: { Type: { } owner } ownerLocal, Field: var field } && !ReferenceEquals(ownerLocal, holder)
            && TrivialConstructorRecovery.SameType(owner, type) && field.Offset == 0
            && type.Fields.Count(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0) == 1) return ownerLocal;
        return null;
    }

    // a field the generated assembly may read: public, or of the method's own assembly; or one NullableFieldReadRecovery turns
    // into its public getter (Nullable<T>.has_value / value, KeyValuePair<K, V>.key / value)
    private static bool Accessible(FieldAnalysisContext field, MethodAnalysisContext method)
    {
        var declared = field is ConcreteGenericFieldAnalysisContext concrete ? concrete.BaseFieldContext : field;
        if (declared.DeclaringType?.FullName is "System.Nullable`1" or "System.Collections.Generic.KeyValuePair`2") return true;
        if ((declared.Attributes & System.Reflection.FieldAttributes.FieldAccessMask) == System.Reflection.FieldAttributes.Public) return true;
        return ReferenceEquals(declared.DeclaringType?.DeclaringAssembly, method.DeclaringType?.DeclaringAssembly);
    }

    private static long Size(TypeAnalysisContext type) => type is GenericInstanceTypeAnalysisContext
        ? ClosedGenericValueLayout.TryGet(type, 8)?.Size ?? 0 : TypeSizes.UnboxedSize(type, 8);

    // (gap-dispatch r5) the lanes of a closed generic struct too (Nullable<DispachFlag> {value @0, has_value @4}, KeyValuePair<int,
    // int>): its per-instantiation layout, every field an integral / bool / enum scalar
    private static List<(FieldAnalysisContext Field, long Offset, TypeAnalysisContext Storage)>? AllLanes(TypeAnalysisContext type, long size)
    {
        if (type is not GenericInstanceTypeAnalysisContext) return PackedStructArgumentRecovery.Lanes(type, size);
        if (ClosedGenericValueLayout.Fields(type, 8) is not { } fields || fields.Count == 0) return null;
        // (only types whose fields the generated code may name: public fields, or the BCL pairs mapped to their getters)
        var generic = ((GenericInstanceTypeAnalysisContext)type).GenericType.FullName;
        if (generic is not ("System.Nullable`1" or "System.Collections.Generic.KeyValuePair`2")
            && fields.Any(f => ((f.Field is ConcreteGenericFieldAnalysisContext c ? c.BaseFieldContext : f.Field).Attributes
                & System.Reflection.FieldAttributes.FieldAccessMask) != System.Reflection.FieldAttributes.Public)) return null;
        var lanes = new List<(FieldAnalysisContext, long, TypeAnalysisContext)>();
        foreach (var f in fields)
        {
            var storage = f.Field.FieldType.IsEnumType ? f.Field.FieldType.EnumUnderlyingType : f.Field.FieldType;
            // (gap-dispatch r6) a non-integer field (KeyValuePair<TypeAndSize, int>'s struct key) is an opaque lane: it occupies its
            // bytes, and no lane rule reads it (Integral below)
            if (storage == null || f.Offset + f.Size > size || f.Size <= 0
                || Integral(storage) && TypeSizes.UnboxedSize(storage, 8) != f.Size
                || !Integral(storage) && (storage.IsValueType != true || storage is GenericInstanceTypeAnalysisContext || TypeSizes.UnboxedSize(storage, 8) != f.Size)) return null;
            lanes.Add((f.Field, f.Offset, storage));
        }
        return lanes;
    }

    private static bool Integral(TypeAnalysisContext? storage) => storage?.FullName is "System.SByte" or "System.Byte" or "System.Boolean"
        or "System.Int16" or "System.UInt16" or "System.Char" or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64";

    // (gap-dispatch r5) the one field whose bytes hold every set bit of a mask (tbnz w0, #31 / and w8, w0, #0xff /
    // tst x1, #0xff00000000 on a packed struct), with its offset
    private static (FieldAnalysisContext Field, long Offset, TypeAnalysisContext Storage)? MaskLane(TypeAnalysisContext? type, long mask, bool prefix = false)
    {
        if (mask == 0 || type == null) return null;
        var size = Size(type);
        // (gap-memory r22) a wider struct only when the register is proven to hold its first 8 bytes (the mask's bytes lie in those)
        if (size <= 0 || size > 8 && !prefix) return null;
        var low = System.Numerics.BitOperations.TrailingZeroCount((ulong)mask) / 8;
        var high = (63 - System.Numerics.BitOperations.LeadingZeroCount((ulong)mask)) / 8;
        if (high >= size) return null;
        var lanes = type is { IsValueType: true, IsEnumType: false } && !TypeSizes.IsScalarValueType(type) && !type.HasAnyGenericParameters()
            && (type is GenericInstanceTypeAnalysisContext || Arm64HfaLayout.Fields(type) == null) ? AllLanes(type, size) : null;
        if (lanes == null) return null;
        var inside = lanes.Where(l => l.Offset <= low && high < l.Offset + TypeSizes.UnboxedSize(l.Storage, 8)).ToList();
        // and no other field overlaps the masked bytes
        if (inside is not [var only] || !Integral(only.Storage)
            || lanes.Count(l => l.Offset <= high && low < l.Offset + TypeSizes.UnboxedSize(l.Storage, 8)) != 1) return null;
        return only;
    }

    // the lanes of a packed struct whose fields cover every byte exactly once (no padding whose native bits are unknown)
    internal static List<(FieldAnalysisContext Field, long Offset, TypeAnalysisContext Storage)>? FullLanes(TypeAnalysisContext type)
    {
        if (type is not { IsValueType: true, IsEnumType: false } || TypeSizes.IsScalarValueType(type) || type.HasAnyGenericParameters()
            || type is not GenericInstanceTypeAnalysisContext && Arm64HfaLayout.Fields(type) != null) return null;
        var size = Size(type);
        if (AllLanes(type, size) is not { } lanes) return null;
        var covered = new bool[size];
        foreach (var (_, offset, storage) in lanes)
            for (var b = offset; b < offset + TypeSizes.UnboxedSize(storage, 8); b++)
            {
                if (covered[b]) return null;
                covered[b] = true;
            }
        return covered.All(c => c) && lanes.All(l => Integral(l.Storage)) ? lanes.OrderBy(l => l.Offset).ToList() : null;
    }

    // the one field covering exactly bytes [offset, offset + width) of a packed small struct
    internal static (FieldAnalysisContext Field, TypeAnalysisContext Storage)? Lane(TypeAnalysisContext? type, long offset, long width)
    {
        if (type is not { IsValueType: true, IsEnumType: false } || TypeSizes.IsScalarValueType(type) || type.HasAnyGenericParameters()
            || type is not GenericInstanceTypeAnalysisContext && Arm64HfaLayout.Fields(type) != null) return null;
        var size = Size(type);
        // (up to 16 bytes: an X0:X1 pair - a returned EvCallData {int, int, int} - keeps bytes 0..7 in the struct's own register;
        // every lane asked for lies inside those 8 bytes)
        if (size is <= 0 or > 16 || offset + width > 8 || AllLanes(type, size) is not { } lanes) return null;
        // nothing else may share those bytes (a union-like layout or a smaller field inside them)
        var inside = lanes.Where(l => l.Offset < offset + width && l.Offset + TypeSizes.UnboxedSize(l.Storage, 8) > offset).ToList();
        if (inside is not [var only] || only.Offset != offset || TypeSizes.UnboxedSize(only.Storage, 8) != width || !Integral(only.Storage)) return null;
        return (only.Field, only.Storage);
    }
}
