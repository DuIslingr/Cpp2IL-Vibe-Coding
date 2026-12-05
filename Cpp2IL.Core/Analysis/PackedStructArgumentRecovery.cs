using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) A struct of at most 8 bytes passed by value travels in ONE X register, its fields packed little-endian:
// `SetMessageQueue(buf, new MsgShowParam(isKeyWait))` is `mov w8, #12; bfi x8, x9, #32, #1` (MsgAfterglow = 12 in bytes 0..3,
// IsKeyWait in byte 4), and with a constant `mov w2, #12`. The argument lifted as that integer - an integer where a struct is
// wanted, no CIL. Unpack it into a temp of the parameter's struct type: each field is the register's bytes at its offset
// (a constant: its bytes; a value: (field)(bits >> 8*offset)). Only structs whose every instance field is an integral, Boolean
// or enum scalar laid out inside the integer's width (no floats, references or nested structs), and an integer of at least
// the struct's size.
public static class PackedStructArgumentRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        var count = 0;
        foreach (var block in graph.Blocks)
        foreach (var call in block.Instructions.ToArray())
        {
            if (call.OpCode is not (OpCode.Call or OpCode.CallVoid) || call.Operands.FirstOrDefault() is not MethodAnalysisContext callee) continue;
            var first = (call.OpCode == OpCode.CallVoid ? 1 : 2) + (callee.IsStatic ? 0 : 1);
            for (var p = 0; p < callee.Parameters.Count && first + p < call.Operands.Count; p++)
            {
                var type = callee.Parameters[p].ParameterType;
                if (!type.IsValueType || type.IsEnumType || TypeSizes.IsScalarValueType(type) || type.HasAnyGenericParameters()
                    || type is GenericInstanceTypeAnalysisContext || Arm64HfaLayout.Fields(type) != null) continue;
                var size = TypeSizes.UnboxedSize(type, 8);
                if (size is <= 0 or > 8 || Lanes(type, size) is not { } lanes) continue;
                var operand = call.Operands[first + p];
                long width = operand switch
                {
                    Immediate => 8,
                    LocalVariable { Type.FullName: "System.Int64" or "System.UInt64" } => 8,
                    LocalVariable { Type.FullName: "System.Int32" or "System.UInt32" } => 4,
                    _ => 0,
                };
                if (width < size) continue;
                var prefix = Unpack(method, operand, type, lanes, width, ref nextIndex, out var temp);
                block.Instructions.InsertRange(block.Instructions.IndexOf(call), prefix);
                foreach (var branch in graph.Instructions)
                for (var slot = 0; slot < branch.Operands.Count; slot++)
                    if (ReferenceEquals(branch.Operands[slot], call)) branch.SetOperand(slot, prefix[0]);
                call.SetOperand(first + p, temp);
                count++;
            }
        }
        return count;
    }


    // a temp of the struct type built from the packed integer (constant bytes, or (field)(bits >> 8*offset))
    private static List<Instruction> Unpack(MethodAnalysisContext method, IOperand operand, TypeAnalysisContext type,
        List<(FieldAnalysisContext Field, long Offset, TypeAnalysisContext Storage)> lanes, long width, ref int nextIndex, out LocalVariable temp)
    {
        var system = method.AppContext.SystemTypes;
        var name = "packed_struct_" + nextIndex;
        temp = new LocalVariable(name, new Register(null, name), type);
        method.Locals.Add(temp);
        var prefix = new List<Instruction> { new(nextIndex++, OpCode.Move, temp, new DefaultStructValue(type)) };
        foreach (var (field, offset, storage) in lanes)
        {
            IOperand value;
            if (operand is Immediate constant)
            {
                var bits = (ulong)constant.Value >> (int)(8 * offset);
                value = new Immediate(storage.FullName switch
                {
                    "System.SByte" => (sbyte)bits,
                    "System.Byte" or "System.Boolean" => (byte)bits,
                    "System.Int16" => (short)bits,
                    "System.UInt16" or "System.Char" => (ushort)bits,
                    "System.Int32" => (int)bits,
                    "System.UInt32" => (uint)bits,
                    _ => (long)bits,
                });
            }
            else
            {
                var source = (LocalVariable)operand;
                IOperand shifted = source;
                if (offset != 0)
                {
                    var shiftName = "packed_shift_" + nextIndex;
                    var shift = new LocalVariable(shiftName, new Register(null, shiftName), source.Type);
                    method.Locals.Add(shift);
                    prefix.Add(new Instruction(nextIndex++, OpCode.ShiftRightUnsigned, shift, source, new Immediate(8 * offset))
                        { NativeArithmeticSize = (int)width });
                    shifted = shift;
                }
                var target = storage.FullName == "System.Boolean" ? system.SystemByteType : storage;
                var laneName = "packed_lane_" + nextIndex;
                var lane = new LocalVariable(laneName, new Register(null, laneName), target);
                method.Locals.Add(lane);
                prefix.Add(new Instruction(nextIndex++, OpCode.NumericConvert, lane, target, source.Type!, shifted));
                value = lane;
            }
            prefix.Add(new Instruction(nextIndex++, OpCode.Move, new FieldReference(field, temp, (int)offset), value));
        }
        return prefix;
    }

    // (gap-verify r9) The same packing returned: a method returning a struct of at most 8 bytes returns it in X0, its fields packed
    // little-endian. When the return value is an integer register (POKETCH_DATA.PokeHistoryGetRecord: `ldrh w0, [x8, #0x20];
    // ldrh w8, [x8, #0x22]; bfi x0, x8, #32, #16; ret` = ValueTuple<int, int>(monsno, iconPattern)) - lifted as `return
    // (ulong)bits` ("returns I8 from a V:ValueTuple`2 method") - the struct returned is a temp unpacked from the register's low
    // bytes, the same lane rule: each field = (field)(bits >> 8*offset). Every byte of the struct must be a field's; closed generic
    // structs use their per-instantiation layout.
    public static int RunReturns(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8
            || method.ReturnType is not { IsValueType: true, IsEnumType: false } type || TypeSizes.IsScalarValueType(type)
            || type.HasAnyGenericParameters() || type is not GenericInstanceTypeAnalysisContext && Arm64HfaLayout.Fields(type) != null
            || PackedStructLaneRecovery.FullLanes(type) is not { Count: > 0 } lanes) return 0;
        var size = lanes.Max(l => l.Offset + TypeSizes.UnboxedSize(l.Storage, 8));
        if (size is <= 0 or > 8 || lanes.Any(l => l.Storage.FullName is not ("System.SByte" or "System.Byte" or "System.Boolean" or "System.Int16"
                or "System.UInt16" or "System.Char" or "System.Int32" or "System.UInt32"))) return 0;
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        var count = 0;
        foreach (var block in graph.Blocks)
        foreach (var ret in block.Instructions.ToArray())
        {
            if (ret is not { OpCode: OpCode.Return, Operands: [LocalVariable source] } || source.IsReturnBuffer) continue;
            long width = source.Type?.FullName switch { "System.Int64" or "System.UInt64" => 8, "System.Int32" or "System.UInt32" => 4, _ => 0 };
            if (width < size) continue;
            var prefix = Unpack(method, source, type, lanes, width, ref nextIndex, out var temp);
            block.Instructions.InsertRange(block.Instructions.IndexOf(ret), prefix);
            foreach (var branch in graph.Instructions)
            for (var slot = 0; slot < branch.Operands.Count; slot++)
                if (ReferenceEquals(branch.Operands[slot], ret)) branch.SetOperand(slot, prefix[0]);
            ret.SetOperand(0, temp);
            count++;
        }
        return count;
    }

    // (gap-verify) The same packing stored: one native store of exactly the struct's size into a field of that struct type
    // whose value is an integer register (`str x8, [x20, #0xd8]` with x8 = (ulong)index << 32: currentCancelModel = new
    // CancelModel { reason = 0, fromStationIndex = index }) - lifted as `field = (ulong)bits` (verify: stores I8 into a
    // V:CancelModel field). The bytes written are the register's low `size` bytes: field = temp unpacked from them, the same
    // lane rule as for arguments.
    public static int RunStores(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        var count = 0;
        foreach (var block in graph.Blocks)
        foreach (var store in block.Instructions.ToArray())
        {
            if (store is not { OpCode: OpCode.Move, Operands: [FieldReference target, LocalVariable source] }) continue;
            var type = target.Field.FieldType;
            if (!type.IsValueType || type.IsEnumType || TypeSizes.IsScalarValueType(type) || type.HasAnyGenericParameters()
                || type is GenericInstanceTypeAnalysisContext || Arm64HfaLayout.Fields(type) != null) continue;
            var size = TypeSizes.UnboxedSize(type, 8);
            if (size is <= 0 or > 8 || store.NativeWriteSize != size || Lanes(type, size) is not { } lanes) continue;
            // one field filling the struct: the store already resolves to it (WholeStructStoreRecovery / single-field passes)
            if (lanes is [var sole] && sole.Offset == 0 && TypeSizes.UnboxedSize(sole.Storage, 8) == size) continue;
            // every byte of the struct is a field's: a fixed buffer (<bankUniqueID>e__FixedBuffer, Size = 8, one byte field) or
            // padding would drop the bytes no field names
            var covered = new bool[size];
            foreach (var lane in lanes)
                for (var b = lane.Offset; b < lane.Offset + TypeSizes.UnboxedSize(lane.Storage, 8) && b < size; b++) covered[b] = true;
            if (covered.Any(c => !c)) continue;
            long width = source.Type?.FullName switch
            {
                "System.Int64" or "System.UInt64" => 8,
                "System.Int32" or "System.UInt32" => 4,
                _ => 0,
            };
            if (width < size) continue;
            var prefix = Unpack(method, source, type, lanes, width, ref nextIndex, out var temp);
            block.Instructions.InsertRange(block.Instructions.IndexOf(store), prefix);
            foreach (var branch in graph.Instructions)
            for (var slot = 0; slot < branch.Operands.Count; slot++)
                if (ReferenceEquals(branch.Operands[slot], store)) branch.SetOperand(slot, prefix[0]);
            store.SetOperand(1, temp);
            count++;
        }
        return count;
    }

    // (gap-verify r5) A packed struct read whole from a frame region whose fields the method wrote as separate slots, in SSA:
    // `learnResult.Result = LearnNewWazaOnCurrentLevel(.., ref learnResult.WazaNo); list.Add(learnResult)` is `str w0, [sp, #0x24];
    // ldr x1, [sp, #0x20]` - the 8-byte read names only the slot at sp+0x20 (typed WazaNo by the ref), the 4-byte store to sp+0x24
    // is a sibling slot nothing reads (dropped as dead), and the struct argument is "the WazaNo" (verify: I4 where
    // V:LearnWazaResult is wanted). The read becomes a temp of the struct built lane by lane: the lane at offset 0 is the slot read
    // when its own type is exactly that lane's width; every other lane the value last written, by a store of exactly its width,
    // to the slot at S + its offset in the read's block with no call in between and no other write overlapping its bytes. Only
    // when every byte of the struct is a field's, and no slot inside the region has its address taken.
    public static int RunFrameReads(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        var count = 0;
        static long Width(Instruction i) => i.NativeWriteSize > 0 ? i.NativeWriteSize : 0;
        foreach (var block in graph.Blocks)
        foreach (var read in block.Instructions.ToArray())
        {
            if (read is not { OpCode: OpCode.Move, Operands: [LocalVariable { Type: { } type } holder, LocalVariable slot] }
                || ReferenceEquals(holder, slot) || !FrameSlotAggregateArgument.TrySlot(slot.Register.Name, out var start)
                || slot.Type is not { } slotType || TrivialConstructorRecovery.SameType(slotType, type)) continue;
            if (!type.IsValueType || type.IsEnumType || TypeSizes.IsScalarValueType(type) || type.HasAnyGenericParameters()
                || type is GenericInstanceTypeAnalysisContext || Arm64HfaLayout.Fields(type) != null) continue;
            var size = TypeSizes.UnboxedSize(type, 8);
            if (size is <= 0 or > 8 || read.NativeReadSize != size || Lanes(type, size) is not { Count: >= 2 } lanes) continue;
            var covered = new bool[size];
            foreach (var lane in lanes)
                for (var b = lane.Offset; b < lane.Offset + TypeSizes.UnboxedSize(lane.Storage, 8) && b < size; b++) covered[b] = true;
            if (covered.Any(c => !c)) continue;
            // no slot strictly inside the region addressed (a callee could write any of its bytes)
            if (graph.Instructions.Any(i => i.Operands.Any(o => o is AddressOf { Target: var t } && (t is LocalVariable tl ? tl.Register.Name : t is Register tr ? tr.Name : null) is { } n
                    && FrameSlotAggregateArgument.TrySlot(n, out var ao) && ao > start && ao < start + size))) continue;
            var at = block.Instructions.IndexOf(read);
            var values = new List<IOperand>();
            foreach (var (field, offset, storage) in lanes)
            {
                var width = TypeSizes.UnboxedSize(storage, 8);
                if (offset == 0)
                {
                    if (TypeSizes.UnboxedSize(slotType.IsEnumType ? slotType.EnumUnderlyingType ?? slotType : slotType, 8) != width
                        || !TypeSizes.IsScalarValueType(slotType) && !slotType.IsEnumType) break;
                    values.Add(slot);
                    continue;
                }
                IOperand? found = null;
                for (var k = at - 1; k >= 0 && found == null; k--)
                {
                    var i = block.Instructions[k];
                    if (i.IsCall) break;
                    if (i.Destination is not LocalVariable { Register.Name: var written } writtenLocal
                        || !FrameSlotAggregateArgument.TrySlot(written, out var wo)) continue;
                    var ww = Width(i);
                    var overlaps = wo < start + offset + width && start + offset < wo + System.Math.Max(ww, 1);
                    if (!overlaps) continue;
                    if (wo == start + offset && ww == width && i.OpCode == OpCode.Move) found = writtenLocal;
                    else break;
                }
                if (found == null) break;
                values.Add(found);
            }
            if (values.Count != lanes.Count) continue;
            var name = "frame_struct_" + nextIndex;
            var temp = new LocalVariable(name, new Register(null, name), type);
            method.Locals.Add(temp);
            var prefix = new List<Instruction> { new(nextIndex++, OpCode.Move, temp, new DefaultStructValue(type)) };
            for (var l = 0; l < lanes.Count; l++)
                prefix.Add(new Instruction(nextIndex++, OpCode.Move, new FieldReference(lanes[l].Field, temp, (int)lanes[l].Offset), values[l]));
            block.Instructions.InsertRange(at, prefix);
            foreach (var branch in graph.Instructions)
            for (var s = 0; s < branch.Operands.Count; s++)
                if (ReferenceEquals(branch.Operands[s], read)) branch.SetOperand(s, prefix[0]);
            read.SetOperand(1, temp);
            read.NativeReadSize = 0;
            count++;
        }
        return count;
    }

    // every instance field an integral/Boolean/enum scalar inside the struct (its storage type); null otherwise
    internal static List<(FieldAnalysisContext Field, long Offset, TypeAnalysisContext Storage)>? Lanes(TypeAnalysisContext type, long size)
    {
        var lanes = new List<(FieldAnalysisContext, long, TypeAnalysisContext)>();
        foreach (var field in type.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0))
        {
            var storage = field.FieldType.IsEnumType ? field.FieldType.EnumUnderlyingType : field.FieldType;
            if (storage?.FullName is not ("System.SByte" or "System.Byte" or "System.Boolean" or "System.Int16" or "System.UInt16"
                    or "System.Char" or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64")
                || field.Offset < 0 || field.Offset + TypeSizes.UnboxedSize(storage, 8) > size) return null;
            lanes.Add((field, field.Offset, storage));
        }
        return lanes.Count == 0 ? null : lanes;
    }
}
