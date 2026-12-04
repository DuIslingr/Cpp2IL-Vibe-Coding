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
