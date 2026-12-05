using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-verify r9) A small packed struct (every byte one integral lane, at most 8 bytes) read whole into a register and then used
// both as the struct and lane by lane: ReportWindowBase.OnUpdate `ldr w8, [x, #playtime]` = PLAYTIME { ushort hour; byte minute;
// byte second }, stored whole into two PLAYTIME fields, compared as `(ushort)w8` (hour) and `(byte)(w8 >> 16)` (minute). The late
// typing left the register a UInt16 ("stores V:PLAYTIME into a I4 local") or the struct itself (conv / shift of the struct). When
// the register's one definition reads exactly the struct's bytes from a field / local of that struct, and every use is a whole
// store into storage of that struct, a narrowing to the width of the lane at offset 0, or an unsigned shift right by 8k whose
// result (through same-width conversions) is narrowed to - or is by the struct's end exactly - the lane at offset k: the register
// becomes the struct and each lane use a read of that field. PackedStructLaneRecovery does the register lanes of struct-typed
// values early; this is the late form, after the field / width facts settle.
public static class PackedStructRegisterTyping
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var instructions = graph.Instructions.ToList();
        var count = 0;
        foreach (var definition in instructions)
        {
            if (definition is not { OpCode: OpCode.Move, NativeWriteSize: 0, Operands: [LocalVariable holder, var source] }
                || holder.ParameterIndex >= 0 || holder.IsThis || method.ParameterLocals.Contains(holder)) continue;
            var type = source switch { FieldReference f => f.Field.FieldType, LocalVariable { Type: { } t } l when !ReferenceEquals(l, holder) => t, _ => null };
            if (type == null || PackedStructLaneRecovery.FullLanes(type) is null) continue;
            var size = TypeSizes.UnboxedSize(type, 8);
            if (size is <= 1 or > 8 || definition.NativeReadSize != size
                || holder.Type != null && !ReferenceEquals(holder.Type, type) && holder.Type.FullName != type.FullName && !TypeSizes.IsScalarValueType(holder.Type)) continue;
            if (instructions.Count(i => ReferenceEquals(i.Destination, holder)) != 1) continue;
            var rewrites = new List<(Instruction At, IOperand Destination, FieldAnalysisContext Field, List<Instruction> Dead)>();
            var ok = true;
            foreach (var use in instructions)
            {
                if (ReferenceEquals(use, definition) || !use.Operands.Any(o => Mentions(o, holder))) continue;
                // the whole struct stored
                if (use is { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [var to, LocalVariable read] } && ReferenceEquals(read, holder) && use.NativeWriteSize == size
                    && (to is FieldReference { Field.FieldType: var ft } ? Same(ft, type) : to is LocalVariable { Type: { } lt } && Same(lt, type)))
                    continue;
                // a narrowing: the lane at offset 0
                if (use is { OpCode: OpCode.NumericConvert, Operands: [LocalVariable narrow, TypeAnalysisContext target, _, LocalVariable from] } && ReferenceEquals(from, holder)
                    && Width(target) is { } w0 && w0 < size && PackedStructLaneRecovery.Lane(type, 0, w0) is { } low)
                {
                    rewrites.Add((use, narrow, low.Field, []));
                    continue;
                }
                // (an identity conversion to 32 bits) then a shift right by 8k, its result narrowed to the lane at k
                if (use is { OpCode: OpCode.NumericConvert, Operands: [LocalVariable input, TypeAnalysisContext { FullName: "System.UInt32" or "System.Int32" or "System.UInt64" or "System.Int64" }, _, LocalVariable f2] }
                    && ReferenceEquals(f2, holder) && ShiftLane(instructions, input, type, size) is { } viaConvert)
                {
                    viaConvert.Dead.Add(use);
                    rewrites.Add(viaConvert);
                    continue;
                }
                ok = false;
                break;
            }
            if (!ok || rewrites.Count == 0) continue;
            holder.Type = type;
            foreach (var (at, destination, field, dead) in rewrites)
            {
                foreach (var d in dead) { d.OpCode = OpCode.Nop; d.SetOperands(); }
                at.OpCode = OpCode.Move;
                at.SetOperands(destination, new FieldReference(field, holder, field.Offset));
            }
            count++;
        }
        return count;
    }

    // `input` used once, by `shift = input >>> 8k`; the shift's value (through same-width identity conversions, each used once) is
    // narrowed to the lane's width, or the lane ends the struct. Returns the shift to rewrite as the lane read (destination: the
    // shift's own result) and the instructions made dead.
    private static (Instruction At, IOperand Destination, FieldAnalysisContext Field, List<Instruction> Dead)? ShiftLane(List<Instruction> instructions, LocalVariable input, TypeAnalysisContext type, long size)
    {
        var inputUses = instructions.Where(i => i.Operands.Skip(1).Any(o => Mentions(o, input))).ToList();
        if (inputUses is not [{ OpCode: OpCode.ShiftRightUnsigned, Operands: [LocalVariable result, LocalVariable shifted, Immediate { Value: var amount }] } shift]
            || !ReferenceEquals(shifted, input) || amount % 8 != 0 || amount <= 0 || amount >= size * 8) return null;
        var offset = amount / 8;
        if (PackedStructLaneRecovery.Lane(type, offset, size - offset) is { } tail) return (shift, result, tail.Field, []);
        var value = result;
        for (var hop = 0; hop < 4; hop++)
        {
            var uses = instructions.Where(i => i.Operands.Skip(1).Any(o => Mentions(o, value))).ToList();
            if (uses is not [{ OpCode: OpCode.NumericConvert, Operands: [LocalVariable next, TypeAnalysisContext target, _, LocalVariable from] } convert] || !ReferenceEquals(from, value)) return null;
            if (Width(target) is not { } w) return null;
            if (w < 4) return PackedStructLaneRecovery.Lane(type, offset, w) is { } lane && offset + w <= size ? (shift, result, lane.Field, []) : null;
            value = next;
        }
        return null;
    }

    private static int? Width(TypeAnalysisContext t) => t.FullName switch
    {
        "System.Byte" or "System.SByte" or "System.Boolean" => 1,
        "System.UInt16" or "System.Int16" or "System.Char" => 2,
        "System.UInt32" or "System.Int32" => 4,
        _ => null
    };

    private static bool Same(TypeAnalysisContext a, TypeAnalysisContext b) => ReferenceEquals(a, b) || a.FullName == b.FullName;

    private static bool Mentions(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        MemoryOperand m => m.Base != null && Mentions(m.Base, local) || m.Index != null && Mentions(m.Index, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Mentions(f.Parent, local),
        AddressOf a => Mentions(a.Target, local),
        ArrayAccess a => ReferenceEquals(a.Array, local) || Mentions(a.Index, local),
        ArrayLength a => a.Array is LocalVariable len && ReferenceEquals(len, local),
        _ => false
    };
}
