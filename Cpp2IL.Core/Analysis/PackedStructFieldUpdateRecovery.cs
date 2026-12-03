using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-calls r14) A struct of at most 8 bytes held in one X register updated in the register (`s.Count = v` on a copy of
// SaveUgItem { int Count; bool VanishNew; bool FavoriteFlag }):
//   and x8, x0, #0xffffffff00000000     clear exactly the bytes of the fields written
//   orr x1, x8, x20                     put the new value in (zero-extended, shifted to the field's offset), or nothing (= 0)
// Lifted as integer arithmetic on the struct-typed value (verify: `and` on V:SaveUgItem and I8). It is
//   tmp = s; tmp.f = (F)v;
// Only when the mask clears whole integral/bool/enum fields and keeps every other byte of the struct, the cleared fields are
// exactly one, the value or'ed in is that field's value at its offset (a
// local of an integral type no wider than the field, shifted left by 8*offset, or a constant), the masked value is used only
// by that or, and the or's result is typed as the struct by its use. Runs in SSA form, after typing.
public static class PackedStructFieldUpdateRecovery
{
    // (gap-calls r14) the struct BUILT in a register: `orr x1, x8, #0x900000000` (SessionEventData { int stationIndex; type } =
    // index | 9 << 32) typed as the struct - every part of the or (and of nested ors) is one field's value at its offset (a local
    // no wider than the field, shifted by 8*offset) or constant bytes; fields no part covers are 0; constant bits in padding
    // refuse. tmp = default(T); tmp.f = part ...; result = tmp
    private static int Constructions(MethodAnalysisContext method, Cpp2IL.Core.Graphs.ISILControlFlowGraph graph,
        Dictionary<LocalVariable, List<Instruction>> uses, Dictionary<LocalVariable, Instruction> definitions, ref int serial)
    {
        var count = 0;
        foreach (var block in graph.Blocks)
        foreach (var or in block.Instructions.ToList())
        {
            if (or is not { OpCode: OpCode.Or, Operands: [LocalVariable built, _, _] } || built.Type is not { IsValueType: true, IsEnumType: false } structType
                || TypeSizes.IsScalarValueType(structType) || structType.HasAnyGenericParameters() || structType is GenericInstanceTypeAnalysisContext
                || Arm64HfaLayout.Fields(structType) != null) continue;
            var size = TypeSizes.UnboxedSize(structType, 8);
            if (size is <= 0 or > 8 || PackedStructArgumentRecovery.Lanes(structType, size) is not { } lanes) continue;
            // the parts: or operands, through nested ors used only here
            var parts = new List<IOperand>();
            var consumed = new List<Instruction>();
            bool Collect(IOperand operand, int depth)
            {
                if (depth < 4 && operand is LocalVariable local && definitions.TryGetValue(local, out var d) && d is { OpCode: OpCode.Or, Operands: [_, var l, var r] }
                    && uses.TryGetValue(local, out var u) && u.Count == 1)
                { consumed.Add(d); return Collect(l, depth + 1) && Collect(r, depth + 1); }
                // a register a constant was moved into (mov x9, #0x900000000: propagated only later)
                if (operand is LocalVariable constantLocal && definitions.TryGetValue(constantLocal, out var cd) && cd is { OpCode: OpCode.Move, Operands: [_, Immediate constantValue] })
                { parts.Add(constantValue); return true; }
                parts.Add(operand); return true;
            }
            if (!Collect(or.Operands[1], 0) || !Collect(or.Operands[2], 0)) continue;
            ulong constant = 0;
            var values = new Dictionary<long, IOperand>();   // field offset -> value
            var shifts = new List<Instruction>();
            var newPhis = new List<(Instruction Original, Instruction Phi)>();
            var valid = true;
            foreach (var part in parts)
            {
                if (part is Immediate { Value: var bits }) { constant |= unchecked((ulong)bits); continue; }
                if (part is not LocalVariable value) { valid = false; break; }
                long offset = 0; var inner = value;
                TypeAnalysisContext? partType = null;
                if (definitions.TryGetValue(value, out var shift) && shift is { OpCode: OpCode.ShiftLeft, Operands: [_, LocalVariable shifted, Immediate { Value: var amount }] }
                    && amount % 8 == 0 && uses.TryGetValue(value, out var su) && su.Count == 1)
                { offset = amount / 8; inner = shifted; shifts.Add(shift); }
                // (gap-calls r15) a phi of one field's shifted value on some paths and 0 on the others (BattleViewUISystem
                // .CMD_StartCommWait: x22 = cond ? cset << 32 : 0, then `orr x2, x21, x22` = MsgShowParam { MsgAfterglow, IsKeyWait }):
                // the field's value is the phi of the unshifted values and 0
                else if (definitions.TryGetValue(value, out var phi) && phi.OpCode == OpCode.Phi && uses.TryGetValue(value, out var pu) && pu.Count == 1
                    && PhiOfShifted(phi, definitions, uses) is ({ } phiAmount, { } phiInputs, { } phiType) && phiAmount % 8 == 0)
                {
                    offset = phiAmount / 8;
                    inner = new LocalVariable("packed_phi_" + serial, new Register(null, "packed_phi_" + serial), phiType);
                    serial++;
                    newPhis.Add((phi, new Instruction(phi.Index, OpCode.Phi, new List<IOperand> { inner }.Concat(phiInputs).ToList())));
                    partType = phiType;
                }
                var lane = lanes.FirstOrDefault(l => l.Offset == offset);
                var innerType = (partType ?? inner.Type) is { IsEnumType: true } e ? e.EnumUnderlyingType : partType ?? inner.Type;
                if (lane.Field == null || values.ContainsKey(offset) || innerType == null || !TypeSizes.IsScalarValueType(innerType)
                    || innerType.FullName is "System.Single" or "System.Double"
                    || TypeSizes.UnboxedSize(innerType, 8) > TypeSizes.UnboxedSize(lane.Storage, 8)) { valid = false; break; }
                values[offset] = inner;
            }
            if (!valid || values.Count == 0) continue;
            // the constant's bytes: inside fields no value covers, nothing in padding or under a value
            var covered = new bool[8];
            foreach (var lane in lanes) for (var b = lane.Offset; b < lane.Offset + TypeSizes.UnboxedSize(lane.Storage, 8); b++) covered[b] = true;
            for (var b = 0; b < 8; b++)
            {
                var byteValue = (constant >> (8 * b)) & 0xFF;
                if (byteValue == 0) continue;
                if (!covered[b] || b >= size) { valid = false; break; }
                var owner = lanes.First(l => l.Offset <= b && b < l.Offset + TypeSizes.UnboxedSize(l.Storage, 8));
                if (values.ContainsKey(owner.Offset)) { valid = false; break; }
            }
            if (!valid) continue;
            var temp = new LocalVariable("packed_build_" + serial, new Register(null, "packed_build_" + serial), structType);
            serial++;
            method.Locals.Add(temp);
            var built2 = new List<Instruction> { new(or.Index, OpCode.Move, temp, new DefaultStructValue(structType)) };
            foreach (var lane in lanes)
            {
                var width = TypeSizes.UnboxedSize(lane.Storage, 8);
                if (values.TryGetValue(lane.Offset, out var v)) built2.Add(new(or.Index, OpCode.Move, new FieldReference(lane.Field, temp, (int)lane.Offset), v));
                else
                {
                    var bits = (constant >> (int)(8 * lane.Offset)) & (width >= 8 ? ulong.MaxValue : (1UL << (int)(8 * width)) - 1);
                    if (bits != 0) built2.Add(new(or.Index, OpCode.Move, new FieldReference(lane.Field, temp, (int)lane.Offset), new Immediate(unchecked((long)bits))));
                }
            }
            foreach (var (original, replacement) in newPhis)
            {
                var phiBlock = graph.Blocks.First(bl => bl.Instructions.Contains(original));
                phiBlock.Instructions.Insert(phiBlock.Instructions.IndexOf(original), replacement);
                method.Locals.Add((LocalVariable)replacement.Operands[0]);
            }
            var at = block.Instructions.IndexOf(or);
            block.Instructions.InsertRange(at, built2);
            or.OpCode = OpCode.Move; or.SetOperands(built, temp);
            foreach (var dead in consumed.Concat(shifts)) { dead.OpCode = OpCode.Nop; dead.SetOperands(); }
            count++;
        }
        return count;
    }

    // a phi whose every input is a value shifted left by one amount (the shift used only there) or zero: (amount, the unshifted
    // inputs with 0 for the zeros, their common type); nulls otherwise
    private static (long?, List<IOperand>?, TypeAnalysisContext?) PhiOfShifted(Instruction phi, Dictionary<LocalVariable, Instruction> definitions,
        Dictionary<LocalVariable, List<Instruction>> uses)
    {
        long? amount = null; TypeAnalysisContext? type = null;
        var inputs = new List<IOperand>();
        foreach (var input in phi.Operands.Skip(1))
        {
            if (input is Immediate { Value: 0 }
                || input is LocalVariable zero && definitions.TryGetValue(zero, out var zd) && zd is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 }] })
            { inputs.Add(new Immediate(0)); continue; }
            // (a 64-bit identity conversion of the shift between, each step used only by the next)
            var shiftedOperand = input;
            if (shiftedOperand is LocalVariable converted && definitions.TryGetValue(converted, out var cd)
                && cd is { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext { FullName: "System.UInt64" or "System.Int64" }, TypeAnalysisContext { FullName: "System.UInt64" or "System.Int64" }, LocalVariable beforeConvert] }
                && uses.TryGetValue(converted, out var cu) && cu.Count == 1)
                shiftedOperand = beforeConvert;
            if (shiftedOperand is not LocalVariable shiftedLocal || !definitions.TryGetValue(shiftedLocal, out var sd)
                || sd is not { OpCode: OpCode.ShiftLeft, Operands: [_, LocalVariable unshifted, Immediate { Value: var by }] }
                || !uses.TryGetValue(shiftedLocal, out var su) || su.Count != 1 || amount != null && amount != by) return (null, null, null);
            // the value shifted, back through 64-bit identity conversions, plain copies and a zero-extension to 64 bits (conv.u8 of
            // a bool / byte / ushort / uint) to the narrow value (CMD_StartCommWait: cset -> x9 -> (ulong) -> << 32)
            for (var step = 0; step < 6 && unshifted.Type?.FullName is "System.UInt64" or "System.Int64" && definitions.TryGetValue(unshifted, out var wd); step++)
            {
                if (wd is { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext { FullName: "System.UInt64" or "System.Int64" }, TypeAnalysisContext { FullName: var fromName }, LocalVariable before] }
                    && (fromName is "System.UInt64" or "System.Int64"
                        // (a bool is 0 or 1 whatever the extension)
                        || before.Type?.FullName == "System.Boolean"
                        || fromName is "System.Byte" or "System.UInt16" or "System.UInt32" && before.Type?.FullName is "System.Byte" or "System.UInt16" or "System.UInt32"))
                    unshifted = before;
                else if (wd is { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0, Operands: [_, LocalVariable copied] }) unshifted = copied;
                else break;
            }
            if (unshifted.Type is not { } t || type != null && !TrivialConstructorRecovery.SameType(type, t)) return (null, null, null);
            amount = by; type = t; inputs.Add(unshifted);
        }
        return amount == null ? (null, null, null) : (amount, inputs, type);
    }

    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var instructions = graph.Instructions.ToList();
        var uses = new Dictionary<LocalVariable, List<Instruction>>();
        var definitions = new Dictionary<LocalVariable, Instruction>();
        foreach (var instruction in instructions)
        {
            if (instruction.Destination is LocalVariable defined) definitions[defined] = instruction;
            for (var k = 0; k < instruction.Operands.Count; k++)
            {
                if (k == 0 && instruction.Destination != null && ReferenceEquals(instruction.Operands[0], instruction.Destination)) continue;
                if (instruction.Operands[k] is LocalVariable used)
                {
                    if (!uses.TryGetValue(used, out var list)) uses[used] = list = new List<Instruction>();
                    list.Add(instruction);
                }
            }
        }
        var count = 0;
        var serial = 0;
        count += Constructions(method, graph, uses, definitions, ref serial);
        foreach (var block in graph.Blocks)
        foreach (var and in block.Instructions.ToList())
        {
            if (and is not { OpCode: OpCode.And, Operands: [LocalVariable masked, var x, var y] }) continue;
            var (source, maskOperand) = x is LocalVariable { Type: { IsValueType: true } } ? (x as LocalVariable, y) : (y as LocalVariable, x);
            if (source?.Type is not { IsValueType: true, IsEnumType: false } structType || TypeSizes.IsScalarValueType(structType)
                || structType.HasAnyGenericParameters() || structType is GenericInstanceTypeAnalysisContext || Arm64HfaLayout.Fields(structType) != null
                || maskOperand is not Immediate { Value: var maskValue }) continue;
            var size = TypeSizes.UnboxedSize(structType, 8);
            if (size is <= 0 or > 8 || PackedStructArgumentRecovery.Lanes(structType, size) is not { } lanes) continue;
            var mask = unchecked((ulong)maskValue);
            byte MaskByte(long b) => (byte)(mask >> (int)(8 * b));
            // every field kept or cleared whole; every struct byte no field covers (padding) may be anything
            var cleared = new List<(FieldAnalysisContext Field, long Offset, TypeAnalysisContext Storage)>();
            var valid = true;
            foreach (var lane in lanes)
            {
                var width = TypeSizes.UnboxedSize(lane.Storage, 8);
                var bytes = Enumerable.Range(0, (int)width).Select(b => MaskByte(lane.Offset + b)).ToList();
                if (bytes.All(b => b == 0xFF)) continue;
                if (bytes.All(b => b == 0)) { cleared.Add(lane); continue; }
                valid = false;
            }
            if (!valid || cleared.Count == 0 || !uses.TryGetValue(masked, out var maskedUses) || maskedUses.Count != 1) continue;
            var next = maskedUses[0];
            var temp = new LocalVariable("packed_update_" + serial, new Register(null, "packed_update_" + serial), structType);
            serial++;
            var stores = new List<Instruction>();
            LocalVariable result;
            Instruction replaced;
            // (the or's result is typed as the struct by its use: an argument / store of the struct; a masked lane READ - and with
            // a field's mask feeding an int - is no update)
            if (next is { OpCode: OpCode.Or, Operands: [LocalVariable orResult, var a, var b] } && (ReferenceEquals(a, masked) || ReferenceEquals(b, masked))
                && orResult.Type != null && TrivialConstructorRecovery.SameType(orResult.Type, structType))
            {
                if (cleared.Count != 1) continue;
                var lane = cleared[0];
                var laneWidth = TypeSizes.UnboxedSize(lane.Storage, 8);
                var part = ReferenceEquals(a, masked) ? b : a;
                IOperand? value = null;
                if (part is Immediate { Value: var constant })
                {
                    var bits = unchecked((ulong)constant);
                    // nothing outside the field's bytes
                    if (laneWidth < 8 && (bits & ~(((1UL << (int)(8 * laneWidth)) - 1) << (int)(8 * lane.Offset))) != 0
                        || laneWidth == 8 && lane.Offset != 0) continue;
                    value = new Immediate(unchecked((long)(bits >> (int)(8 * lane.Offset))));
                }
                else if (part is LocalVariable partLocal)
                {
                    var shifted = partLocal;
                    if (lane.Offset != 0)
                    {
                        if (!definitions.TryGetValue(partLocal, out var shift) || shift is not { OpCode: OpCode.ShiftLeft, Operands: [_, LocalVariable inner, Immediate { Value: var amount }] }
                            || amount != 8 * lane.Offset || !uses.TryGetValue(partLocal, out var shiftUses) || shiftUses.Count != 1) continue;
                        shifted = inner;
                    }
                    // a value no wider than the field (its high bits zero: the W register write zero-extends)
                    if (shifted.Type is not { } valueType || !TypeSizes.IsScalarValueType(valueType) && !valueType.IsEnumType
                        || (valueType.IsEnumType ? valueType.EnumUnderlyingType : valueType)?.FullName is "System.Single" or "System.Double" or null
                        || TypeSizes.UnboxedSize(valueType.IsEnumType ? valueType.EnumUnderlyingType! : valueType, 8) > laneWidth) continue;
                    value = shifted;
                }
                if (value == null) continue;
                stores.Add(new Instruction(next.Index, OpCode.Move, new FieldReference(lane.Field, temp, (int)lane.Offset), value));
                result = orResult;
                replaced = next;
            }
            else continue;
            method.Locals.Add(temp);
            // tmp = s at the and; the field stores and `result = tmp` where the or was
            var andBlock = block;
            var copyIn = new Instruction(and.Index, OpCode.Move, temp, source);
            if (ReferenceEquals(replaced, and))
            {
                var at = andBlock.Instructions.IndexOf(and);
                andBlock.Instructions.InsertRange(at, new[] { copyIn }.Concat(stores));
                and.OpCode = OpCode.Move; and.SetOperands(masked, temp);
            }
            else
            {
                var at = andBlock.Instructions.IndexOf(and);
                and.OpCode = OpCode.Move; and.SetOperands(temp, source);
                var orBlock = graph.Blocks.First(bl => bl.Instructions.Contains(replaced));
                var orAt = orBlock.Instructions.IndexOf(replaced);
                orBlock.Instructions.InsertRange(orAt, stores);
                replaced.OpCode = OpCode.Move; replaced.SetOperands(result, temp);
            }
            result.Type = structType;
            count++;
        }
        return count;
    }
}
