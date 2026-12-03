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
// exactly one (or, with nothing or'ed in, any number set to 0), the value or'ed in is that field's value at its offset (a
// local of an integral type no wider than the field, shifted left by 8*offset, or a constant), and the masked value is used
// only by that or. Runs in SSA form, after typing.
public static class PackedStructFieldUpdateRecovery
{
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
            if (next is { OpCode: OpCode.Or, Operands: [LocalVariable orResult, var a, var b] } && (ReferenceEquals(a, masked) || ReferenceEquals(b, masked)))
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
            else
            {
                // nothing or'ed in: the cleared fields are zero, the masked value itself is the struct
                result = masked;
                replaced = and;
                foreach (var lane in cleared)
                    stores.Add(new Instruction(and.Index, OpCode.Move, new FieldReference(lane.Field, temp, (int)lane.Offset), new Immediate(0)));
                if (!ReferenceEquals(next, and) && next.OpCode is OpCode.And or OpCode.Or or OpCode.Xor or OpCode.Add or OpCode.Subtract
                    or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned or OpCode.NumericConvert) continue;   // still arithmetic
            }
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
