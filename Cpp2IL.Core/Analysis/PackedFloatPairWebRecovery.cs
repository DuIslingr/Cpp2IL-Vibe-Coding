using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-verify r6) An 8-byte struct of two 4-byte fields (Vector2: x @0, y @4) moved through ONE X register that a phi joins
// (`hitPos = status == 2 ? segA : segB`: ldr x8, [sp, #0x50] on one edge, ldr x8, [sp, #0x48] on the other), then taken apart
// with integer instructions: fmov s9, w8 (the low half = the field at 0), lsr x9, x8, #32; fmov s8, w9 (the high half = the
// field at 4), str x8, [sp, #0x30] (the whole value). The register web was typed as the UInt64 the shift needs, so the IL
// stored a Vector2 into an I8 local and back ("stores V into a I8 local", EvDataManager.CanContact2). When EVERY definition of
// the local is a register copy of a T value and EVERY use is one of
//   a whole move into storage of type T,
//   Int32BitsToSingle((int)L) / Int32BitsToSingle((int)(L >> 32)) through identity 64-bit views, the field at 0 / 4 a Single,
//   (int)L / (int)(L >> 32) where the field at 0 / 4 is an Int32 / UInt32,
// the local becomes T and those reads become the fields. Anything else leaves the method as it was.
public static class PackedFloatPairWebRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var definitions = new Dictionary<LocalVariable, List<Instruction>>();
        var uses = new Dictionary<LocalVariable, List<Instruction>>();
        foreach (var instruction in graph.Instructions)
        {
            if (instruction.Destination is LocalVariable d)
            {
                if (!definitions.TryGetValue(d, out var list)) definitions[d] = list = [];
                list.Add(instruction);
            }
            foreach (var operand in instruction.Operands.Skip(instruction.Destination is LocalVariable ? 1 : 0))
                foreach (var local in Mentioned(operand))
                {
                    if (!uses.TryGetValue(local, out var list)) uses[local] = list = [];
                    if (!list.Contains(instruction)) list.Add(instruction);
                }
        }
        var count = 0;
        foreach (var (local, defs) in definitions.ToList())
        {
            if (local.Type?.FullName is not ("System.UInt64" or "System.Int64") || local.IsThis || method.ParameterLocals.Contains(local)) continue;
            TypeAnalysisContext? pair = null;
            var ok = true;
            foreach (var def in defs)
            {
                if (def is not { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0, NativeBitCast: 0, Operands: [_, LocalVariable { Type: { } sourceType }] }
                    || Fields(sourceType) == null || pair != null && !TrivialConstructorRecovery.SameType(pair, sourceType)) { ok = false; break; }
                pair = sourceType;
            }
            if (!ok || pair == null || Fields(pair) is not { } fields || !uses.TryGetValue(local, out var localUses)) continue;
            var rewrites = new List<(Instruction Instruction, IOperand Destination, FieldAnalysisContext Field, bool Call)>();
            var dead = new List<Instruction>();
            bool Classify(Instruction use, LocalVariable value, int half, int depth)
            {
                if (depth > 6) return false;
                switch (use)
                {
                    // the whole value stored into T storage
                    case { OpCode: OpCode.Move, Operands: [var target, LocalVariable moved] } when half == 0 && ReferenceEquals(moved, local)
                        && use.NativeWriteSize is 0 or 8 && use.NativeBitCast == 0
                        && (target is LocalVariable { Type: { } t } && TrivialConstructorRecovery.SameType(t, pair)
                            || target is FieldReference { Field.FieldType: var ft } && TrivialConstructorRecovery.SameType(ft, pair)):
                        return true;
                    // an identity 64-bit view, or the shift that leaves the high half
                    case { OpCode: OpCode.NumericConvert, Operands: [LocalVariable view, TypeAnalysisContext { FullName: "System.UInt64" or "System.Int64" }, _, LocalVariable viewed] }
                        when ReferenceEquals(viewed, value):
                        return Chain(use, view, half, depth);
                    case { OpCode: OpCode.ShiftRightUnsigned, Operands: [LocalVariable shifted, LocalVariable source, Immediate { Value: 32 }] }
                        when half == 0 && ReferenceEquals(source, value):
                        return Chain(use, shifted, 4, depth);
                    // the 32 bits of one half
                    case { OpCode: OpCode.NumericConvert, Operands: [LocalVariable bits, TypeAnalysisContext { FullName: "System.Int32" or "System.UInt32" } narrow, _, LocalVariable narrowed] }
                        when ReferenceEquals(narrowed, value):
                    {
                        var field = fields.First(f => f.Offset == half);
                        if (field.FieldType.FullName is "System.Int32" or "System.UInt32" && field.FieldType.FullName == narrow.FullName)
                        {
                            rewrites.Add((use, bits, field, false));
                            return true;
                        }
                        if (field.FieldType.FullName != "System.Single" || definitions.GetValueOrDefault(bits)?.Count != 1
                            || !uses.TryGetValue(bits, out var bitsUses) || bitsUses.Count == 0) return false;
                        foreach (var call in bitsUses)
                        {
                            if (call is not { OpCode: OpCode.Call, Operands: [MethodAnalysisContext { Name: "Int32BitsToSingle", DeclaringType.FullName: "System.BitConverter" }, var result, LocalVariable argument] }
                                || !ReferenceEquals(argument, bits)) return false;
                            rewrites.Add((call, result, field, true));
                        }
                        dead.Add(use);
                        return true;
                    }
                    default:
                        return false;
                }
            }
            bool Chain(Instruction use, LocalVariable next, int half, int depth)
            {
                if (definitions.GetValueOrDefault(next)?.Count != 1 || !uses.TryGetValue(next, out var nextUses) || nextUses.Count == 0) return false;
                dead.Add(use);
                return nextUses.All(u => Classify(u, next, half, depth + 1));
            }
            if (!localUses.All(u => Classify(u, local, 0, 0)) || rewrites.Count == 0) continue;
            local.Type = pair;
            foreach (var (instruction, destination, field, call) in rewrites)
            {
                instruction.OpCode = OpCode.Move;
                instruction.SetOperands(destination, new FieldReference(field, local, (int)field.Offset));
                instruction.NativeReadSize = instruction.NativeWriteSize = 0;
                if (call) instruction.ImplicitDefinition = null;
            }
            foreach (var instruction in dead.Distinct())
                if (!rewrites.Any(r => ReferenceEquals(r.Instruction, instruction)))
                {
                    instruction.OpCode = OpCode.Nop;
                    instruction.SetOperands();
                }
            count++;
        }
        return count;
    }

    // exactly two instance fields of 4 bytes at offsets 0 and 4 (Single / Int32 / UInt32): an 8-byte value type
    private static List<FieldAnalysisContext>? Fields(TypeAnalysisContext type)
    {
        if (!type.IsValueType || type.IsEnumType || TypeSizes.IsScalarValueType(type) || type is GenericInstanceTypeAnalysisContext
            || type.HasAnyGenericParameters()) return null;
        var fields = type.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0).ToList();
        return fields.Count == 2 && fields.Any(f => f.Offset == 0) && fields.Any(f => f.Offset == 4)
            && fields.All(f => f.FieldType.FullName is "System.Single" or "System.Int32" or "System.UInt32")
            ? fields : null;
    }

    private static IEnumerable<LocalVariable> Mentioned(IOperand operand)
    {
        switch (operand)
        {
            case LocalVariable l: yield return l; break;
            case AddressOf { Target: var t }: foreach (var m in Mentioned(t)) yield return m; break;
            case MemoryOperand m:
                if (m.Base is { } b) foreach (var x in Mentioned(b)) yield return x;
                if (m.Index is { } i) foreach (var x in Mentioned(i)) yield return x;
                break;
            case FieldReference f: yield return f.Local; break;
            case ArrayAccess a: yield return a.Array; foreach (var x in Mentioned(a.Index)) yield return x; break;
        }
    }
}
