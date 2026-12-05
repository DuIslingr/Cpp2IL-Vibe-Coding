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
        var tracing = System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_PACKEDPAIR") == "1";
        void Trace(string why) { if (tracing) System.Console.Error.WriteLine($"packed-pair {method.FullName}: {why}"); }
        bool Fail(Instruction use) { Trace($"use {use}"); return false; }
        foreach (var (local, defs) in definitions.ToList())
        {
            if (local.Type?.FullName is not ("System.UInt64" or "System.Int64") || local.IsThis || method.ParameterLocals.Contains(local)) continue;
            TypeAnalysisContext? pair = null;
            var ok = true;
            var unpacks = new List<(Instruction Definition, LocalVariable Whole)>();
            foreach (var def in defs)
            {
                if (def is not { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0, NativeBitCast: 0, Operands: [_, LocalVariable source] }) { Trace($"{local}: def {def}"); ok = false; break; }
                // (gap-verify r6) or ArrayRecovery's exact rebuild of a whole small element loaded into the register:
                // (ulong)(uint)e.f0 | (ulong)(uint)e.f1 << 32 of one struct local e - the register is e
                var whole = source.Type is { } st && Fields(st) != null ? source : PackedWhole(source, definitions);
                if (whole?.Type is not { } sourceType || Fields(sourceType) == null || pair != null && !TrivialConstructorRecovery.SameType(pair, sourceType)) { if (pair != null || whole != null) Trace($"{local}: source {def}"); ok = false; break; }
                if (!ReferenceEquals(whole, source)) unpacks.Add((def, whole));
                pair = sourceType;
            }
            if (!ok || pair == null || Fields(pair) is not { } fields || !uses.TryGetValue(local, out var localUses)) continue;
            var rewrites = new List<(Instruction Instruction, IOperand Destination, FieldAnalysisContext Field, bool Call)>();
            var dead = new List<Instruction>();
            var arguments = new List<(Instruction Call, int Operand, FieldAnalysisContext Field)>();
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
                        if (Integral32(field.FieldType) && Storage(field.FieldType) == narrow.FullName)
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
                    // (gap-verify r6) one half handed to a call as a 32-bit integer / enum argument (GetWork((WORK_INDEX)(arg >> 32)):
                    // the IL's own coercion narrows it) - the field itself
                    case { OpCode: OpCode.Call or OpCode.CallVoid, Operands: [MethodAnalysisContext callee, ..] } when !ReferenceEquals(value, local) || half == 0:
                    {
                        var field = fields.First(f => f.Offset == half);
                        if (!Integral32(field.FieldType)) return false;
                        var first = (use.OpCode == OpCode.Call ? 2 : 1) + (callee.IsStatic ? 0 : 1);
                        var any = false;
                        for (var o = 1; o < use.Operands.Count; o++)
                        {
                            if (!ReferenceEquals(use.Operands[o], value)) continue;
                            var p = o - first;
                            if (p < 0 || p >= callee.Parameters.Count || !Integral32(callee.Parameters[p].ParameterType)) return false;
                            arguments.Add((use, o, field));
                            any = true;
                        }
                        return any && !(use.OpCode == OpCode.Call && ReferenceEquals(use.Operands[1], value));
                    }
                    // (gap-verify r6) a 32-bit compare of one half with a constant (cmp w8, #1 of the low half: argType != 1)
                    case { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual or OpCode.CheckLess or OpCode.CheckGreater
                            or OpCode.CheckLessOrEqual or OpCode.CheckGreaterOrEqual, NativeComparisonSize: 4, Operands: [_, var left, var right] }
                        when ReferenceEquals(left, value) && right is Immediate || ReferenceEquals(right, value) && left is Immediate:
                    {
                        var field = fields.First(f => f.Offset == half);
                        if (!Integral32(field.FieldType)) return false;
                        arguments.Add((use, ReferenceEquals(left, value) ? 1 : 2, field));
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
            if (!localUses.All(u => Classify(u, local, 0, 0) || Fail(u)) || rewrites.Count + arguments.Count == 0) continue;
            local.Type = pair;
            foreach (var (definition, whole) in unpacks) definition.SetOperand(1, whole);
            foreach (var (call, operand, field) in arguments)
                call.SetOperand(operand, new FieldReference(field, local, (int)field.Offset));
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

    // the struct local e when `packed` is (ulong)(uint)e.f0 | (ulong)(uint)e.f1 << 32 (in either order, through unsigned
    // conversions only) with f0 at offset 0 and f1 at offset 4 of e's two-field type; null otherwise
    private static LocalVariable? PackedWhole(LocalVariable packed, Dictionary<LocalVariable, List<Instruction>> definitions)
    {
        Instruction? Single(LocalVariable l) => definitions.TryGetValue(l, out var d) && d.Count == 1 ? d[0] : null;
        if (Single(packed) is not { OpCode: OpCode.Or, Operands: [_, LocalVariable a, LocalVariable b] }) return null;
        (LocalVariable Whole, long Offset, long Shift)? Lane(LocalVariable lane)
        {
            long shift = 0;
            var current = lane;
            for (var depth = 0; depth < 6; depth++)
            {
                switch (Single(current))
                {
                    case { OpCode: OpCode.ShiftLeft, Operands: [_, LocalVariable shifted, Immediate { Value: var by }] } when shift == 0:
                        shift = by; current = shifted; continue;
                    case { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext { FullName: "System.UInt32" or "System.UInt64" }, _, LocalVariable inner] }:
                        current = inner; continue;
                    case { OpCode: OpCode.Move, Operands: [_, FieldReference { Parent: null, Local: { } owner } field] } when field.Field.Offset is 0 or 4 && Single(owner) != null:
                        return (owner, field.Field.Offset, shift);
                    default: return null;
                }
            }
            return null;
        }
        if (Lane(a) is not { } la || Lane(b) is not { } lb || !ReferenceEquals(la.Whole, lb.Whole) || la.Offset == lb.Offset
            || la.Shift != la.Offset * 8 || lb.Shift != lb.Offset * 8) return null;
        return la.Whole;
    }

    // exactly two instance fields of 4 bytes at offsets 0 and 4 (Single / Int32 / UInt32 / such an enum): an 8-byte value type
    private static List<FieldAnalysisContext>? Fields(TypeAnalysisContext type)
    {
        if (!type.IsValueType || type.IsEnumType || TypeSizes.IsScalarValueType(type) || type is GenericInstanceTypeAnalysisContext
            || type.HasAnyGenericParameters()) return null;
        var fields = type.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0).ToList();
        return fields.Count == 2 && fields.Any(f => f.Offset == 0) && fields.Any(f => f.Offset == 4)
            && fields.All(f => Storage(f.FieldType) is "System.Single" or "System.Int32" or "System.UInt32")
            ? fields : null;
    }

    // (an enum field is its underlying integer: EvData.Aregment { ArgType argType @0; int data @4 })
    private static string? Storage(TypeAnalysisContext type) => type.IsEnumType ? type.EnumUnderlyingType?.FullName : type.FullName;
    private static bool Integral32(TypeAnalysisContext? type) => type != null && Storage(type) is "System.Int32" or "System.UInt32";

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
