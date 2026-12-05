using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-verify r6, generalised r7) A struct of at most 8 bytes whose fields are all scalars (Vector2 {x, y}; EvData.Aregment
// {ArgType, int}; HILL_BACK_DATA {bool, ushort, ushort}; ValueTuple<int, int>; Nullable<enum>) moved through ONE X register
// and taken apart with integer instructions: `lsr x9, x8, #32` / `and x9, x8, #0xffff` / `ubfx` / a W-register view, fmov
// s, w for a float field, a whole store. The register web was typed as the UInt64 those instructions need, so the IL stored a
// T into an I8 local and back ("stores V into a I8 local", EvDataManager.CanContact2, EncountDataWork.GetUrayamaIndex). When
// EVERY definition of the local is a copy of a T value (a T local or a T field, or ArrayRecovery's exact lane rebuild
// (ulong)(uint)e.f0 | (ulong)(uint)e.f1 << k of one T local) and EVERY use, through identity 64-bit views, register copies,
// unsigned right shifts by whole bytes, byte masks and narrowing conversions, ends at
//   a whole move into storage of type T,
//   a value that is exactly one field (its bytes, zero above them when the field is unsigned and narrower than the result),
//   Int32BitsToSingle of a float field's 4 bytes,
//   a call argument / 32-bit compare with a constant of exactly one integer field,
// the local becomes T and each such end reads the field. Anything else leaves the method as it was.
public static class PackedFloatPairWebRecovery
{
    private sealed record Lane(FieldAnalysisContext Field, long Offset, int Size, char Kind);   // Kind: U unsigned, S signed, F float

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
            foreach (var operand in instruction.Operands)
            {
                if (operand is LocalVariable && ReferenceEquals(operand, instruction.Destination)) continue;
                foreach (var local in Mentioned(operand))
                {
                    if (!uses.TryGetValue(local, out var list)) uses[local] = list = [];
                    if (!list.Contains(instruction)) list.Add(instruction);
                }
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
            var interesting = tracing && defs.Any(d => d.Operands.Count == 2 && (d.Operands[1] is LocalVariable { Type: { IsValueType: true, IsEnumType: false } vt } && !TypeSizes.IsScalarValueType(vt)
                || d.Operands[1] is FieldReference { Field.FieldType: { IsValueType: true, IsEnumType: false } vf } && !TypeSizes.IsScalarValueType(vf)));
            var unpacks = new List<(Instruction Definition, LocalVariable Whole)>();
            var zeros = new List<Instruction>();
            foreach (var def in defs)
            {
                // (r7) a zero constant is default(T) once the other definitions name T (a Nullable<T> null: X8 = 0)
                if (def is { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0, Operands: [_, Immediate { Value: 0 }] }) { zeros.Add(def); continue; }
                // (r7) the result of a call returning T in X0 (Dictionary<K, ValueTuple<SYSFLAG_INDEX, ItemNo>>.get_Item)
                if (def is { OpCode: OpCode.Call, Operands: [MethodAnalysisContext { ReturnType: { } returned }, LocalVariable result, ..] }
                    && ReferenceEquals(result, local) && Lanes(returned) != null)
                {
                    if (pair != null && !TrivialConstructorRecovery.SameType(pair, returned)) { ok = false; break; }
                    pair = returned;
                    continue;
                }
                if (def is not { OpCode: OpCode.Move, NativeWriteSize: 0, NativeBitCast: 0, Operands: [_, var source] }
                    || source is not (LocalVariable or FieldReference)) { if (interesting) Trace($"{local}: def {def}"); ok = false; break; }
                TypeAnalysisContext? sourceType = null;
                if (source is FieldReference { Field.FieldType: var ft } && Lanes(ft) != null) sourceType = ft;
                else if (source is LocalVariable l)
                {
                    // (r7) a register copy, or a whole load of a frame slot of type T (ldr x8, [sp, #0x48] of a Vector2 local)
                    if (def.NativeReadSize != 0 && !(l.Register.Name?.StartsWith("stack_", System.StringComparison.Ordinal) == true
                            && l.Type is { } slotType && Lanes(slotType) != null && def.NativeReadSize == 8))
                    { if (interesting) Trace($"{local}: read {def}"); ok = false; break; }
                    if (l.Type is { } lt && Lanes(lt) != null) sourceType = lt;
                    else if (PackedWhole(l, definitions) is { Type: { } wt } whole) { sourceType = wt; unpacks.Add((def, whole)); }
                }
                if (sourceType == null || pair != null && !TrivialConstructorRecovery.SameType(pair, sourceType))
                { if (interesting) Trace($"{local}: source {def}"); ok = false; break; }
                pair = sourceType;
            }
            if (!ok || pair == null || Lanes(pair) is not { } lanes || !uses.TryGetValue(local, out var localUses)) continue;
            if (interesting) Trace($"{local}: candidate {pair.FullName}");
            var rewrites = new List<(Instruction Instruction, IOperand Destination, Lane Lane, bool Call)>();
            var dead = new List<Instruction>();
            var arguments = new List<(Instruction Use, int Operand, Lane Lane)>();
            Lane? Exact(long offset, long available) => lanes.FirstOrDefault(l => l.Offset == offset && l.Size == available);
            // the value's bytes [0, available) are T's bytes [offset, offset + available); zeroAbove: the bits above them are 0
            bool Classify(Instruction use, LocalVariable value, long offset, long available, bool zeroAbove, int depth)
            {
                if (depth > 8 || available <= 0) return false;
                switch (use)
                {
                    case { OpCode: OpCode.Move, Operands: [var target, LocalVariable moved] } when ReferenceEquals(moved, local) && ReferenceEquals(value, local)
                        && use.NativeWriteSize is 0 or 8 && use.NativeBitCast == 0
                        && (target is LocalVariable { Type: { } t } && TrivialConstructorRecovery.SameType(t, pair)
                            || target is FieldReference { Field.FieldType: var ft } && TrivialConstructorRecovery.SameType(ft, pair)):
                        return true;
                    // a register copy
                    case { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0, NativeBitCast: 0, Operands: [LocalVariable copy, LocalVariable copied] }
                        when ReferenceEquals(copied, value) && copy.Type?.FullName is "System.UInt64" or "System.Int64" or null && !ReferenceEquals(copy, local):
                        return Chain(use, copy, offset, available, zeroAbove, depth);
                    // an identity 64-bit view
                    case { OpCode: OpCode.NumericConvert, Operands: [LocalVariable view, TypeAnalysisContext { FullName: "System.UInt64" or "System.Int64" }, _, LocalVariable viewed] }
                        when ReferenceEquals(viewed, value):
                        return Chain(use, view, offset, available, zeroAbove, depth);
                    case { OpCode: OpCode.ShiftRightUnsigned, Operands: [LocalVariable shifted, LocalVariable source, Immediate { Value: var by }] }
                        when ReferenceEquals(source, value) && by > 0 && by % 8 == 0 && by / 8 < available:
                        return Produce(use, shifted, offset + by / 8, available - by / 8, true, 8, depth);
                    case { OpCode: OpCode.And, Operands: [LocalVariable masked, var x, var y] }
                        when Constant(ReferenceEquals(x, value) ? y : ReferenceEquals(y, value) ? x : null) is { } mask
                            && (mask is 0xFF or 0xFFFF or 0xFFFFFF or 0xFFFFFFFF
                                // (r7) bit 0 of a bool field is the bool (tst x8, #1 of a Nullable's hasValue)
                                || mask == 1 && lanes.Any(l => l.Offset == offset && l.Size == 1 && Storage(l.Field.FieldType) == "System.Boolean")):
                    {
                        var bytes = mask switch { 1 => 1, 0xFF => 1, 0xFFFF => 2, 0xFFFFFF => 3, _ => 4 };
                        var width = masked.Type?.FullName is "System.UInt32" or "System.Int32" ? 4 : 8;
                        return Produce(use, masked, offset, System.Math.Min(available, bytes), true, width, depth);
                    }
                    // (r7) a test of one field's bytes in place: (x & (0xFF.. << 8k)) compared with 0 only (tst x8, #0xff00000000 of a
                    // Nullable's hasValue at offset 4) - the field, compared with 0
                    case { OpCode: OpCode.And, Operands: [LocalVariable tested, var x, var y] }
                        when Constant(ReferenceEquals(x, value) ? y : ReferenceEquals(y, value) ? x : null) is { } inPlace and > 0
                            && System.Numerics.BitOperations.TrailingZeroCount((ulong)inPlace) is var low && low % 8 == 0 && low > 0
                            && ((ulong)inPlace >> low) is 0xFF or 0xFFFF or 0xFFFFFFFF or 1
                            && low / 8 < available:
                    {
                        var at = offset + low / 8;
                        var span = ((ulong)inPlace >> low) switch { 0xFF or 1 => 1, 0xFFFF => 2, _ => 4 };
                        if (lanes.FirstOrDefault(l => l.Offset == at && l.Size == span && l.Kind != 'F') is not { } lane
                            || ((ulong)inPlace >> low) == 1 && Storage(lane.Field.FieldType) != "System.Boolean"
                            || !OnlyZeroTests(tested, 0)) return false;
                        rewrites.Add((use, tested, lane, false));
                        return true;
                    }
                    // (r7) the 32-bit compare's subtraction (cmp w8, #0 lowered as w8 - 0 feeding the flags)
                    case { OpCode: OpCode.Subtract or OpCode.Add, NativeArithmeticSize: 4, Operands: [_, var p, var q] }
                        when ReferenceEquals(p, value) && Constant(q) != null || ReferenceEquals(q, value) && Constant(p) != null:
                    {
                        if (FieldOf(offset, available, zeroAbove, 4) is not { } lane) return false;
                        arguments.Add((use, ReferenceEquals(p, value) ? 1 : 2, lane));
                        return true;
                    }
                    case { OpCode: OpCode.NumericConvert, Operands: [LocalVariable bits, TypeAnalysisContext narrow, _, LocalVariable narrowed] }
                        when ReferenceEquals(narrowed, value) && Size(narrow) is > 0 and < 8 && !IsFloat(narrow):
                    {
                        var n = Size(narrow);
                        // Int32BitsToSingle of a float field's bits
                        if (n == 4 && System.Math.Min(available, 4) == 4 && Exact(offset, 4) is { Kind: 'F' } floatLane)
                        {
                            if (definitions.GetValueOrDefault(bits)?.Count != 1 || !uses.TryGetValue(bits, out var bitsUses) || bitsUses.Count == 0) return false;
                            foreach (var call in bitsUses)
                            {
                                if (call is not { OpCode: OpCode.Call, Operands: [MethodAnalysisContext { Name: "Int32BitsToSingle", DeclaringType.FullName: "System.BitConverter" }, var result, LocalVariable argument] }
                                    || !ReferenceEquals(argument, bits)) return false;
                                rewrites.Add((call, result, floatLane, true));
                            }
                            dead.Add(use);
                            return true;
                        }
                        return Produce(use, bits, offset, System.Math.Min(available, n), zeroAbove || available >= n, n, depth);
                    }
                    // one field handed to a call as an integer / enum argument (the IL's own coercion narrows the value)
                    case { OpCode: OpCode.Call or OpCode.CallVoid, Operands: [MethodAnalysisContext callee, ..] }:
                    {
                        var first = (use.OpCode == OpCode.Call ? 2 : 1) + (callee.IsStatic ? 0 : 1);
                        var any = false;
                        for (var o = 1; o < use.Operands.Count; o++)
                        {
                            if (!ReferenceEquals(use.Operands[o], value)) continue;
                            var p = o - first;
                            if (p < 0 || p >= callee.Parameters.Count || Size(callee.Parameters[p].ParameterType) is not (1 or 2 or 4) || IsFloat(callee.Parameters[p].ParameterType)
                                || FieldOf(offset, available, zeroAbove, Size(callee.Parameters[p].ParameterType)) is not { } lane) return false;
                            arguments.Add((use, o, lane));
                            any = true;
                        }
                        return any && !(use.OpCode == OpCode.Call && ReferenceEquals(use.Operands[1], value));
                    }
                    // a 32- or 64-bit compare of one field with a constant (cmp w8, #1; tst of a masked hasValue byte)
                    case { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual or OpCode.CheckLess or OpCode.CheckGreater
                            or OpCode.CheckLessOrEqual or OpCode.CheckGreaterOrEqual, NativeComparisonSize: 4 or 8, Operands: [_, var left, var right] }
                        when ReferenceEquals(left, value) && !ReferenceEquals(right, value) || ReferenceEquals(right, value) && !ReferenceEquals(left, value):
                    {
                        // against a constant, or (r7) at 32 bits against another 32-bit value (cmp w13, w12 of Item2)
                        var other = ReferenceEquals(left, value) ? right : left;
                        if (Constant(other) == null && !(use.NativeComparisonSize == 4 && other is LocalVariable { Type: var ot } && Size(ot) == 4)) return false;
                        if (FieldOf(offset, available, zeroAbove, use.NativeComparisonSize) is not { } lane) return false;
                        arguments.Add((use, ReferenceEquals(left, value) ? 1 : 2, lane));
                        return true;
                    }
                    default:
                        Trace($"  at +{offset}/{available} z={zeroAbove}: {use}");
                        return false;
                }
            }
            // every use of `tested` (through identity 64/32-bit conversions and copies) compares it with 0 for (in)equality
            bool OnlyZeroTests(LocalVariable tested, int depth)
            {
                if (depth > 4 || definitions.GetValueOrDefault(tested)?.Count != 1 || !uses.TryGetValue(tested, out var testUses) || testUses.Count == 0) return false;
                foreach (var t in testUses)
                {
                    if (t is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var a, var b] }
                        && (ReferenceEquals(a, tested) ? Constant(b) : ReferenceEquals(b, tested) ? Constant(a) : null) == 0) continue;
                    if (t is { OpCode: OpCode.NumericConvert, Operands: [LocalVariable next, TypeAnalysisContext { FullName: "System.UInt64" or "System.Int64" }, _, var from] }
                        && ReferenceEquals(from, tested) && OnlyZeroTests(next, depth + 1)) continue;
                    if (t is { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0, Operands: [LocalVariable copy, var copied] }
                        && ReferenceEquals(copied, tested) && OnlyZeroTests(copy, depth + 1)) continue;
                    return false;
                }
                return true;
            }
            // an immediate, or a local defined once as one (the flag lowering's TEST_FLAGS_RIGHT = (ulong)k)
            long? Constant(IOperand? operand)
            {
                for (var depth = 0; depth < 4; depth++)
                {
                    if (operand is Immediate { Value: var v }) return v;
                    if (operand is not LocalVariable l || definitions.GetValueOrDefault(l) is not [var d]) return null;
                    operand = d switch
                    {
                        { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, Immediate imm] } => imm,
                        { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext, _, Immediate inner] } => inner,
                        { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext { FullName: "System.UInt64" or "System.Int64" }, _, var inner] } => inner,
                        _ => null,
                    };
                }
                return null;
            }
            // the integer field a consumer of `width` bytes sees: exactly its bytes, or (unsigned) fewer with zeros above
            Lane? FieldOf(long offset, long available, bool zeroAbove, int width)
            {
                var seen = System.Math.Min(available, width);
                if (Exact(offset, seen) is not { Kind: not 'F' } lane) return null;
                return lane.Size == width || zeroAbove && lane.Kind == 'U' ? lane : null;
            }
            // `produced` (a result of `width` bytes) now holds T's bytes [offset, offset + available): exactly a field - read it
            // there; otherwise follow it
            bool Produce(Instruction use, LocalVariable produced, long offset, long available, bool zeroAbove, int width, int depth)
            {
                if (FieldOf(offset, available, zeroAbove, width) is { } lane && available == lane.Size)
                {
                    rewrites.Add((use, produced, lane, false));
                    return true;
                }
                return Chain(use, produced, offset, available, zeroAbove, depth);
            }
            bool Chain(Instruction use, LocalVariable next, long offset, long available, bool zeroAbove, int depth)
            {
                if (definitions.GetValueOrDefault(next)?.Count != 1 || !uses.TryGetValue(next, out var nextUses) || nextUses.Count == 0) return false;
                dead.Add(use);
                return nextUses.All(u => Classify(u, next, offset, available, zeroAbove, depth + 1));
            }
            if (!localUses.All(u => Classify(u, local, 0, 8, true, 0) || Fail(u)) || rewrites.Count + arguments.Count == 0) continue;
            local.Type = pair;
            foreach (var (definition, whole) in unpacks) definition.SetOperand(1, whole);
            foreach (var zero in zeros) zero.SetOperand(1, new DefaultStructValue(pair));
            foreach (var (use, operand, lane) in arguments)
                use.SetOperand(operand, new FieldReference(lane.Field, local, (int)lane.Offset));
            foreach (var (instruction, destination, lane, call) in rewrites)
            {
                instruction.OpCode = OpCode.Move;
                instruction.SetOperands(destination, new FieldReference(lane.Field, local, (int)lane.Offset));
                instruction.NativeReadSize = instruction.NativeWriteSize = 0;
                instruction.NativeLogicalSize = 0;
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

    // the struct local e when `packed` is an Or of lanes (ulong)(unsigned)e.f << 8 * offset(f), through unsigned conversions only,
    // one per instance field of e's type, all of one single-definition local e; null otherwise
    private static LocalVariable? PackedWhole(LocalVariable packed, Dictionary<LocalVariable, List<Instruction>> definitions)
    {
        Instruction? Single(LocalVariable l) => definitions.TryGetValue(l, out var d) && d.Count == 1 ? d[0] : null;
        (LocalVariable Whole, long Offset, long Shift)? LaneOf(LocalVariable lane)
        {
            long shift = 0;
            var current = lane;
            for (var depth = 0; depth < 6; depth++)
            {
                switch (Single(current))
                {
                    case { OpCode: OpCode.ShiftLeft, Operands: [_, LocalVariable shifted, Immediate { Value: var by }] } when shift == 0:
                        shift = by; current = shifted; continue;
                    case { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext { FullName: "System.UInt32" or "System.UInt64" or "System.UInt16" or "System.Byte" }, _, LocalVariable inner] }:
                        current = inner; continue;
                    case { OpCode: OpCode.Move, Operands: [_, FieldReference { Parent: null, Local: { } owner } field] } when Single(owner) != null:
                        return (owner, field.Offset, shift);
                    default: return null;
                }
            }
            return null;
        }
        var parts = new List<(LocalVariable Whole, long Offset, long Shift)>();
        var pending = new Stack<LocalVariable>();
        pending.Push(packed);
        while (pending.TryPop(out var node))
        {
            if (parts.Count > 8) return null;
            if (Single(node) is { OpCode: OpCode.Or, Operands: [_, LocalVariable a, LocalVariable b] }) { pending.Push(a); pending.Push(b); continue; }
            if (LaneOf(node) is not { } part) return null;
            parts.Add(part);
        }
        if (parts.Count < 2 || parts.Any(p => !ReferenceEquals(p.Whole, parts[0].Whole) || p.Shift != p.Offset * 8)
            || parts.Select(p => p.Offset).Distinct().Count() != parts.Count) return null;
        var whole = parts[0].Whole;
        if (whole.Type is not { } type || Lanes(type) is not { } lanes || lanes.Count != parts.Count
            || lanes.Any(l => !parts.Any(p => p.Offset == l.Offset))) return null;
        return whole;
    }

    // the scalar fields of a value type of at most 8 bytes (enums as their underlying integer), non-overlapping; null otherwise
    private static List<Lane>? Lanes(TypeAnalysisContext type)
    {
        if (!type.IsValueType || type.IsEnumType || TypeSizes.IsScalarValueType(type) || type.HasAnyGenericParameters()) return null;
        var result = new List<Lane>();
        IEnumerable<(FieldAnalysisContext Field, long Offset)> fields;
        if (type is GenericInstanceTypeAnalysisContext)
        {
            if (ClosedGenericValueLayout.LayoutFields(type, 8) is not { } layout || layout.Size > 8) return null;
            fields = layout.Fields.Select(f => (f.Field, f.Offset));
        }
        else
        {
            if (TypeSizes.UnboxedSize(type, 8) is <= 0 or > 8) return null;
            fields = type.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0).Select(f => (f, (long)f.Offset));
        }
        foreach (var (field, offset) in fields)
        {
            var storage = field.FieldType.IsEnumType ? field.FieldType.EnumUnderlyingType : field.FieldType;
            var (size, kind) = storage?.FullName switch
            {
                "System.Boolean" or "System.Byte" => (1, 'U'), "System.SByte" => (1, 'S'),
                "System.UInt16" or "System.Char" => (2, 'U'), "System.Int16" => (2, 'S'),
                "System.UInt32" => (4, 'U'), "System.Int32" => (4, 'S'), "System.Single" => (4, 'F'),
                _ => (0, ' '),
            };
            if (size == 0 || offset < 0 || offset + size > 8 || result.Any(l => l.Offset < offset + size && offset < l.Offset + l.Size)) return null;
            result.Add(new Lane(field, offset, size, kind));
        }
        return result.Count == 0 ? null : result;
    }

    private static string? Storage(TypeAnalysisContext type) => type.IsEnumType ? type.EnumUnderlyingType?.FullName : type.FullName;

    private static bool IsFloat(TypeAnalysisContext type) => type.FullName is "System.Single" or "System.Double";

    private static int Size(TypeAnalysisContext? type)
    {
        var storage = type?.IsEnumType == true ? type.EnumUnderlyingType : type;
        return storage?.FullName switch
        {
            "System.Boolean" or "System.Byte" or "System.SByte" => 1,
            "System.UInt16" or "System.Int16" or "System.Char" => 2,
            "System.UInt32" or "System.Int32" or "System.Single" => 4,
            "System.UInt64" or "System.Int64" or "System.Double" => 8,
            _ => 0,
        };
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
