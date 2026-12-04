using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) Out of SSA a loop counter is a GROUP of locals - `i = 4 - 4` before the loop, `t = off - 4` in the body,
// `i = t` on the back edge - and none of them has a single definition, so LateScalarTypeRecovery leaves them untyped and
// the IL generator gives them `object` (verify: "stores I4 into a O local"). A group of untyped locals joined by copies
// and arithmetic is typed as an integer when:
//   - every definition of every member is an immediate, a copy of a member, or Add/Subtract of members, immediates and
//     locals of an integral type, all with the same native arithmetic width (W -> UInt32, X -> Int64, as LateScalar does);
//   - at least one definition is such arithmetic (a group of bare immediates may be null references);
//   - every use of a member is as a plain value in a copy, integer arithmetic, a comparison, a numeric conversion or an
//     array index - never an address, a memory base, a field receiver, a call argument or a return value.
// Then the group's values are integers computed the way the native code computes them; only their IL storage changes.
public static class IntegerGroupTypeRecovery
{
    private static bool Integral(TypeAnalysisContext? type) => type?.FullName is
        "System.SByte" or "System.Byte" or "System.Int16" or "System.UInt16" or "System.Char"
        or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64";

    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var instructions = graph.Instructions.ToArray();
        var untyped = instructions.Select(i => i.Destination).OfType<LocalVariable>()
            .Where(l => l.Type == null && !method.ParameterLocals.Contains(l)).ToHashSet();
        if (untyped.Count == 0) return 0;
        var defs = instructions.Where(i => i.Destination is LocalVariable l && untyped.Contains(l))
            .GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.ToList());
        // a destination written implicitly (a call's second result register...) is not a plain value
        var implicitWrites = instructions.Where(i => i.ImplicitDefinition != null)
            .Select(i => (i.ImplicitDefinition!.Value.Number, i.ImplicitDefinition.Value.Name)).ToHashSet();
        var parent = new Dictionary<LocalVariable, LocalVariable>();
        LocalVariable Find(LocalVariable l) { while (parent.TryGetValue(l, out var p) && !ReferenceEquals(p, l)) l = p; return l; }
        void Union(LocalVariable a, LocalVariable b) { parent.TryAdd(a, a); parent.TryAdd(b, b); var (x, y) = (Find(a), Find(b)); if (!ReferenceEquals(x, y)) parent[x] = y; }
        foreach (var (local, list) in defs)
        {
            parent.TryAdd(local, local);
            foreach (var d in list)
            foreach (var o in d.Operands.Skip(1))
                if (o is LocalVariable s && untyped.Contains(s)) Union(local, s);
        }
        // every use of each local outside its own definitions' destination slot
        var uses = new Dictionary<LocalVariable, List<(Instruction Instruction, int Slot)>>();
        foreach (var instruction in instructions)
            for (var slot = 0; slot < instruction.Operands.Count; slot++)
            {
                if (slot == 0 && instruction.Destination is LocalVariable && ReferenceEquals(instruction.Operands[0], instruction.Destination)
                    && instruction.OpCode is not (OpCode.Call or OpCode.IndirectCall)) continue;
                foreach (var l in Locals(instruction.Operands[slot]))
                    if (untyped.Contains(l))
                    {
                        if (!uses.TryGetValue(l, out var list)) uses[l] = list = new();
                        list.Add((instruction, slot));
                    }
            }
        var count = 0;
        var trace = System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_INT_GROUP") == method.UnderlyingPointer.ToString("X");
        foreach (var group in parent.Keys.GroupBy(Find))
        {
            if (trace) System.Console.Error.WriteLine("int-group " + string.Join(", ", group.Select(g => g.ToString())));
            var members = group.ToHashSet();
            if (members.Any(m => implicitWrites.Contains((m.Register.Number, m.Register.Name)))) continue;
            int? width = null; var arithmetic = false; var ok = true; var arithmetic4 = false; TypeAnalysisContext? copied4 = null; var wide = false; var truncate = false;
            bool Value(IOperand o) => o is Immediate { Value: > int.MinValue and < int.MaxValue }
                || o is LocalVariable l && (members.Contains(l) || Integral(l.Type) || l.Type?.FullName == "System.Boolean");
            foreach (var d in members.SelectMany(m => defs.GetValueOrDefault(m) ?? new List<Instruction>()))
            {
                if (d is { OpCode: OpCode.Move, Operands: [_, var source] } && d.NativeReadSize == 0 && d.NativeWriteSize == 0
                    && (source is Immediate { Value: >= int.MinValue and <= int.MaxValue } || source is LocalVariable s && members.Contains(s)))
                    continue;
                // (gap-eh verify r3) a 64-bit constant (`mov x19, #0xffffffff00000064`): the group is 64 bits wide
                if (d is { OpCode: OpCode.Move, Operands: [_, Immediate], NativeReadSize: 0, NativeWriteSize: 0 }) { wide = true; continue; }
                // (gap-eh verify r3) a constant written as arithmetic of two immediates (`cinc` lowered to `Add v, 1, 1`, no
                // native width recorded) is a constant like a Move of one
                if (d is { OpCode: OpCode.Add or OpCode.Subtract, Operands: [_, Immediate { Value: > -0x10000 and < 0x10000 }, Immediate { Value: > -0x10000 and < 0x10000 }] }
                    && d.NativeReadSize == 0 && d.NativeWriteSize == 0 && d.NativeFloatingPointSize == 0)
                    continue;
                // a copy of an integral local anchors the group as well as arithmetic does
                if (d is { OpCode: OpCode.Move, Operands: [_, LocalVariable { Type: var copiedType }], NativeReadSize: 0, NativeWriteSize: 0 }
                    && Integral(copiedType) && TypeSizes.UnboxedSize(copiedType!, 8) is 4 or 8)
                {
                    var size = (int)TypeSizes.UnboxedSize(copiedType!, 8);
                    if (width != null && width != size) { ok = false; break; }
                    width = size; arithmetic = true;
                    if (size == 4) copied4 = copied4 == null || TrivialConstructorRecovery.SameType(copied4, copiedType!) ? copiedType : method.AppContext.SystemTypes.SystemUInt32Type;
                    continue;
                }
                if (d is { OpCode: OpCode.Add or OpCode.Subtract, Operands: [_, var a, var b], NativeFloatingPointSize: 0 }
                    && Value(a) && Value(b) && d.NativeArithmeticSize is 4 or 8)
                {
                    if (width != null && width != d.NativeArithmeticSize) { ok = false; break; }
                    width = d.NativeArithmeticSize; arithmetic = true; arithmetic4 |= width == 4;
                    continue;
                }
                // (gap-eh r4) W/X bitwise of group members and integral values (Sequencer.GetLogs: `(start + i) & mask` of a counter
                // pair): integer arithmetic at the recorded logical width, like add/sub
                // a W op's 32-bit mask above int.MaxValue (and w9, w9, #0xffffff00) is those 32 bits: the same operation at W width
                if (d is { OpCode: OpCode.And or OpCode.Or or OpCode.Xor, Operands.Count: 3, NativeFloatingPointSize: 0 }
                    && (d.NativeLogicalSize != 0 ? d.NativeLogicalSize : d.NativeArithmeticSize) == 4)
                    for (var k = 1; k <= 2; k++)
                        if (d.Operands[k] is Immediate { Value: > int.MaxValue and <= uint.MaxValue } mask)
                            d.SetOperand(k, new Immediate(unchecked((int)(uint)mask.Value)));
                if (d is { OpCode: OpCode.And or OpCode.Or or OpCode.Xor, Operands: [_, var la, var lb], NativeFloatingPointSize: 0 }
                    && Value(la) && Value(lb) && (d.NativeLogicalSize != 0 ? d.NativeLogicalSize : d.NativeArithmeticSize) is var logical && logical is 4 or 8)
                {
                    if (width != null && width != logical) { ok = false; break; }
                    width = logical; arithmetic = true; arithmetic4 |= width == 4;
                    continue;
                }
                // (gap-eh r4) a bitwise complement of an integer value (mvn / the inverted operand of bic / orn) - not a boolean Not:
                // its operand is a member or an integral local, never a flag
                if (d is { OpCode: OpCode.Not, Operands: [_, LocalVariable inverted], NativeFloatingPointSize: 0 }
                    && (members.Contains(inverted) || Integral(inverted.Type)))
                    continue;
                // (gap-eh r4) the lowered flags of a compare (`(a ^ b) & (a ^ (a - b))` for V, no native width of their own): bitwise
                // of members and integral values at the width the rest of the group sets
                if (d is { OpCode: OpCode.And or OpCode.Or or OpCode.Xor, Operands: [_, var fa, var fb], NativeFloatingPointSize: 0,
                        NativeLogicalSize: 0, NativeArithmeticSize: 0, NativeReadSize: 0, NativeWriteSize: 0 } && Value(fa) && Value(fb))
                    continue;
                if (trace) System.Console.Error.WriteLine("int-group def refused: " + d + " arith=" + d.NativeArithmeticSize + " read=" + d.NativeReadSize + " write=" + d.NativeWriteSize);
                ok = false; break;
            }
            // (gap-eh verify r3) a group of bare constants is an integer when it is an operand of integer arithmetic with an
            // integral operand into an integral result (`mul w23, w8, w26` with w26 = 1 or 2; `add w8, w19, w10` of an index), or
            // is copied into an integral local / stored into integral storage (`counter[k] = c ? 2 : 1` into an enum array)
            if (ok && !arithmetic)
                foreach (var member in members)
                foreach (var (use, slot) in uses.GetValueOrDefault(member) ?? new())
                {
                    if (slot > 0 && use is { OpCode: OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide or OpCode.Modulo
                            or OpCode.And or OpCode.Or or OpCode.Xor, NativeFloatingPointSize: 0, Operands: [LocalVariable result, var left, var right] }
                        && (members.Contains(result) || Integral(result.Type)) && ReferenceEquals(use.Operands[slot], member)
                        && (slot == 1 ? right : left) is LocalVariable other && !members.Contains(other) && Integral(other.Type))
                    {
                        arithmetic = true;
                        width ??= use.NativeArithmeticSize is 8 ? 8 : 4;
                    }
                    // (gap-e2e) the length of a new array (`new T[flag ? 6 : 5]`, csel/cinc of constants: GetCanEntryCategory)
                    if (slot == 2 && use is { OpCode: OpCode.NewArr, Operands: [_, _, LocalVariable length] } && ReferenceEquals(length, member))
                    {
                        arithmetic = true;
                        width ??= 4;
                    }
                    if (slot == 1 && use is { OpCode: OpCode.Move, Operands: [var target, LocalVariable stored] } && ReferenceEquals(stored, member)
                        && (target is LocalVariable { Type: var t } dest && !members.Contains(dest) && IntegralOrEnum(t)
                            || IntegralStorage(target)) && StorageSize(target) is var size and > 0
                        && (use.NativeWriteSize == 0 || use.NativeWriteSize == size))
                    {
                        arithmetic = true;
                        width ??= size > 4 ? 8 : 4;
                    }
                }
            // (gap-eh verify r3) 64-bit constants (`mov x19, #0xffffffff00000064`) whose every reader sees at most their low 32 bits
            // (W add/sub/mul, a copy into a <= 4-byte integral local, a store into <= 4-byte integral storage) are those low 32 bits
            if (wide && ok)
            {
                var narrowOnly = true;
                // (gap-eh r4) a W group (every arithmetic 32-bit) holding a zero-extended W constant (`mov w22, #-1` lifted as
                // 0xFFFFFFFF): when every read of every member sees only 32 bits (W arithmetic, member copies, 32-bit conversions,
                // 32-bit compares, <= 4-byte stores) the constant is its low 32 bits (BoxParty.Apply's EH leave counter)
                var zeroExtendedW = width == 4 && arithmetic4 && members.SelectMany(m => defs.GetValueOrDefault(m) ?? new())
                    .All(d => d is not { OpCode: OpCode.Move, Operands: [_, Immediate { Value: < int.MinValue or > int.MaxValue }] }
                        || d.Operands[1] is Immediate { Value: > int.MaxValue and <= uint.MaxValue });
                if (zeroExtendedW && members.All(m => (uses.GetValueOrDefault(m) ?? new()).All(u =>
                        // an array index (the W bounds check reads 32 bits; past it the value is the same either way)
                        u.Instruction.Operands[u.Slot] is ArrayAccess { Index: LocalVariable ix } && ReferenceEquals(ix, m)
                        || u.Slot > 0 && (
                        u.Instruction is { OpCode: OpCode.And or OpCode.Or or OpCode.Xor, NativeFloatingPointSize: 0, Operands: [LocalVariable br, _, _] }
                            && (u.Instruction.NativeLogicalSize != 0 ? u.Instruction.NativeLogicalSize : u.Instruction.NativeArithmeticSize) == 4
                            && (members.Contains(br) || Integral(br.Type))
                        ||
                        u.Instruction is { OpCode: OpCode.Add or OpCode.Subtract or OpCode.Multiply, NativeArithmeticSize: 4, NativeFloatingPointSize: 0,
                            Operands: [LocalVariable r, _, _] } && (members.Contains(r) || Integral(r.Type))
                        || u.Instruction is { OpCode: OpCode.Move or OpCode.Not, Operands: [LocalVariable to, LocalVariable], NativeReadSize: 0, NativeWriteSize: 0 } && members.Contains(to)
                        || u.Instruction is { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext target, _, _] } && u.Slot == 3
                            && target.FullName is "System.Int32" or "System.UInt32" or "System.Int16" or "System.UInt16" or "System.Byte" or "System.SByte"
                        || u.Instruction is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual or OpCode.CheckLess or OpCode.CheckLessOrEqual
                            or OpCode.CheckGreater or OpCode.CheckGreaterOrEqual, NativeComparisonSize: 4 }))))
                { truncate = true; width = 4; }
                else
                foreach (var member in members)
                {
                    var memberDefs = defs.GetValueOrDefault(member) ?? new();
                    if (!memberDefs.Any(d => d is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: < int.MinValue or > int.MaxValue }] })) continue;
                    if (!memberDefs.All(d => d is { OpCode: OpCode.Move, Operands: [_, Immediate], NativeReadSize: 0, NativeWriteSize: 0 })
                        || !(uses.GetValueOrDefault(member) ?? new()).All(u => u.Slot > 0 && (
                            u.Instruction is { OpCode: OpCode.Add or OpCode.Subtract or OpCode.Multiply, NativeArithmeticSize: 4, NativeFloatingPointSize: 0,
                                Operands: [LocalVariable result, _, _] } && (members.Contains(result) || Integral(result.Type))
                            || u.Instruction is { OpCode: OpCode.Move, Operands: [var target, LocalVariable] } && u.Slot == 1
                                && (target is LocalVariable { Type: var t } dest && !members.Contains(dest) && IntegralOrEnum(t) || IntegralStorage(target))
                                && StorageSize(target) is var stored and > 0 and <= 4 && (u.Instruction.NativeWriteSize == 0 || u.Instruction.NativeWriteSize == stored))))
                        narrowOnly = false;
                }
                if (truncate) { }
                else if (narrowOnly && width != 8) { truncate = true; width ??= 4; }
                else if (arithmetic4 || copied4 != null) ok = false;
                else width = 8;
            }
            if (trace)
                foreach (var member in members)
                foreach (var (use, slot) in uses.GetValueOrDefault(member) ?? new())
                    System.Console.Error.WriteLine($"int-group use {use} slot {slot} write={use.NativeWriteSize} op0={use.Operands[0].GetType().Name}");
            if (trace) System.Console.Error.WriteLine($"int-group defs ok={ok} arithmetic={arithmetic} width={width} wide={wide}");
            if (!ok || !arithmetic || width == null) continue;
            foreach (var member in members)
            foreach (var (instruction, slot) in uses.GetValueOrDefault(member) ?? new())
            {
                var operand = instruction.Operands[slot];
                var plain = operand is LocalVariable;
                var index = operand is ArrayAccess { Index: LocalVariable ix } && ReferenceEquals(ix, member)
                    || operand is AddressOf { Target: ArrayAccess { Index: LocalVariable ax } } && ReferenceEquals(ax, member);
                var allowed = index || plain && instruction.OpCode switch
                {
                    OpCode.Move => instruction.Destination is LocalVariable dest && (members.Contains(dest) || Integral(dest.Type))
                        // (gap-eh verify r3) the stored value of a store into integral storage (`counter[2] = b + k` into a
                        // byte[] element, an int field): only an integer is stored there
                        || instruction.Destination is LocalVariable { Type: var enumType } && enumType is { IsEnumType: true }
                        || slot == 1 && instruction.Operands.Count == 2 && IntegralStorage(instruction.Operands[0]),
                    // (gap-eh verify r3) the value a method with an integral return type returns
                    OpCode.Return => slot == 0 && Integral(method.ReturnType),
                    OpCode.Add or OpCode.Subtract => instruction.Destination is LocalVariable dest2 && (members.Contains(dest2) || Integral(dest2.Type)),
                    // (gap-eh r4) a complement into a member (the group's own bitwise value)
                    OpCode.Not => instruction.Destination is LocalVariable dest4 && members.Contains(dest4),
                    // (gap-eh verify r3) other integer arithmetic into an integral result (`mul w23, w8, w26` of a counter 1 or 2)
                    OpCode.Multiply or OpCode.Divide or OpCode.Modulo or OpCode.And or OpCode.Or or OpCode.Xor
                        or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned
                        => slot > 0 && instruction.NativeFloatingPointSize == 0
                            && instruction.Destination is LocalVariable dest3 && (members.Contains(dest3) || Integral(dest3.Type)),
                    OpCode.CheckEqual or OpCode.CheckNotEqual or OpCode.CheckLess or OpCode.CheckLessOrEqual
                        or OpCode.CheckGreater or OpCode.CheckGreaterOrEqual => slot > 0,
                    OpCode.NumericConvert => slot == 3,
                    OpCode.NewArr => slot == 2,
                    _ => false,
                };
                if (!allowed) { if (trace) System.Console.Error.WriteLine("int-group use refused: " + instruction + " slot " + slot); ok = false; break; }
            }
            if (!ok) continue;
            // (a W group only copied from one 32-bit integral type keeps that type; W arithmetic keeps UInt32 as LateScalar does)
            var type = width == 4 ? (!arithmetic4 && copied4 != null ? copied4 : method.AppContext.SystemTypes.SystemUInt32Type)
                : method.AppContext.SystemTypes.SystemInt64Type;
            foreach (var member in members) member.Type = type;
            if (truncate)
                foreach (var member in members)
                foreach (var d in defs.GetValueOrDefault(member) ?? new())
                    if (d is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: < int.MinValue or > int.MaxValue } big] })
                        d.SetOperand(1, new Immediate(unchecked((int)big.Value)));
            count++;
        }
        return count;
    }

    private static bool IntegralOrEnum(TypeAnalysisContext? type) => Integral(type) || type is { IsEnumType: true, EnumUnderlyingType: var u } && Integral(u);

    private static bool IntegralStorage(IOperand operand) => operand switch
    {
        ArrayAccess { Array.Type: SzArrayTypeAnalysisContext { ElementType: var element } } => IntegralOrEnum(element),
        FieldReference field => IntegralOrEnum(field.Field.FieldType),
        // (a store through a pointer to integers: *(byte*)(p + 1) = v)
        MemoryOperand { Base: LocalVariable { Type: PointerTypeAnalysisContext { ElementType: var pointee } } } => IntegralOrEnum(pointee),
        PointerAccess { Element: var element } => IntegralOrEnum(element),
        _ => false,
    };

    // the byte size of an integral (or enum) local / storage
    private static int StorageSize(IOperand operand)
    {
        var type = operand switch
        {
            LocalVariable local => local.Type,
            ArrayAccess { Array.Type: SzArrayTypeAnalysisContext { ElementType: var element } } => element,
            FieldReference field => field.Field.FieldType,
            MemoryOperand { Base: LocalVariable { Type: PointerTypeAnalysisContext { ElementType: var pointee } } } => pointee,
            PointerAccess { Element: var element } => element,
            _ => null,
        };
        if (type is { IsEnumType: true }) type = type.EnumUnderlyingType;
        return Integral(type) ? (int)TypeSizes.UnboxedSize(type!, 8) : 0;
    }

    private static IEnumerable<LocalVariable> Locals(IOperand operand)
    {
        switch (operand)
        {
            case LocalVariable l: yield return l; break;
            case MemoryOperand m:
                if (m.Base != null) foreach (var x in Locals(m.Base)) yield return x;
                if (m.Index != null) foreach (var x in Locals(m.Index)) yield return x;
                break;
            case FieldReference f:
                if (f.Local != null) yield return f.Local;
                if (f.Parent != null) foreach (var x in Locals(f.Parent)) yield return x;
                break;
            case AddressOf a: foreach (var x in Locals(a.Target)) yield return x; break;
            case ArrayAccess aa:
                yield return aa.Array;
                foreach (var x in Locals(aa.Index)) yield return x;
                break;
            case ArrayLength al: yield return al.Array; break;
        }
    }

    // (gap-dispatch) an X-register logical op (orr/and/eor x...) typed as a 32-bit integer although one operand is a 64-bit value
    // (BTL_CLIENT.SubProc_AI_SelectAction: `csel x12, xzr, #0x100000000; orr x10, x10, x12; ...; str x9, [x8, #0x20]` packed into a
    // 64-bit BTL_ACTION_PARAM.raw, the chain typed Int32 - bit 32 would be cut): a local every definition of which is such an
    // op is 64-bit, to a fixpoint along the chain. Its 32-bit uses then show as width mismatches (refused), never truncate.
    public static int WidenWideLogic(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var defs = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.ToList());
        static bool Wide(IOperand o) => o is LocalVariable { Type.FullName: "System.Int64" or "System.UInt64" }
            || o is Immediate { Value: > uint.MaxValue or < int.MinValue };
        var count = 0;
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var (local, list) in defs)
            {
                if (local.Type?.FullName is not ("System.Int32" or "System.UInt32") || method.ParameterLocals.Contains(local)) continue;
                if (!list.All(d => d is { OpCode: OpCode.Or or OpCode.Xor or OpCode.And, NativeLogicalSize: 8, Operands.Count: 3 })) continue;
                // AND keeps a value narrow when either side is narrow; OR / XOR widen when either side is wide
                if (!list.Any(d => d.OpCode == OpCode.And ? Wide(d.Operands[1]) && Wide(d.Operands[2]) : Wide(d.Operands[1]) || Wide(d.Operands[2]))) continue;
                local.Type = local.Type.FullName == "System.UInt32" ? method.AppContext.SystemTypes.SystemUInt64Type : method.AppContext.SystemTypes.SystemInt64Type;
                changed = true; count++;
            }
        }
        count += WidenWideCounters(method, defs);
        count += TypeUntypedArithmetic(method, defs);
        return count;
    }

    // (gap-dispatch r11) a local no pass typed whose every definition is integer add / subtract of immediates and integral locals
    // (`mov w22, #4; sub x23, x22, #4` folded to 4 - 4 on one path, x22 - 4 on another: EvDataManager.EyeTrainerSetUp) is an
    // integer - of the register's native width: 64-bit when any definition is X arithmetic or reads a 64-bit value, 32-bit when
    // every one is W arithmetic. Unknown widths stay untyped.
    private static int TypeUntypedArithmetic(MethodAnalysisContext method, Dictionary<LocalVariable, List<Instruction>> defs)
    {
        static bool Integral(IOperand o) => o is Immediate || o is LocalVariable { Type: { } t }
            && (t.IsEnumType ? t.EnumUnderlyingType : t)?.FullName is "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64";
        static bool Wide(IOperand o) => o is LocalVariable { Type.FullName: "System.Int64" or "System.UInt64" };
        var count = 0;
        foreach (var (local, list) in defs)
        {
            if (local.Type != null || method.ParameterLocals.Contains(local) || local.IsThis) continue;
            if (!list.All(d => d is { OpCode: OpCode.Add or OpCode.Subtract, NativeFloatingPointSize: 0, Operands: [_, var a, var b] }
                    && d.NativeArithmeticSize is 4 or 8 && Integral(a) && Integral(b))) continue;
            var wide = list.Any(d => d.NativeArithmeticSize == 8 || d.Operands.Skip(1).Any(Wide));
            if (!wide && !list.All(d => d.NativeArithmeticSize == 4)) continue;
            local.Type = wide ? method.AppContext.SystemTypes.SystemInt64Type : method.AppContext.SystemTypes.SystemInt32Type;
            count++;
        }
        return count;
    }

    // (gap-dispatch r11) a counter register stepped by X arithmetic (`mov w22, #4; loop: ...; add x22, x22, #1; sub x24, x22, #4`
    // - KinomiObject.Setup) typed Int32 by its W reads, while an X instruction reads it whole into a 64-bit result (verify
    // "arithmetic on I4 and I8"): a group of Int32 locals joined by copies, every definition a non-negative constant, a copy of a
    // member, or an X-width add / subtract of a member and a non-negative constant, at least one of them X arithmetic, and at
    // least one member read by an X-width add / subtract into a 64-bit result, holds the register's 64-bit value: Int64. Its W
    // reads become explicit narrowings (a 32-bit compare / conversion reads the low half), never a widening of a truncated value.
    private static int WidenWideCounters(MethodAnalysisContext method, Dictionary<LocalVariable, List<Instruction>> defs)
    {
        var graph = method.ControlFlowGraph!;
        var candidates = defs.Keys.Where(l => l.Type?.FullName == "System.Int32" && !method.ParameterLocals.Contains(l)).ToHashSet();
        if (candidates.Count == 0) return 0;
        // groups by copies
        var parent = candidates.ToDictionary(l => l, l => l);
        LocalVariable Find(LocalVariable l) { while (!ReferenceEquals(parent[l], l)) l = parent[l] = parent[parent[l]]; return l; }
        foreach (var (local, list) in defs)
            if (candidates.Contains(local))
                foreach (var d in list)
                    if (d is { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, LocalVariable from] } && candidates.Contains(from))
                        parent[Find(local)] = Find(from);
        var count = 0;
        foreach (var group in candidates.GroupBy(Find).Select(g => g.ToHashSet()))
        {
            var ok = true; var stepped = false;
            foreach (var member in group)
            foreach (var d in defs[member])
            {
                if (d is { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, Immediate { Value: >= 0 and <= int.MaxValue }] }) continue;
                if (d is { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, LocalVariable copied] } && group.Contains(copied)) continue;
                if (d is { OpCode: OpCode.Add or OpCode.Subtract, NativeArithmeticSize: 8, Operands: [_, LocalVariable stepFrom, Immediate { Value: >= 0 and <= int.MaxValue }] }
                    && group.Contains(stepFrom)) { stepped = true; continue; }
                ok = false; break;
            }
            if (!ok || !stepped) continue;
            if (!graph.Instructions.Any(i => i is { OpCode: OpCode.Add or OpCode.Subtract, NativeArithmeticSize: 8, Operands: [LocalVariable { Type.FullName: "System.Int64" or "System.UInt64" } result, var a, var b] }
                    && !group.Contains(result) && (a is LocalVariable la && group.Contains(la) || b is LocalVariable lb && group.Contains(lb)))) continue;
            foreach (var member in group) member.Type = method.AppContext.SystemTypes.SystemInt64Type;
            count += group.Count;
        }
        return count;
    }

    // (gap-classmeta r7, coordinator) a local's integer type must hold EVERY value stored into it: an integer local of 32 bits or
    // fewer that is assigned a constant outside the 32-bit range (`mov x8, #0x1ffffffff`) is 64-bit - one use or the other
    // definitions (UInt32 arms of a select) never narrow it (MysteryGiftWork.CreatePokemonParam stored INIT_SPEC_RARE_FALSE /
    // _RANDOM through a UInt32 local: both became 0xFFFFFFFF). Unsigned stays unsigned. CPP2IL_LOG_WIDEN=1 lists each widening.
    public static int WidenWideConstants(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var system = method.AppContext.SystemTypes;
        var count = 0;
        var log = System.Environment.GetEnvironmentVariable("CPP2IL_LOG_WIDEN") == "1";
        foreach (var instruction in graph.Instructions)
        {
            if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable local, Immediate { Value: > uint.MaxValue or < int.MinValue } wide] }
                || local.Type is not { } type || method.ParameterLocals.Contains(local)) continue;
            var integer = type.IsEnumType ? type.EnumUnderlyingType : type;
            var unsigned = integer?.FullName switch
            {
                "System.Byte" or "System.UInt16" or "System.Char" or "System.UInt32" => true,
                "System.SByte" or "System.Int16" or "System.Int32" => false,
                _ => (bool?)null
            };
            if (unsigned is not { } u) continue;
            local.Type = u ? system.SystemUInt64Type : system.SystemInt64Type;
            if (log) System.Console.Error.WriteLine($"WIDEN\t{method.DeclaringType?.FullName}::{method.Name}\t{local.Name}\t{type.FullName}\t{local.Type.FullName}\t{wide.Value:X}");
            count++;
        }
        return count;
    }
}
