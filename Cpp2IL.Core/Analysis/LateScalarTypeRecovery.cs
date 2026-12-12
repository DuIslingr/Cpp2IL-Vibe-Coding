using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// Late metadata/stack recovery runs after the SSA type fixpoint. Recover only
// exact scalar facts for single-definition, nonescaping logical values. Native
// register width alone never proves that an address is a managed integer.
public static class LateScalarTypeRecovery
{
    private static bool Integral(TypeAnalysisContext? type) => type?.FullName is
        "System.SByte" or "System.Byte" or "System.Int16" or "System.UInt16" or "System.Char"
        or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64";

    // (BDSP fork) a copied/loaded value may also be a Boolean or an enum (its integral storage): `trg = cmd.trg` of a field the
    // late class-cast recovery resolved only after the type fixpoint (SEQ_DEF_TRAINER_ADD, bool relative)
    private static bool Copyable(TypeAnalysisContext? type) => Integral(type) || type?.FullName == "System.Boolean"
        || type is { IsEnumType: true, EnumUnderlyingType: var underlying } && Integral(underlying);

    private static bool Contains(IOperand? operand, LocalVariable value) => operand switch
    {
        LocalVariable local => ReferenceEquals(local, value),
        AddressOf address => Contains(address.Target, value),
        MemoryOperand memory => Contains(memory.Base, value) || Contains(memory.Index, value),
        FieldReference field => ReferenceEquals(field.Local, value) || Contains(field.Parent, value),
        ArrayAccess array => ReferenceEquals(array.Array, value) || Contains(array.Index, value),
        ArrayLength length => ReferenceEquals(length.Array, value),
        _ => false
    };

    private static bool EscapesAsAddress(IOperand operand, LocalVariable value) => operand switch
    {
        AddressOf address => Contains(address.Target, value),
        MemoryOperand memory => Contains(memory.Base, value)
            || memory.Index != null && EscapesAsAddress(memory.Index, value),
        FieldReference field => ReferenceEquals(field.Local, value)
            || field.Parent != null && EscapesAsAddress(field.Parent, value),
        ArrayAccess array => ReferenceEquals(array.Array, value) || EscapesAsAddress(array.Index, value),
        ArrayLength length => ReferenceEquals(length.Array, value),
        _ => false
    };

    private static bool Scalar(TypeAnalysisContext? type) => Integral(type) || type?.FullName == "System.Boolean"
        || type is { IsEnumType: true, EnumUnderlyingType: var underlying } && Integral(underlying);

    private static int StackWidth(TypeAnalysisContext? type)
    {
        if (type is { IsEnumType: true }) type = type.EnumUnderlyingType;
        return type?.FullName is "System.Int64" or "System.UInt64" ? 8 : Scalar(type) ? 4 : 0;
    }

    // (BDSP fork) the native width of an integer operation. The lift records it for ADD/SUB/MUL only; a bitwise And/Or/Xor
    // without it (the eor/and of a signed-compare's overflow flag over a W subtraction) never widens, so it is the one
    // stack width all its typed operands share (constants must fit it)
    private static int ArithmeticWidth(Instruction instruction)
    {
        if (instruction.NativeArithmeticSize != 0 || instruction.OpCode is not (OpCode.And or OpCode.Or or OpCode.Xor)
            || instruction.Operands is not [_, var left, var right]) return instruction.NativeArithmeticSize;
        var widths = new[] { left, right }.OfType<LocalVariable>().Select(l => StackWidth(l.Type)).Distinct().ToArray();
        if (widths is not [var width and (4 or 8)]) return 0;
        foreach (var immediate in new[] { left, right }.OfType<Immediate>())
            if (width == 4 && (immediate.Value < int.MinValue || immediate.Value > uint.MaxValue)) return 0;
        return width;
    }

    // (gap-verify r3) an untyped local whose every definition is an integer constant and every use a comparison with values of
    // one integer / enum type T, each constant within T's width: a T (CommandCallback's string-hash switch kept the case hash
    // 0xCAEB6A55 in a register compared with a CommandNo - its I4 / I8 constants made it an object local)
    private static int ConstantCompareWebs(MethodAnalysisContext method, Instruction[] instructions)
    {
        var definitions = new Dictionary<LocalVariable, List<Instruction>>();
        foreach (var instruction in instructions)
            if (instruction.Destination is LocalVariable { Type: null } written)
            {
                if (!definitions.TryGetValue(written, out var list)) definitions[written] = list = new List<Instruction>();
                list.Add(instruction);
            }
        var candidates = definitions.Where(d => d.Value.All(i => i is { OpCode: OpCode.Move, Operands: [_, Immediate] }))
            .Select(d => d.Key).ToHashSet();
        if (candidates.Count == 0) return 0;
        var compared = new Dictionary<LocalVariable, TypeAnalysisContext>();
        var rejected = new HashSet<LocalVariable>();
        foreach (var instruction in instructions)
            for (var index = 0; index < instruction.Operands.Count; index++)
            {
                var operand = instruction.Operands[index];
                foreach (var local in candidates)
                {
                    if (rejected.Contains(local) || !Contains(operand, local)) continue;
                    if (index == 0 && ReferenceEquals(instruction.Destination, local) && definitions[local].Contains(instruction)) continue;
                    if (instruction.OpCode is OpCode.CheckEqual or OpCode.CheckNotEqual or OpCode.CheckLess or OpCode.CheckGreater
                            or OpCode.CheckLessOrEqual or OpCode.CheckGreaterOrEqual
                        && instruction.Operands is [_, var a, var b] && index > 0 && ReferenceEquals(operand, local)
                        && (index == 1 ? b : a) is LocalVariable { Type: { } other } && Scalar(other)
                        && (!compared.TryGetValue(local, out var seen) || ReferenceEquals(seen, other) || seen.FullName == other.FullName))
                        compared[local] = other;
                    else
                        rejected.Add(local);
                }
            }
        var count = 0;
        foreach (var (local, type) in compared)
        {
            if (rejected.Contains(local)) continue;
            var storage = type.IsEnumType ? type.EnumUnderlyingType : type;
            if (storage == null) continue;
            var width = TypeSizes.UnboxedSize(storage, 8);
            if (width is not (1 or 2 or 4 or 8)) continue;
            if (width < 8 && definitions[local].Any(d => d.Operands[1] is Immediate { Value: var v }
                    && (v < -(1L << (8 * (int)width - 1)) || v > (long)((1UL << (8 * (int)width)) - 1))))
                continue;
            local.Type = type;
            count++;
        }
        return count;
    }

    // (gap-verify r3) an untyped local every definition of which is a plain register copy of a local of one and the same type
    // (an out-of-SSA copy of a struct value: CheckSpecialChainAttakDefine's `saved = wazaParam; ...; wazaParam = saved` around a
    // GetWazaParam / SetWazaParam pair was an object local) has that type. No native width (a narrower read is a piece).
    // (fixpass bug 2) a copy of an integral / Boolean / enum local keeps Run's own register-copy width rule: the native copy is the
    // whole value (NativeRegisterCopySize == its unboxed size) or a copy the analysis inserted (Index -1, no native width). A lifted
    // `mov w1, w0` of an Int64 local (copy size 0) narrows and an X copy of an Int32 widens - neither is the source's type. Struct,
    // reference and floating-point copies are unchanged.
    private static readonly bool TraceUniformCopy = System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_UNIFORM_COPY") == "1";

    private static bool CopyKeepsWidth(Instruction copy, TypeAnalysisContext source, int pointerSize) =>
        !Copyable(source) || copy.NativeRegisterCopySize == TypeSizes.UnboxedSize(source, pointerSize)
        || copy.Index == -1 && copy.NativeRegisterCopySize == 0;

    private static int UniformCopyWebs(MethodAnalysisContext method, Instruction[] instructions)
    {
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        var sources = new Dictionary<LocalVariable, TypeAnalysisContext?>();
        var rejected = new HashSet<LocalVariable>();
        // the copies only the width rule refuses (the trace's hit list: locals the rule before fixpass bug 2 typed)
        var widthOnly = TraceUniformCopy ? new Dictionary<LocalVariable, List<Instruction>>() : null;
        // (trace only) bit casts the rule leaves to the web: fmov w, s / fmov s, w of a non-integral source
        var bitCasts = TraceUniformCopy ? new List<(LocalVariable Local, Instruction Copy)>() : null;
        foreach (var instruction in instructions)
        {
            if (instruction.Destination is not LocalVariable { Type: null } written || rejected.Contains(written)) continue;
            if (instruction is { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0, Operands: [_, LocalVariable { Type: { } copied }] }
                && copied is not (GenericParameterTypeAnalysisContext or ByRefTypeAnalysisContext or PointerTypeAnalysisContext)
                && (!sources.TryGetValue(written, out var seen) || seen != null && (ReferenceEquals(seen, copied) || seen.FullName == copied.FullName)))
            {
                if (!CopyKeepsWidth(instruction, copied, pointerSize))
                {
                    if (widthOnly == null) { rejected.Add(written); continue; }
                    (widthOnly.TryGetValue(written, out var refused) ? refused : widthOnly[written] = []).Add(instruction);
                }
                else if (instruction.NativeBitCast != 0) bitCasts?.Add((written, instruction));
                sources[written] = copied;
            }
            else
                rejected.Add(written);
        }
        if (widthOnly != null)
            foreach (var (local, refused) in widthOnly)
            {
                if (!rejected.Contains(local) && sources[local] is { } type)
                    foreach (var copy in refused)
                    {
                        var size = TypeSizes.UnboxedSize(type, pointerSize);
                        var kind = copy.NativeBitCast != 0 ? "bitcast" : copy.NativeRegisterCopySize == 8 && size < 8 ? "widen"
                            : size == 8 ? "narrow" : copy.NativeRegisterCopySize == 0 ? "wcopy" : "other";
                        System.Console.Error.WriteLine($"uniformcopy\t{kind}\t{method.DeclaringType?.FullName}::{method.Name}\t0x{method.Definition?.MethodPointer ?? 0:X}"
                            + $"\t{local.Name}\t{type.FullName}\tcopy={copy.NativeRegisterCopySize}\tindex={copy.Index}\t{copy}");
                    }
                rejected.Add(local);
            }
        if (bitCasts != null)
            foreach (var (local, copy) in bitCasts)
                if (!rejected.Contains(local) && sources[local] is { } type)
                    System.Console.Error.WriteLine($"uniformcopy\tbitcast-kept\t{method.DeclaringType?.FullName}::{method.Name}\t0x{method.Definition?.MethodPointer ?? 0:X}"
                        + $"\t{local.Name}\t{type.FullName}\tcopy={copy.NativeRegisterCopySize}\tindex={copy.Index}\t{copy}");
        var count = 0;
        foreach (var (local, type) in sources)
            if (!rejected.Contains(local) && type != null) { local.Type = type; count++; }
        return count;
    }

    // (gap-verify r4) il2cpp_value_box takes the value by address: a box of an untyped local that holds, through phis and copies, only
    // addresses of locals of the boxed type (BattleStr.makeStringWaza: each switch case stores waza into a frame slot of its own and
    // passes its address on to one shared box) is a T& - IlGenerator loads the value through it
    private static int BoxedAddressWebs(Instruction[] instructions)
    {
        var count = 0;
        foreach (var box in instructions)
        {
            if (box is not { OpCode: OpCode.Box, Operands: [_, TypeAnalysisContext { IsValueType: true } boxed, LocalVariable { Type: null } address] }
                || boxed.HasAnyGenericParameters()) continue;
            var seen = new HashSet<LocalVariable>();
            var pending = new Stack<LocalVariable>(); pending.Push(address);
            var ok = true; var pointees = 0;
            while (ok && pending.TryPop(out var current))
            {
                if (!seen.Add(current)) continue;
                if (seen.Count > 32) { ok = false; break; }
                foreach (var def in instructions)
                {
                    if (!ReferenceEquals(def.Destination, current)) continue;
                    switch (def)
                    {
                        case { OpCode: OpCode.Phi }:
                            foreach (var input in def.Operands.Skip(1))
                                if (input is LocalVariable li) pending.Push(li); else ok = false;
                            break;
                        case { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: LocalVariable { Type: var pointee } }] }
                            when pointee != null && TrivialConstructorRecovery.SameType(pointee, boxed):
                            pointees++;
                            break;
                        case { OpCode: OpCode.Move, Operands: [_, LocalVariable { Type: null } copied] }: pending.Push(copied); break;
                        default: ok = false; break;
                    }
                }
            }
            if (!ok || pointees == 0) continue;
            foreach (var local in seen) if (local.Type == null) local.Type = new ByRefTypeAnalysisContext(boxed);
            count++;
        }
        return count;
    }

    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not {} graph) return 0;
        var instructions = graph.Instructions.ToArray();
        var constantWebs = ConstantCompareWebs(method, instructions) + UniformCopyWebs(method, instructions) + BoxedAddressWebs(instructions);
        // (BDSP fork) a box's result is an object reference: an untyped one compared against 0 (the inlined covariant array
        // store's `if (boxed != null)` check) loaded the 0 as an int (compares O with I4)
        var boxed = 0;
        foreach (var box in instructions)
            if (box is { OpCode: OpCode.Box, Operands: [LocalVariable { Type: null } boxResult, ..] }
                && instructions.Count(i => ReferenceEquals(i.Destination, boxResult)) == 1)
            { boxResult.Type = method.AppContext.SystemTypes.SystemObjectType; boxed++; }
        if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_LATE_SCALAR") == method.UnderlyingPointer.ToString("X"))
            foreach (var probe in instructions.Where(i => i.Destination is LocalVariable { Type: null }))
                System.Console.Error.WriteLine($"late-scalar untyped: {probe} read={probe.NativeReadSize} write={probe.NativeWriteSize} arith={probe.NativeArithmeticSize}");
        if (!instructions.Any(i => i.Destination is LocalVariable {Type: null}
            && i.Operands.Any(o => o is LocalVariable local && Integral(local.Type)
                || o is FieldReference field && Copyable(field.Field.FieldType)
                || o is LocalVariable copied && Copyable(copied.Type)
                || o is ArrayLength
                || o is MemoryOperand { Base: LocalVariable { Type: ByRefTypeAnalysisContext } }
                || o is ArrayAccess { Array.Type: SzArrayTypeAnalysisContext { ElementType: var element } } && Copyable(element)))) return constantWebs;
        var definitions = instructions.Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.ToArray());
        var homes = graph.Blocks.SelectMany(b => b.Instructions.Select((i, n) => (i, b, n)))
            .GroupBy(x => x.i).Where(g => g.Count() == 1).ToDictionary(g => g.Key, g => g.Single());
        var dominance = new DominatorInfo(graph);
        var implicitWrites = instructions.Where(i => i.ImplicitDefinition != null)
            .Select(i => (i.ImplicitDefinition!.Value.Number, i.ImplicitDefinition.Value.Name)).ToHashSet();
        var safeResults = new Dictionary<LocalVariable, bool>();

        bool Dominates(Instruction definition, Instruction use)
            => homes.TryGetValue(definition, out var a) && homes.TryGetValue(use, out var b)
                && (ReferenceEquals(a.b, b.b) ? a.n < b.n : dominance.Dominates(a.b, b.b));
        bool Clobbered(LocalVariable local) => implicitWrites.Contains((local.Register.Number, local.Register.Name));
        // (BDSP fork) locals the merged pass typed: every definition agreed on that type, so any use sees it
        var mergedTyped = new HashSet<LocalVariable>();
        bool StableAt(LocalVariable local, Instruction use)
        {
            if (Clobbered(local)) return false;
            if (mergedTyped.Contains(local)) return true;
            if (!definitions.TryGetValue(local, out var values)) return method.ParameterLocals.Contains(local);
            return values.Length == 1 && Dominates(values[0], use);
        }
        bool SafeResult(LocalVariable local, Instruction definition)
        {
            if (method.ParameterLocals.Contains(local) || Clobbered(local)
                || !definitions.TryGetValue(local, out var values) || values.Length != 1) return false;
            var used = false;
            foreach (var instruction in instructions)
                for (var index = 0; index < instruction.Operands.Count; index++)
                {
                    var operand = instruction.Operands[index];
                    // Exclude only the actual write slot, not a repeated input.
                    var write = instruction.OpCode is OpCode.Call or OpCode.IndirectCall ? 1 : 0;
                    if (index == write && ReferenceEquals(operand, instruction.Destination)) continue;
                    if (!Contains(operand, local)) continue;
                    used = true;
                    if (EscapesAsAddress(operand, local) || !Dominates(definition, instruction)) return false;
                }
            return used;
        }

        var changes = 0;
        // (BDSP fork) a value typed by the merged pass (a loop sum `n += x`) types the single-definition arithmetic over it
        // (`n * 100 / d`): alternate the two until neither grows
        for (var pass = 0; pass < 4; pass++)
        {
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var instruction in instructions)
            {
                if (instruction.Destination is not LocalVariable {Type: null} result) continue;
                TypeAnalysisContext? type = null;
                if (instruction.OpCode is OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide
                        // (BDSP fork) the bitwise/shift forms too: `len & 0xFFFFFFFF` (UXTW) of a late Length
                        or OpCode.And or OpCode.Or or OpCode.Xor
                        or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned
                    && ArithmeticWidth(instruction) is 4 or 8 && instruction.NativeFloatingPointSize == 0
                    && instruction.Operands is [_, var left, var right])
                {
                    // (BDSP fork) an enum or Boolean operand is its integral storage too (`id - 7` of a late AffinityID element)
                    bool Known(IOperand operand) => operand is LocalVariable local
                        && Scalar(local.Type) && StableAt(local, instruction);
                    if ((Known(left) || Known(right))
                        && (Known(left) || left is Immediate) && (Known(right) || right is Immediate))
                        // W writes clear the upper half of X. Retain unsigned
                        // storage here so a later I8 use cannot sign-extend bit31.
                        // Signed managed consumers still request their own view.
                        type = ArithmeticWidth(instruction) == 4
                            ? method.AppContext.SystemTypes.SystemUInt32Type : method.AppContext.SystemTypes.SystemInt64Type;
                }
                // (gap-verify r3) a bitwise not / negation of an integer typed late: the same stack width (`~len` of a W value
                // in CheckMessageWidth, `~n` of an Int64 in copyString were object locals). Booleans keep their own rule.
                // (gap-verify r4) the operand's own definitions need not agree (copyString's `~n` of a loop counter with two definitions):
                // the result's width is the native operation's when known (a W-form mvn is 32 bits), else the operand's stack width
                else if (instruction is {OpCode: OpCode.Not or OpCode.Negate, NativeFloatingPointSize: 0, Operands: [_, LocalVariable negated]}
                    && Scalar(negated.Type) && negated.Type!.FullName != "System.Boolean"
                    && (StableAt(negated, instruction) || !Clobbered(negated) && instruction.NativeLogicalSize is 4 or 8))
                    type = (instruction.NativeLogicalSize is 4 or 8 ? instruction.NativeLogicalSize : StackWidth(negated.Type)) == 8
                        ? method.AppContext.SystemTypes.SystemInt64Type : method.AppContext.SystemTypes.SystemUInt32Type;
                // (gap-verify r3) a scalar read through a managed pointer typed late (`v = *(int*)unboxed` of an unbox's Int32&)
                else if (instruction is {OpCode: OpCode.Move, NativeWriteSize: 0,
                        Operands: [_, MemoryOperand {Index: null, Scale: 0, Addend: 0, Base: LocalVariable {Type: ByRefTypeAnalysisContext {ElementType: var pointee}} pointer}]}
                    && Copyable(pointee) && StableAt(pointer, instruction)
                    && (instruction.NativeReadSize == 0
                        || instruction.NativeReadSize == TypeSizes.UnboxedSize(pointee, method.AppContext.Binary.PointerSizeBytes)))
                    type = pointee;
                else if (instruction is {OpCode: OpCode.Move, Operands: [_, LocalVariable source]}
                    && Copyable(source.Type) && StableAt(source, instruction)
                    && (instruction.NativeRegisterCopySize == TypeSizes.UnboxedSize(source.Type!, method.AppContext.Binary.PointerSizeBytes)
                        || instruction.Index == -1 && instruction.NativeRegisterCopySize == 0)
                    && instruction.NativeReadSize == 0 && instruction.NativeWriteSize == 0)
                    type = source.Type;
                // (BDSP fork) ArrayRecovery turns [arr+0x18] into Length after the type fixpoint
                else if (instruction is {OpCode: OpCode.Move, Operands: [_, ArrayLength], NativeWriteSize: 0}
                    // (il2cpp_array_size_t max_length is pointer-sized: ldr x9,[arr,#0x18]; always 0..int.MaxValue)
                    && instruction.NativeReadSize is 0 or 4 or 8)
                    type = method.AppContext.SystemTypes.SystemInt32Type;
                else if (instruction is {OpCode: OpCode.Move, Operands: [_, FieldReference field]}
                    && Copyable(field.Field.FieldType) && instruction.NativeWriteSize == 0
                    && instruction.NativeReadSize == TypeSizes.UnboxedSize(field.Field.FieldType, method.AppContext.Binary.PointerSizeBytes))
                    type = field.Field.FieldType;
                // (BDSP fork) an element load of exact width: `b = bytes[i]` after the late array/induction recovery
                else if (instruction is {OpCode: OpCode.Move, NativeWriteSize: 0,
                        Operands: [_, ArrayAccess {Array.Type: SzArrayTypeAnalysisContext {ElementType: var element}}]}
                    && Copyable(element) && (instruction.NativeReadSize == 0
                        || instruction.NativeReadSize == TypeSizes.UnboxedSize(element, method.AppContext.Binary.PointerSizeBytes)))
                    type = element;
                if (type == null) continue;
                if (!safeResults.TryGetValue(result, out var safe))
                    safeResults[result] = safe = SafeResult(result, instruction);
                if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_LATE_SCALAR") == method.UnderlyingPointer.ToString("X"))
                    System.Console.Error.WriteLine($"late-scalar {instruction} -> {type.FullName} safe={safe} clobbered={Clobbered(result)} defs={(definitions.TryGetValue(result, out var d) ? d.Length : 0)}");
                if (!safe) continue;
                result.Type = type;
                changed = true;
                changes++;
            }
        }
        var merged = RunMerged(method, instructions, definitions, Clobbered, StableAt, mergedTyped);
        changes += merged;
        if (merged == 0) break;
        safeResults.Clear();
        }
        return boxed + changes + constantWebs;
    }

    // (BDSP fork) A value with SEVERAL definitions (a loop counter `n += cond`, a select `x = c ? len - 4 : 0`, a loaded
    // element on two paths) is typed when every definition that carries a type agrees on it and the others are constants
    // or the value itself: `Move v, 0; Add v, v, flag(bool)`, `Subtract v, 4, 4; Subtract v, len(Int64), 4`. Each definition
    // must be one of the single-definition forms above (arithmetic over stable integral/Boolean operands, a copy, an
    // element/field/length load of exact width); its uses must not take it as an address.
    private static int RunMerged(MethodAnalysisContext method, Instruction[] instructions,
        Dictionary<LocalVariable, Instruction[]> definitions, System.Func<LocalVariable, bool> clobbered,
        System.Func<LocalVariable, Instruction, bool> stableAt, HashSet<LocalVariable> mergedTyped)
    {
        var system = method.AppContext.SystemTypes;
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        var changes = 0;
        for (var round = 0; round < 4; round++)
        {
            var grew = false;
            foreach (var (local, writes) in definitions)
            {
                if (local.Type != null || writes.Length < 2 || method.ParameterLocals.Contains(local) || clobbered(local)) continue;
                TypeAnalysisContext? agreed = null;
                var ok = true;
                foreach (var write in writes)
                {
                    if (!ReferenceEquals(write.Destination, local)) { ok = false; break; }
                    TypeAnalysisContext? type = null;
                    var neutral = false;
                    bool Self(IOperand operand) => operand is LocalVariable self && ReferenceEquals(self, local);
                    bool Known(IOperand operand) => operand is LocalVariable known && !Self(operand)
                        && (Integral(known.Type) || known.Type?.FullName == "System.Boolean"
                            || known.Type is { IsEnumType: true, EnumUnderlyingType: var u } && Integral(u))
                        && stableAt(known, write);
                    if (write.OpCode is OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide or OpCode.And or OpCode.Or or OpCode.Xor
                            or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned
                        && ArithmeticWidth(write) is 4 or 8 && write.NativeFloatingPointSize == 0
                        && write.Operands is [_, var left, var right])
                    {
                        if (!(Known(left) || Self(left) || left is Immediate) || !(Known(right) || Self(right) || right is Immediate)) { ok = false; break; }
                        if (Known(left) || Known(right))
                            type = ArithmeticWidth(write) == 4 ? system.SystemUInt32Type : system.SystemInt64Type;
                        else neutral = true;
                    }
                    else if (write is { OpCode: OpCode.Move, NativeWriteSize: 0, Operands: [_, Immediate] }) neutral = true;
                    else if (write is { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0, Operands: [_, LocalVariable source] }
                        && Copyable(source.Type) && stableAt(source, write)
                        && (write.NativeRegisterCopySize == TypeSizes.UnboxedSize(source.Type!, pointerSize) || write.NativeRegisterCopySize == 0))
                        type = source.Type;
                    else if (write is { OpCode: OpCode.Move, NativeWriteSize: 0, Operands: [_, ArrayLength] } && write.NativeReadSize is 0 or 4 or 8)
                        type = system.SystemInt32Type;
                    // (gap-verify r8) the loop's step through an untyped temporary: v = t where t's only definitions are integer
                    // arithmetic over v itself and constants (GMSPointDataModel.AddHistoryData: n = len & 0xFFFFFFFF; t = n - 1; n = t)
                    // - neutral, t is typed from v right after
                    else if (write is { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0, Operands: [_, LocalVariable { Type: null } step] }
                        && definitions.TryGetValue(step, out var stepWrites) && stepWrites.Length > 0
                        && stepWrites.All(d => d.OpCode is OpCode.Add or OpCode.Subtract && d.NativeFloatingPointSize == 0
                            && d.Operands is [_, var a, var b] && (Self(a) && b is Immediate || Self(b) && a is Immediate)))
                        neutral = true;
                    else if (write is { OpCode: OpCode.Move, NativeWriteSize: 0, Operands: [_, FieldReference field] }
                        && Copyable(field.Field.FieldType) && write.NativeReadSize == TypeSizes.UnboxedSize(field.Field.FieldType, pointerSize))
                        type = field.Field.FieldType;
                    else if (write is { OpCode: OpCode.Move, NativeWriteSize: 0, Operands: [_, ArrayAccess { Array.Type: SzArrayTypeAnalysisContext { ElementType: var element } }] }
                        && Copyable(element) && write.NativeReadSize is var width && (width == 0 || width == TypeSizes.UnboxedSize(element, pointerSize)))
                        type = element;
                    else { ok = false; break; }
                    if (neutral) continue;
                    if (agreed == null) agreed = type;
                    else if (agreed.FullName != type!.FullName) { ok = false; break; }
                }
                if (!ok || agreed == null) continue;
                // no use may take it as an address (a field base, an element array, &local)
                if (instructions.Any(i => i.Operands.Select((o, n) => (o, n)).Any(p =>
                        !(p.n == (i.OpCode is OpCode.Call or OpCode.IndirectCall ? 1 : 0) && ReferenceEquals(p.o, i.Destination))
                        && EscapesAsAddress(p.o, local)))) continue;
                if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_LATE_SCALAR") == method.UnderlyingPointer.ToString("X"))
                    System.Console.Error.WriteLine($"late-scalar merged {local} -> {agreed.FullName} defs={writes.Length}");
                local.Type = agreed;
                mergedTyped.Add(local);
                grew = true;
                changes++;
            }
            if (!grew) break;
        }
        return changes;
    }

    // (gap-calls r10) after late field reads (the slot split's first-field reads): float arithmetic whose result is still untyped
    // while every operand is the same float type (or a float literal) gives that type, as does a plain copy of such a value - the
    // early fixpoint had run before these operands were known (Snowfield: x*x + y*y + z*z of a Vector3 field)
    public static int FloatArithmetic(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var count = 0;
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var instruction in graph.Instructions)
            {
                if (instruction.Destination is not LocalVariable { Type: null } result) continue;
                var sources = instruction.OpCode switch
                {
                    OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide => instruction.Operands.Skip(1).ToList(),
                    OpCode.Negate or OpCode.Absolute => instruction.Operands.Skip(1).ToList(),
                    OpCode.Move when instruction.Operands.Count == 2 && instruction.NativeReadSize == 0 && instruction.NativeWriteSize == 0
                        && instruction.Operands[1] is LocalVariable => instruction.Operands.Skip(1).ToList(),
                    _ => null,
                };
                if (sources is not { Count: > 0 }) continue;
                TypeAnalysisContext? floating = null;
                var ok = true;
                foreach (var source in sources)
                {
                    var type = source switch
                    {
                        LocalVariable { Type: { FullName: "System.Single" or "System.Double" } t } => t,
                        FloatLiteral => method.AppContext.SystemTypes.SystemSingleType,
                        DoubleLiteral => method.AppContext.SystemTypes.SystemDoubleType,
                        _ => null,
                    };
                    if (type == null || floating != null && !ReferenceEquals(floating, type)) { ok = false; break; }
                    floating = type;
                }
                if (!ok || floating == null) continue;
                result.Type = floating;
                changed = true;
                count++;
            }
        }
        return count;
    }
}
