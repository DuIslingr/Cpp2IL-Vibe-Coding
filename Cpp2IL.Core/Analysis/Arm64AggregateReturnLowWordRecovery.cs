using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// A native W comparison reads a four-byte view of a small ordinary X0/X1
// aggregate return. Proven X-register copies and LSR #32 preserve that view
// even when intermediate SSA locals were inferred to be UInt64.
// Preserve the actual call and every other aggregate consumer. No reinterpret
// cast, getter call, discarded upper lane or synthesized default is introduced.
public static class Arm64AggregateReturnLowWordRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.AppContext.InstructionSet is not NewArmV8InstructionSet
            || method.AppContext.Binary.PointerSizeBytes != 8
            || !CheckedUnboxRecovery.SupportsBinaryAgnostic(method.AppContext)
            || method.ControlFlowGraph is not {} graph) return 0;
        var definitions = graph.Instructions.Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.Count() == 1 ? g.Single() : null);
        var changed = 0;
        // operands change below, never blocks, instruction positions or definitions
        var snapshot = new GraphSnapshot(graph);
        changed += RetypeRegisterResults(method, graph, definitions);
        foreach (var instruction in graph.Instructions.ToArray())
        {
            // (gap-memory r12) a W store (`str w0, [x19, #off]` of Pop()'s EvCallData - this._eventListIndex = data.EventListIndex)
            // or the return of a method returning a 4-byte integer (ret reads w0: GetSealData(id).Count after `lsr x0, x0, #32`)
            // reads the same four-byte view
            if (instruction is { OpCode: OpCode.Move, NativeWriteSize: 4, NativeFloatingPointSize: 0, Operands: [FieldReference, LocalVariable] }
                    or { OpCode: OpCode.Return, Operands: [LocalVariable] })
            {
                var storedSlot = instruction.OpCode == OpCode.Return ? 0 : 1;
                if (instruction.OpCode == OpCode.Return && !FourByteInteger(method.ReturnType)
                    || instruction.Operands[storedSlot] is not LocalVariable stored
                    || !TryResolveRegisterView(graph, definitions, instruction, stored, out var viewRoot, out var viewOrigin, out var viewOffset, snapshot)
                    || ProvenAggregateReturn(method, viewRoot, viewOrigin) is not { } viewType
                    || NestedFieldAccess.Find(viewType, viewRoot, viewOffset, 4, method) is not { Parent: null } viewField
                    || viewField.Field.IsStatic || viewField.Field.Offset != viewOffset || viewField.Field.BackingData == null
                    || viewField.Field.Attributes.HasFlag(FieldAttributes.Literal)
                    || viewField.Field.Visibility != FieldAttributes.Public && !TrivialConstructorRecovery.SameType(viewField.Field.DeclaringType, method.DeclaringType)
                    || !FourByteInteger(viewField.Field.FieldType)
                    || instruction.OpCode == OpCode.Move && !FourByteInteger(((FieldReference)instruction.Operands[0]).Field.FieldType)) continue;
                instruction.SetOperand(storedSlot, viewField);
                changed++;
                continue;
            }
            // (BDSP fork 2026-12-02) a W arithmetic (`sub w8, w0, w1` of GetUgItem(id).Count - num) reads the same view
            var arithmetic = instruction is { NativeArithmeticSize: 4, NativeFloatingPointSize: 0,
                OpCode: OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.And or OpCode.Or or OpCode.Xor };
            // (BDSP fork) a narrow mask (`and w8, w0, #0xffff` of GetAffixSealData(..).SealId) reads the first field of that width
            var maskWidth = instruction is { OpCode: OpCode.And, Operands: [_, _, Immediate { Value: 0xFF or 0xFFFF } mask] } ? (mask.Value == 0xFF ? 1 : 2) : 0;
            if (instruction.Operands.Count != 3
                || maskWidth == 0 && !arithmetic && (instruction.NativeComparisonSize != 4 || instruction.OpCode is not (OpCode.CheckEqual or OpCode.CheckNotEqual
                    or OpCode.CheckLess or OpCode.CheckLessOrEqual
                    or OpCode.CheckGreater or OpCode.CheckGreaterOrEqual))) continue;
            for (var index = 1; index <= 2; index++)
            {
                if (instruction.Operands[index] is not LocalVariable value
                    || !TryResolveRegisterView(graph, definitions, instruction, value,
                        out var root, out var origin, out var offset, snapshot)
                    || root.Type is not {} type
                    || !type.IsValueType || TypeSizes.IsScalarValueType(type)
                    || type.IsGenericInstance || type.HasAnyGenericParameters()
                    || type.Definition?.RawSizes == null
                    || TypeSizes.UnboxedSize(type, 8) is <= 4 or > 16
                    || Arm64HfaLayout.Fields(type) != null) continue;
                if (origin is not { OpCode: OpCode.Call, NativeVirtualDispatch: false,
                        Operands: [MethodAnalysisContext target, LocalVariable returned, ..] }
                    || !ReferenceEquals(returned, root) || root.Register.Name != "X0"
                    || !HasMetadata(target) || target.UnderlyingPointer == 0
                    || origin.NativeDirectCallTarget != target.UnderlyingPointer
                    || !method.AppContext.MethodsByAddress.TryGetValue(target.UnderlyingPointer, out var aliases)
                    || !ProveReturnAliases(method, target, aliases)
                    || !TrivialConstructorRecovery.SameType(target.ReturnType, type)
                    || method.AppContext.InstructionSet.CallingConventionResolver!.ReturnsViaHiddenBuffer(target)) continue;
                if (maskWidth != 0)
                {
                    if (index != 1 || offset != 0 || NestedFieldAccess.Find(type, root, 0, maskWidth, method) is not { Parent: null } narrow
                        || narrow.Field.IsStatic || narrow.Field.Offset != 0 || narrow.Field.BackingData == null
                        || (narrow.Field.Visibility != FieldAttributes.Public && !TrivialConstructorRecovery.SameType(narrow.Field.DeclaringType, method.DeclaringType))
                        || (narrow.Field.FieldType.IsEnumType ? narrow.Field.FieldType.EnumUnderlyingType : narrow.Field.FieldType)?.FullName is not
                            ("System.Byte" or "System.SByte" or "System.UInt16" or "System.Int16" or "System.Char" or "System.Boolean")
                        || TypeSizes.UnboxedSize(narrow.Field.FieldType, 8) != maskWidth) continue;
                    instruction.SetOperand(index, narrow);
                    changed++;
                    continue;
                }
                var field = NestedFieldAccess.Find(type, root, offset, 4, method);
                if (field == null || field.Parent != null
                    || !ProveField(field.Field, method, instruction, offset)) continue;
                instruction.SetOperand(index, field);
                changed++;
            }
        }
        changed += RecoverMaskedShifts(method, graph, definitions, snapshot);
        changed += RecoverMaskedNot(method, graph, definitions, snapshot);
        changed += RecoverMaskedConversions(method, graph, definitions, snapshot);
        changed += RecoverReferenceArguments(method, graph, definitions, snapshot);
        return changed;
    }

    // (BDSP fork 2026-12-02) `~ret & 0xFF` (mvn w8, w0; and w8, w8, #0xff - !Array.Find(..).IsNull inlined over PoffinData's
    // first byte): a Not of a small aggregate return whose every use masks it to one narrow width reads the first field of
    // that width
    private static int RecoverMaskedNot(MethodAnalysisContext method, ISILControlFlowGraph graph, Dictionary<LocalVariable, Instruction?> definitions,
        GraphSnapshot snapshot)
    {
        var changed = 0;
        foreach (var not in graph.Instructions.ToArray())
        {
            if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_LOWWORD") == method.UnderlyingPointer.ToString("X") && not.OpCode == OpCode.Not)
            {
                var resolved = not.Operands is [_, LocalVariable v] && TryResolveRegisterView(graph, definitions, not, v, out var r, out var o, out var off);
                System.Console.Error.WriteLine($"lowword not {not} resolved={resolved}");
                if (resolved && not.Operands[1] is LocalVariable v2 && TryResolveRegisterView(graph, definitions, not, v2, out var r2, out var o2, out var off2))
                    System.Console.Error.WriteLine($"  root={r2} type={r2.Type} origin={o2} off={off2} target={(o2?.Operands.FirstOrDefault() as MethodAnalysisContext)?.GetType().Name} aliases="
                        + (o2?.Operands.FirstOrDefault() is MethodAnalysisContext t && method.AppContext.MethodsByAddress.TryGetValue(t.UnderlyingPointer, out var al)
                            ? string.Join(";", al.Select(a => a + "/" + a.ReturnType + "/" + HasMetadata(a))) + " prove=" + ProveReturnAliases(method, t, al) + " direct=" + (o2!.NativeDirectCallTarget == t.UnderlyingPointer) : "none"));
            }
            if (not is not { OpCode: OpCode.Not, Operands: [LocalVariable result, LocalVariable value] }
                || !TryResolveRegisterView(graph, definitions, not, value, out var root, out var origin, out var offset, snapshot) || offset != 0
                || root.Type is not { IsValueType: true } type || TypeSizes.IsScalarValueType(type) || type.IsGenericInstance
                || type.HasAnyGenericParameters() || type.Definition?.RawSizes == null || TypeSizes.UnboxedSize(type, 8) is <= 1 or > 16
                || Arm64HfaLayout.Fields(type) != null) continue;
            if (origin is not { OpCode: OpCode.Call, NativeVirtualDispatch: false, Operands: [MethodAnalysisContext target, LocalVariable returned, ..] }
                || !ReferenceEquals(returned, root) || root.Register.Name != "X0" || !HasMetadata(target) || target.UnderlyingPointer == 0
                || origin.NativeDirectCallTarget != target.UnderlyingPointer
                || !method.AppContext.MethodsByAddress.TryGetValue(target.UnderlyingPointer, out var aliases)
                || !ProveReturnAliases(method, target, aliases) || !TrivialConstructorRecovery.SameType(target.ReturnType, type)
                || method.AppContext.InstructionSet.CallingConventionResolver!.ReturnsViaHiddenBuffer(target)) continue;
            // every use masks it (directly, or through a 32-bit conversion; the mask an immediate or a local holding one)
            long? MaskValue(IOperand operand)
            {
                for (var depth = 0; depth < 4; depth++)
                {
                    if (operand is Immediate immediate) return immediate.Value;
                    if (operand is not LocalVariable holder || !definitions.TryGetValue(holder, out var def) || def == null) return null;
                    operand = def switch
                    {
                        { OpCode: OpCode.Move, Operands: [_, var source] } => source,
                        { OpCode: OpCode.NumericConvert, Operands: [_, _, _, var source] } => source,
                        _ => null!,
                    };
                    if (operand == null) return null;
                }
                return null;
            }
            // (gap-rejects r9) the instructions READING it: a local's own definition names it as its destination operand, which is
            // no use (the chained Or/Move/NumericConvert rules saw it as a second, unmatched use and gave up)
            List<Instruction> UsesOf(LocalVariable local) => graph.Instructions
                .Where(i => !ReferenceEquals(i, not) && i.Operands.Where((o, k) => !(k == (i.OpCode is OpCode.Call ? 1 : 0) && ReferenceEquals(o, i.Destination)))
                    .Any(o => o is LocalVariable l && ReferenceEquals(l, local))).ToList();
            int WidthOf(Instruction use, LocalVariable value, int depth)
            {
                if (use is { OpCode: OpCode.And, Operands: [_, var a, var b] })
                {
                    var other = a is LocalVariable la && ReferenceEquals(la, value) ? b : b is LocalVariable lb && ReferenceEquals(lb, value) ? a : null;
                    return other != null && MaskValue(other) is { } mask ? mask switch { 0xFF => 1, 0xFFFF => 2, _ => 0 } : 0;
                }
                if (depth < 3 && use is { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0, Operands: [LocalVariable copy, LocalVariable copied] }
                    && ReferenceEquals(copied, value) && definitions.TryGetValue(copy, out var copyDef) && copyDef != null)
                {
                    var next = UsesOf(copy).Select(u => WidthOf(u, copy, depth + 1)).Distinct().ToList();
                    return next is [var single] ? single : 0;
                }
                // `0 | x` (a bitfield insert into a cleared register) is x
                if (depth < 3 && use is { OpCode: OpCode.Or, Operands: [LocalVariable merged, var p, var q] }
                    && (p is Immediate { Value: 0 } && q is LocalVariable lq && ReferenceEquals(lq, value)
                        || q is Immediate { Value: 0 } && p is LocalVariable lp && ReferenceEquals(lp, value))
                    && definitions.TryGetValue(merged, out var mergedDef) && mergedDef != null)
                {
                    var next = UsesOf(merged).Select(u => WidthOf(u, merged, depth + 1)).Distinct().ToList();
                    return next is [var single] ? single : 0;
                }
                if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_LOWWORD") == method.UnderlyingPointer.ToString("X"))
                    System.Console.Error.WriteLine($"  use {use}");
                if (depth < 3 && use is { OpCode: OpCode.NumericConvert, Operands: [LocalVariable { Type.FullName: "System.UInt32" or "System.Int32" } converted, _, _, LocalVariable convertedFrom] }
                    && ReferenceEquals(convertedFrom, value))
                {
                    var next = UsesOf(converted).Select(u => WidthOf(u, converted, depth + 1)).Distinct().ToList();
                    return next is [var single] ? single : 0;
                }
                return 0;
            }
            var uses = UsesOf(result);
            var widths = uses.Select(u => WidthOf(u, result, 0)).Distinct().ToList();
            if (uses.Count == 0 || widths is not [var width and > 0]) continue;
            if (FirstField(type, root) is not { } narrow
                || narrow.Field.IsStatic || narrow.Field.BackingData == null
                || (narrow.Field.Visibility != FieldAttributes.Public && !TrivialConstructorRecovery.SameType(narrow.Field.DeclaringType, method.DeclaringType))
                || (narrow.Field.FieldType.IsEnumType ? narrow.Field.FieldType.EnumUnderlyingType : narrow.Field.FieldType)?.FullName is not
                    ("System.Byte" or "System.SByte" or "System.UInt16" or "System.Int16" or "System.Char" or "System.Boolean")
                || TypeSizes.UnboxedSize(narrow.Field.FieldType, 8) != width) continue;
            not.SetOperand(1, narrow);
            if (result.Type == null || result.Type.IsValueType && !TypeSizes.IsScalarValueType(result.Type))
                result.Type = method.AppContext.SystemTypes.SystemInt32Type;
            changed++;
        }
        return changed;
    }

    // (gap-rejects r10) `tst w0, #0xff` of a small aggregate return (UnionSaveData.IsInitTalk inlined: get_unionSaveData()'s X0
    // tested by its first byte): lifted as a 32-bit conversion of the whole struct ANDed with a converted 0xff. A 32-bit
    // conversion of the return's low word whose every use ANDs it with one narrow mask (0xff / 0xffff, directly or through a
    // conversion) reads the first field of that width - the masked bytes are exactly that field
    private static int RecoverMaskedConversions(MethodAnalysisContext method, ISILControlFlowGraph graph, Dictionary<LocalVariable, Instruction?> definitions,
        GraphSnapshot snapshot)
    {
        var changed = 0;
        long? MaskValue(IOperand operand)
        {
            for (var depth = 0; depth < 4; depth++)
            {
                if (operand is Immediate immediate) return immediate.Value;
                if (operand is not LocalVariable holder || !definitions.TryGetValue(holder, out var def) || def == null) return null;
                operand = def switch
                {
                    { OpCode: OpCode.Move, Operands: [_, var source] } => source,
                    { OpCode: OpCode.NumericConvert, Operands: [_, _, _, var source] } => source,
                    _ => null!,
                };
                if (operand == null) return null;
            }
            return null;
        }
        foreach (var convert in graph.Instructions.ToArray())
        {
            if (convert is not { OpCode: OpCode.NumericConvert, Operands: [LocalVariable result, TypeAnalysisContext { FullName: "System.UInt32" or "System.Int32" }, _, LocalVariable value] }
                || !definitions.TryGetValue(result, out var resultDef) || resultDef == null
                || !TryResolveRegisterView(graph, definitions, convert, value, out var root, out var origin, out var offset, snapshot) || offset != 0
                || root.Type is not { IsValueType: true } type || TypeSizes.IsScalarValueType(type) || type.IsGenericInstance
                || type.HasAnyGenericParameters() || type.Definition?.RawSizes == null || TypeSizes.UnboxedSize(type, 8) is <= 1 or > 16
                || Arm64HfaLayout.Fields(type) != null) continue;
            if (origin is not { OpCode: OpCode.Call, NativeVirtualDispatch: false, Operands: [MethodAnalysisContext target, LocalVariable returned, ..] }
                || !ReferenceEquals(returned, root) || root.Register.Name != "X0" || !HasMetadata(target) || target.UnderlyingPointer == 0
                || origin.NativeDirectCallTarget != target.UnderlyingPointer
                || !method.AppContext.MethodsByAddress.TryGetValue(target.UnderlyingPointer, out var aliases)
                || !ProveReturnAliases(method, target, aliases) || !TrivialConstructorRecovery.SameType(target.ReturnType, type)
                || method.AppContext.InstructionSet.CallingConventionResolver!.ReturnsViaHiddenBuffer(target)) continue;
            var uses = graph.Instructions.Where(i => !ReferenceEquals(i, convert)
                && i.Operands.Where((o, k) => !(k == (i.OpCode is OpCode.Call ? 1 : 0) && ReferenceEquals(o, i.Destination)))
                    .Any(o => o is LocalVariable l && ReferenceEquals(l, result))).ToList();
            var widths = uses.Select(use => use is { OpCode: OpCode.And, Operands: [_, var a, var b] }
                    && (a is LocalVariable la && ReferenceEquals(la, result) ? b : b is LocalVariable lb && ReferenceEquals(lb, result) ? a : null) is { } other
                    && MaskValue(other) is { } mask ? mask switch { 0xFF => 1, 0xFFFF => 2, _ => 0 } : 0).Distinct().ToList();
            if (uses.Count == 0 || widths is not [var width and > 0]) continue;
            if (FirstField(type, root) is not { } narrow
                || narrow.Field.IsStatic || narrow.Field.BackingData == null
                || (narrow.Field.Visibility != FieldAttributes.Public && !TrivialConstructorRecovery.SameType(narrow.Field.DeclaringType, method.DeclaringType))
                || (narrow.Field.FieldType.IsEnumType ? narrow.Field.FieldType.EnumUnderlyingType : narrow.Field.FieldType)?.FullName is not
                    ("System.Byte" or "System.SByte" or "System.UInt16" or "System.Int16" or "System.Char" or "System.Boolean")
                || TypeSizes.UnboxedSize(narrow.Field.FieldType, 8) != width) continue;
            convert.SetOperand(2, narrow.Field.FieldType.IsEnumType ? narrow.Field.FieldType.EnumUnderlyingType! : narrow.Field.FieldType);
            convert.SetOperand(3, narrow);
            changed++;
        }
        return changed;
    }

    // (BDSP fork) An X0:X1 aggregate (9..16 bytes, not HFA) whose X0 is passed on as a call argument where the callee
    // takes one integer register - a reference parameter or receiver: the register is the aggregate's first eight
    // bytes, i.e. its reference field at offset 0 (Macro.ParseBool(macro.GetValue(n)) inlined: IsNullOrEmpty(value.Name)
    // passes GetValue's X0 straight on). The whole struct there is no CIL (a struct where a string is wanted).
    private static int RecoverReferenceArguments(MethodAnalysisContext method, ISILControlFlowGraph graph,
        Dictionary<LocalVariable, Instruction?> definitions, GraphSnapshot snapshot)
    {
        var changed = 0;
        foreach (var call in graph.Instructions.ToArray())
        {
            if (!call.IsCall || call.Operands.Count < 2 || call.Operands[0] is not MethodAnalysisContext callee) continue;
            var first = call.OpCode == OpCode.CallVoid ? 1 : 2;
            for (var slot = first; slot < call.Operands.Count; slot++)
            {
                var position = slot - first;
                TypeAnalysisContext? wanted;
                if (!callee.IsStatic) wanted = position == 0 ? callee.DeclaringType : position - 1 < callee.Parameters.Count ? callee.Parameters[position - 1].ParameterType : null;
                else wanted = position < callee.Parameters.Count ? callee.Parameters[position].ParameterType : null;
                if (wanted == null || wanted.IsValueType || wanted is GenericParameterTypeAnalysisContext or ByRefTypeAnalysisContext or PointerTypeAnalysisContext
                    || call.Operands[slot] is not LocalVariable value
                    || value.Type is not { IsValueType: true } aggregate || TypeSizes.IsScalarValueType(aggregate)
                    || !TryResolveRegisterView(graph, definitions, call, value, out var root, out var origin, out var offset, snapshot)
                    || offset != 0 || root.Type is not { } type || !TrivialConstructorRecovery.SameType(type, aggregate)
                    || type.IsGenericInstance || type.HasAnyGenericParameters() || type.Definition?.RawSizes == null
                    || TypeSizes.UnboxedSize(type, 8) is <= 8 or > 16
                    || Arm64HfaLayout.Fields(type) != null) continue;
                if (origin is not { OpCode: OpCode.Call, NativeVirtualDispatch: false,
                        Operands: [MethodAnalysisContext target, LocalVariable returned, ..] }
                    || !ReferenceEquals(returned, root) || root.Register.Name != "X0"
                    || !HasMetadata(target) || target.UnderlyingPointer == 0
                    || origin.NativeDirectCallTarget != target.UnderlyingPointer
                    || !method.AppContext.MethodsByAddress.TryGetValue(target.UnderlyingPointer, out var aliases)
                    || !ProveReturnAliases(method, target, aliases)
                    || !TrivialConstructorRecovery.SameType(target.ReturnType, type)
                    || method.AppContext.InstructionSet.CallingConventionResolver!.ReturnsViaHiddenBuffer(target)) continue;
                if (NestedFieldAccess.Find(type, root, 0, 8, method) is not { Parent: null } field
                    || field.Field.IsStatic || field.Field.Offset != 0 || field.Field.FieldType.IsValueType
                    || field.Field.Attributes.HasFlag(FieldAttributes.Literal)
                    || (field.Field.Visibility != FieldAttributes.Public
                        && !TrivialConstructorRecovery.SameType(field.Field.DeclaringType, method.DeclaringType))
                    || !ReferenceAssignable(field.Field.FieldType, wanted)) continue;
                call.SetOperand(slot, field);
                changed++;
            }
        }
        return changed;
    }

    private static bool FourByteInteger(TypeAnalysisContext? type)
    {
        if (type is { IsEnumType: true }) type = type.EnumUnderlyingType;
        return type?.FullName is "System.Int32" or "System.UInt32";
    }

    // the small ordinary aggregate a proven direct call returned in X0 (root its result register), else null
    private static TypeAnalysisContext? ProvenAggregateReturn(MethodAnalysisContext method, LocalVariable root, Instruction? origin)
    {
        if (root.Type is not { IsValueType: true, IsEnumType: false } type || TypeSizes.IsScalarValueType(type)
            || type.IsGenericInstance || type.HasAnyGenericParameters() || type.Definition?.RawSizes == null
            || TypeSizes.UnboxedSize(type, 8) is <= 1 or > 16 || Arm64HfaLayout.Fields(type) != null) return null;
        if (origin is not { OpCode: OpCode.Call, NativeVirtualDispatch: false, Operands: [MethodAnalysisContext target, LocalVariable returned, ..] }
            || !ReferenceEquals(returned, root) || root.Register.Name != "X0" || !HasMetadata(target) || target.UnderlyingPointer == 0
            || origin.NativeDirectCallTarget != target.UnderlyingPointer
            || !method.AppContext.MethodsByAddress.TryGetValue(target.UnderlyingPointer, out var aliases)
            || !ProveReturnAliases(method, target, aliases) || !TrivialConstructorRecovery.SameType(target.ReturnType, type)
            || method.AppContext.InstructionSet.CallingConventionResolver!.ReturnsViaHiddenBuffer(target)) return null;
        return type;
    }

    // (gap-memory r12) a small ordinary aggregate a proven direct call returns in X0 (SaveItem from PlayerWork.GetItem) whose
    // result register the typing named after one scalar use - `return GetItem(n)` of ItemInfo.get_count typed it Int32, the
    // (ulong) view under `lsr x8, x0, #40` UInt64: the register holds the struct the call returns, so the local is that struct
    // and the view rules here read its fields by their bytes. A struct where a scalar is wanted was never CIL (the call's
    // result stored into a scalar local), so the retyping only replaces a body the verifier refused; a consumer no rule
    // rewrites leaves it refused the same way.
    private static int RetypeRegisterResults(MethodAnalysisContext method, ISILControlFlowGraph graph, Dictionary<LocalVariable, Instruction?> definitions)
    {
        var changed = 0;
        foreach (var call in graph.Instructions)
        {
            if (call is not { OpCode: OpCode.Call, NativeVirtualDispatch: false, Operands: [MethodAnalysisContext target, LocalVariable result, ..] }
                || result.Type?.FullName is not ("System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64")
                || result.Register.Name != "X0"
                || !definitions.TryGetValue(result, out var definition) || !ReferenceEquals(definition, call)
                || target.ReturnType is not { IsValueType: true, IsEnumType: false } returned || TypeSizes.IsScalarValueType(returned)
                || !graph.Instructions.Any(i => !ReferenceEquals(i, call) && i.Sources.Any(o => o is LocalVariable l && ReferenceEquals(l, result)))) continue;
            var previous = result.Type;
            result.Type = returned;
            if (ProvenAggregateReturn(method, result, call) == null) { result.Type = previous; continue; }
            changed++;
        }
        return changed;
    }

    // (gap-memory r12) `lsr x8, x0, #8k` of a small aggregate return whose every use, through register copies, phis and
    // widening or 32-bit conversions, masks it to w bytes (`tst w8, #0xff` - ItemInfo.get_bIsFavorite: GetItem(n).FavoriteFlag
    // at byte 5, merged with a dummy flag before the test): the bytes kept are exactly bytes [k, k + w) of the struct, the
    // field there when one field fills them - its value, zero-extended (the shift becomes that read, the masks stay)
    private static int RecoverMaskedShifts(MethodAnalysisContext method, ISILControlFlowGraph graph, Dictionary<LocalVariable, Instruction?> definitions,
        GraphSnapshot snapshot)
    {
        var changed = 0;
        var uses = new Dictionary<LocalVariable, List<Instruction>>();
        foreach (var instruction in graph.Instructions)
            foreach (var source in instruction.Sources.OfType<LocalVariable>())
            {
                if (!uses.TryGetValue(source, out var list)) uses[source] = list = [];
                if (!list.Contains(instruction)) list.Add(instruction);
            }
        long? MaskValue(IOperand operand)
        {
            for (var depth = 0; depth < 4; depth++)
            {
                if (operand is Immediate immediate) return immediate.Value;
                if (operand is not LocalVariable holder || !definitions.TryGetValue(holder, out var def) || def == null) return null;
                operand = def switch
                {
                    { OpCode: OpCode.Move, Operands: [_, var source] } => source,
                    { OpCode: OpCode.NumericConvert, Operands: [_, _, _, var source] } => source,
                    _ => null!,
                };
                if (operand == null) return null;
            }
            return null;
        }
        // the one width every use keeps (0: some use keeps more, or reads the value otherwise)
        int Width(LocalVariable value, HashSet<LocalVariable> seen)
        {
            if (!seen.Add(value) || seen.Count > 12 || !uses.TryGetValue(value, out var readers) || readers.Count == 0) return 0;
            var width = -1;
            foreach (var use in readers)
            {
                var w = use switch
                {
                    { OpCode: OpCode.And, Operands: [_, var a, var b] } when (a is LocalVariable la && ReferenceEquals(la, value)) != (b is LocalVariable lb && ReferenceEquals(lb, value))
                        => MaskValue(ReferenceEquals(a, value) ? b : a) switch { 0xFF => 1, 0xFFFF => 2, 0xFFFFFFFF => 4, _ => 0 },
                    { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0, NativeBitCast: 0, Operands: [LocalVariable copy, LocalVariable copied] }
                        when ReferenceEquals(copied, value) => Width(copy, seen),
                    { OpCode: OpCode.Phi, Operands: [LocalVariable merged, ..] } => Width(merged, seen),
                    { OpCode: OpCode.NumericConvert, Operands: [LocalVariable converted, TypeAnalysisContext { FullName: "System.UInt32" or "System.Int32" or "System.UInt64" or "System.Int64" } to, _, LocalVariable from] }
                        when ReferenceEquals(from, value) => Width(converted, seen) is var inner && (inner <= 4 || TypeSizes.UnboxedSize(to, 8) == 8) ? inner : 0,
                    _ => 0,
                };
                if (w == 0 || width != -1 && width != w) return 0;
                width = w;
            }
            return width;
        }
        foreach (var shift in graph.Instructions.ToArray())
        {
            if (shift is not { OpCode: OpCode.ShiftRightUnsigned, NativeArithmeticSize: 8, Operands: [LocalVariable shifted, LocalVariable input, Immediate { Value: >= 8 and <= 56 } amount] }
                || amount.Value % 8 != 0
                || !definitions.TryGetValue(shifted, out var shiftDefinition) || !ReferenceEquals(shiftDefinition, shift)
                || !TryResolveRegisterView(graph, definitions, shift, input, out var root, out var origin, out var offset, snapshot) || offset != 0
                || ProvenAggregateReturn(method, root, origin) is not { } type) continue;
            var start = (int)(amount.Value / 8);
            var width = Width(shifted, []);
            if (width == 0 || start + width > 8 || start + width > TypeSizes.UnboxedSize(type, 8)) continue;
            var fields = type.Fields.Where(f => !f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0).ToList();
            var holder = fields.Where(f => f.Offset == start).ToList();
            if (holder is not [var field] || field.BackingData == null
                || fields.Any(f => !ReferenceEquals(f, field) && f.Offset < start + width && f.Offset + TypeSizes.UnboxedSize(f.FieldType, 8) > start)
                || field.Visibility != FieldAttributes.Public && !TrivialConstructorRecovery.SameType(field.DeclaringType, method.DeclaringType)
                || (field.FieldType.IsEnumType ? field.FieldType.EnumUnderlyingType : field.FieldType) is not { } storage
                || storage.FullName is not ("System.Byte" or "System.SByte" or "System.UInt16" or "System.Int16" or "System.Char" or "System.Boolean"
                    or "System.Int32" or "System.UInt32")
                || TypeSizes.UnboxedSize(storage, 8) != width) continue;
            shift.OpCode = OpCode.NumericConvert;
            shift.SetOperands(shifted, method.AppContext.SystemTypes.SystemUInt64Type, storage, new FieldReference(field, root, start));
            shift.NativeArithmeticSize = 0;
            changed++;
        }
        return changed;
    }

    // a reference of `type` is a `wanted` without a cast: the same type, object, or a strict base class
    private static bool ReferenceAssignable(TypeAnalysisContext type, TypeAnalysisContext wanted)
    {
        if (wanted.FullName == "System.Object" || TrivialConstructorRecovery.SameType(type, wanted)) return true;
        if (type.IsInterface || wanted.IsInterface) return false;
        var current = type.BaseType;
        for (var depth = 0; current != null && depth < 32; depth++, current = current.BaseType)
            if (TrivialConstructorRecovery.SameType(current, wanted)) return true;
        return false;
    }

    // Trace native storage, not inferred managed spelling. Never retag a
    // producer or delete a conversion: other consumers retain their original
    // operations, and the existing SSA DCE removes only unused pure chains.
    internal static bool TryResolveRegisterView(ISILControlFlowGraph graph,
        Dictionary<LocalVariable, Instruction?> definitions, Instruction consumer,
        LocalVariable value, out LocalVariable root, out Instruction? origin, out int offset, GraphSnapshot? snapshot = null)
    {
        root = value; origin = null; offset = 0;
        var seen = new HashSet<LocalVariable>();
        // (BDSP 2026-12-02) the dominance proof (a whole-graph scan and dominator build per edge) after the cheap shape test,
        // and from a snapshot when the caller has one: the same answer, not quadratic on methods with thousands of compares
        bool Dominates(Instruction definition, Instruction use) => snapshot != null ? snapshot.DefinitionDominates(definition, use)
            : ForwardNullCheckRecovery.DefinitionDominates(graph, definition, use);
        while (seen.Add(root) && seen.Count <= 16
            && definitions.TryGetValue(root, out var definition) && definition != null)
        {
            // Check every def-use edge, including edges inside the chain.
            if (definition is { OpCode: OpCode.Call })
            {
                if (!Dominates(definition, consumer)) return false;
                origin = definition; return true;
            }
            LocalVariable? source = null;
            if (definition is { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0,
                    Operands: [LocalVariable, LocalVariable copied] }
                && (definition.NativeRegisterCopySize == 8 && RegisterPayload(root.Type) && RegisterPayload(copied.Type)
                    // Preserve existing whole-aggregate SSA copies. Scalar
                    // copies require a positive native eight-byte witness.
                    || definition.NativeRegisterCopySize == 0
                        && root.Type is { IsValueType: true } aggregate && !TypeSizes.IsScalarValueType(aggregate)
                        && TrivialConstructorRecovery.SameType(copied.Type, aggregate)))
                source = copied;
            else if (definition is { OpCode: OpCode.NumericConvert, NativeReadSize: 0, NativeWriteSize: 0,
                    NativeArithmeticSize: 8, Operands: [LocalVariable,
                        TypeAnalysisContext { FullName: "System.UInt64" },
                        TypeAnalysisContext { FullName: "System.UInt64" }, LocalVariable converted] }
                && root.Type?.FullName == "System.UInt64" && RegisterPayload(converted.Type))
                source = converted;
            else if (definition is { OpCode: OpCode.ShiftRightUnsigned, NativeReadSize: 0, NativeWriteSize: 0,
                    NativeArithmeticSize: 8, Operands: [LocalVariable, LocalVariable shifted, Immediate { Value: 32 }] }
                && offset == 0 && root.Type?.FullName == "System.UInt64"
                && shifted.Type?.FullName == "System.UInt64")
            { source = shifted; offset = 4; }
            if (source == null) return false;
            if (!Dominates(definition, consumer)) return false;
            consumer = definition;
            root = source;
        }
        return false; // Phi, cycles, duplicate definitions or depth exhaustion.
    }

    private static bool RegisterPayload(TypeAnalysisContext? type) => type != null
        && (type.FullName is "System.Int64" or "System.UInt64"
            || type.IsValueType && !TypeSizes.IsScalarValueType(type)
                && !type.IsGenericInstance && !type.HasAnyGenericParameters());

    internal static bool ProveReturnAliases(MethodAnalysisContext caller, MethodAnalysisContext target,
        IReadOnlyList<MethodAnalysisContext> aliases)
    {
        // ICF aliases do not establish managed method identity. This pass
        // changes no call target or argument: prove only that EVERY registered
        // entry has the identical concrete managed return type and X0 ABI.
        // Different return types/layouts, missing metadata or hidden buffers
        // remain ambiguous even when their first fields look similar.
        var resolver = caller.AppContext.InstructionSet.CallingConventionResolver;
        if (resolver == null || aliases.Count == 0 || !aliases.Any(a => ReferenceEquals(a, target))
            || target.UnderlyingPointer == 0 || target.ReturnType.Definition == null
            || target.ReturnType.HasAnyGenericParameters()) return false;
        // (BDSP fork 2026-12-02) a generic instance (Array.Find<PoffinData>) is registered at its code's address beside the
        // open definition (Find<T> returning !!0): the definition of a concrete alias proves nothing either way - skip it
        static MethodAnalysisContext Base(MethodAnalysisContext m) => m is ConcreteGenericMethodAnalysisContext c ? c.BaseMethodContext : m;
        var concrete = aliases.Where(alias => !(alias.ReturnType.HasAnyGenericParameters()
            && aliases.Any(other => !ReferenceEquals(other, alias) && ReferenceEquals(Base(other), Base(alias)) && !other.ReturnType.HasAnyGenericParameters()))).ToList();
        return concrete.All(alias => HasMetadata(alias) && !alias.IsVoid
            && alias.UnderlyingPointer == target.UnderlyingPointer
            && TrivialConstructorRecovery.SameType(alias.ReturnType, target.ReturnType)
            && !resolver.ReturnsViaHiddenBuffer(alias)
            && resolver.ReturnRegister(alias).Name == "X0");
    }

    // the struct's first instance field (lowest offset) as a direct field of the value (no nested lookup: a struct holding an
    // array reference beside packed bytes - PoffinData - has no usable layout probe)
    private static FieldReference? FirstField(TypeAnalysisContext type, LocalVariable root)
    {
        var fields = type.Fields.Where(f => !f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0).ToList();
        if (fields.Count == 0) return null;
        var first = fields.OrderBy(f => f.Offset).First();
        return fields.Count(f => f.Offset == first.Offset) == 1 ? new FieldReference(first, root, 0) : null;
    }

    // metadata behind a method: its own, or a generic instance's definition
    private static bool HasMetadata(MethodAnalysisContext method)
        => method.Definition != null || method is ConcreteGenericMethodAnalysisContext { BaseMethodContext.Definition: not null };

    internal static bool ProveField(FieldAnalysisContext field, MethodAnalysisContext caller, Instruction compare, int offset = 0)
    {
        var type = field.FieldType;
        if (type.IsEnumType) type = type.EnumUnderlyingType!;
        if (type == null || field.BackingData == null || field.IsStatic
            || offset is not (0 or 4) || field.Offset != offset
            || field.Attributes.HasFlag(FieldAttributes.Literal)
            || (field.Visibility != FieldAttributes.Public
                && !TrivialConstructorRecovery.SameType(field.DeclaringType, caller.DeclaringType))
            || type.FullName is not ("System.Int32" or "System.UInt32")) return false;
        // Relational operations must keep native signedness. Equality is the
        // same four-bit-byte comparison for either signed integral spelling.
        return compare.OpCode is OpCode.CheckEqual or OpCode.CheckNotEqual
            // modulo W arithmetic is the same bits for either signedness
            || compare.OpCode is OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.And or OpCode.Or or OpCode.Xor
            || (compare.UnsignedComparison ? type.FullName == "System.UInt32" : type.FullName == "System.Int32");
    }
}
