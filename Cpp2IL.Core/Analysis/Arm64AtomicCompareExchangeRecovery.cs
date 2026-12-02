using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Security.Cryptography;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// Original ARM64 acquire/release compare-exchange: return the observed old
// word, update only on equality, retry failed exclusive stores. Never lower
// this to a load/compare/store sequence or discard its memory ordering.
public static class Arm64AtomicCompareExchangeRecovery
{
    private static readonly byte[] Body = Convert.FromHexString(
        "e80300aa00fd5fc81f0002eb8100005401fd09c889ffff35c0035fd65f3f03d5c0035fd6");
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, Lazy<bool>> Profiles = new();

    // (BDSP fork) BDSP's IL2CPP emits the same 64-bit helper and a reference variant: the identical acquire/release loop
    // followed by the GC write barrier on the location (Diamond: 0x2423F0, 0x2423B4, bl 0x2AB52C -> b 0x2926E0).
    private static readonly byte[] BdspReferenceBody = Convert.FromHexString(
        "f30f1ef8fd7b01a9fd43009113fc5fc87f0202eb8100005401fc08c888ffff35020000145f3f03d554a40194fd7b41a9e00313aaf30742f8c0035fd6");

    private static readonly Dictionary<ulong, (byte[] Body, bool ReferenceOnly)> Original = new()
    {
        [0xACC538] = (Body, false), [0xACC55C] = (Body, false),
    };
    // (BDSP fork) found by their code in each binary (Diamond: 0x2423F0 / 0x2423B4; Shining Pearl links them elsewhere): the
    // 64-bit helper byte-for-byte; the reference variant with its one bl masked, and that bl must reach the same function the
    // il2cpp_codegen_write_barrier key function branches to first (the GC write barrier). The stored body is this binary's
    // own bytes, so HelperBytes still proves each call target exactly.
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, Dictionary<ulong, (byte[] Body, bool ReferenceOnly)>> BdspHelpers = new();

    private static Dictionary<ulong, (byte[] Body, bool ReferenceOnly)>? Helpers(ApplicationAnalysisContext app) =>
        Supports(app) ? Original : CheckedUnboxRecovery.SupportsBinaryAgnostic(app) && CheckedUnboxRecovery.IsBdsp(app)
            ? BdspHelpers.GetValue(app, FindBdspHelpers) : null;

    private static Dictionary<ulong, (byte[] Body, bool ReferenceOnly)> FindBdspHelpers(ApplicationAnalysisContext app)
    {
        var found = new Dictionary<ulong, (byte[] Body, bool ReferenceOnly)>();
        if (app.Binary is not LibCpp2IL.NintendoSwitch.NsoFile nso) return found;
        var (start, text) = nso.TextSegmentBytes();
        if (text.Length == 0) return found;
        static long Branch(byte[] code, int at, ulong pc)
        {
            var w = BitConverter.ToUInt32(code, at);
            if ((w & 0x7C000000) != 0x14000000) return -1;
            var imm = (long)(w & 0x3FFFFFF); if ((imm & 0x2000000) != 0) imm -= 0x4000000;
            return (long)pc + imm * 4;
        }
        // the write barrier: the first branch of the key function's thunk
        long barrier = -1;
        var keys = app.GetOrCreateKeyFunctionAddresses();
        var thunk = keys.il2cpp_codegen_write_barrier;
        if (thunk >= start && thunk < start + (ulong)text.Length)
            for (var k = 0; k < 8 && barrier < 0; k++)
                barrier = Branch(text, (int)(thunk - start) + 4 * k, thunk + (ulong)(4 * k));
        var blAt = -1;
        for (var k = 0; k < BdspReferenceBody.Length; k += 4)
            if ((BitConverter.ToUInt32(BdspReferenceBody, k) & 0xFC000000) == 0x94000000) { blAt = k; break; }
        for (var at = 0; at + BdspReferenceBody.Length <= text.Length; at += 4)
        {
            var pc = start + (ulong)at;
            if (text.AsSpan(at, Body.Length).SequenceEqual(Body)) { found[pc] = (Body, false); continue; }
            if (barrier < 0 || blAt < 0) continue;
            var same = true;
            for (var k = 0; k < BdspReferenceBody.Length && same; k++)
                if (k / 4 != blAt / 4 && text[at + k] != BdspReferenceBody[k]) same = false;
            if (!same || Branch(text, at + blAt, pc + (ulong)blAt) != barrier) continue;
            found[pc] = (text.AsSpan(at, BdspReferenceBody.Length).ToArray(), true);
        }
        if (Environment.GetEnvironmentVariable("CPP2IL_TRACE_CAS") == "1")
            Console.Error.WriteLine("CAS helpers: " + string.Join(", ", found.Select(f => $"{f.Key:X}{(f.Value.ReferenceOnly ? " (reference)" : "")}")));
        return found;
    }

    private static bool Supports(ApplicationAnalysisContext app) =>
        Profiles.GetValue(app, owner => new Lazy<bool>(() => CheckedUnboxRecovery.Supports(owner)
            && owner.Metadata.BaseStream is MemoryStream metadata
            && Convert.ToHexString(Cpp2IL.Core.Utils.ManagedSha256.HashData(metadata.ToArray())).Equals(
                "78e2ee2e6738511c08c9a0c0bdc1304c8d4f21740dc19958bb8b6690cfe3140e",
                StringComparison.OrdinalIgnoreCase))).Value;

    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not {} graph) return 0;
        if (Helpers(method.AppContext) is not { } helpers) return 0;
        var calls = graph.Instructions.Where(i => i is { OpCode: OpCode.Call, Operands: [Immediate target, ..] }
            && helpers.ContainsKey(target.UnsignedValue)).ToArray();
        if (calls.Length == 0) return 0;
        var count = 0;
        foreach (var call in calls)
        {
            var address = ((Immediate)call.Operands[0]).UnsignedValue;
            var (body, referenceOnly) = helpers[address];
            if (!HelperBytes(method.AppContext, address, body))
            {
                if (Environment.GetEnvironmentVariable("CPP2IL_TRACE_CAS") == "1")
                    Console.Error.WriteLine($"CAS {method.FullName}: helper bytes differ at {address:X}");
                continue;
            }
            if (TryRewrite(method, call, true, helpers, referenceOnly)) count++;
        }
        return count;
    }

    private static bool HelperBytes(ApplicationAnalysisContext app, ulong address, byte[] body)
    {
        var binary = app.Binary;
        // The Switch NSO's raw image is compressed: read the mapped text segment there.
        if (binary is LibCpp2IL.NintendoSwitch.NsoFile nso)
            return nso.ReadOnlyMappedData(address, body.Length) is { } mapped && mapped.AsSpan().SequenceEqual(body);
        return binary.TryMapVirtualAddressToRaw(address, out var offset)
            && offset >= 0 && offset <= binary.RawLength - body.Length
            && binary.GetRawBinaryContent().Slice((int)offset, body.Length).SequenceEqual(body);
    }

    internal static bool TryRewrite(MethodAnalysisContext method, Instruction call, bool originalHelperProven,
        Dictionary<ulong, (byte[] Body, bool ReferenceOnly)> helpers, bool referenceOnly)
    {
        var trace = Environment.GetEnvironmentVariable("CPP2IL_TRACE_CAS") == "1";
        bool Fail(int line) { if (trace) Console.Error.WriteLine($"CAS {method.FullName}: refused at {line}"); return false; }
        if (!originalHelperProven || !call.HasArm64DirectArgumentSnapshot || call.NativeVirtualDispatch
            || !helpers.ContainsKey(call.NativeDirectCallTarget)
            || call.Operands[1] is not LocalVariable result
            || method.ControlFlowGraph is not {} graph
            || graph.Instructions.Count(i => ReferenceEquals(i.Destination, result)) != 1) return Fail(1);
        var location = ResolveManagedLocation(method, call);
        if (location == null) return Fail(2);
        var element = location switch
        {
            LocalVariable { Type: ByRefTypeAnalysisContext byref } => byref.ElementType,
            AddressOf { Target: LocalVariable local } => local.Type,
            AddressOf { Target: FieldReference field } when field.Field.BackingData != null => field.Field.FieldType,
            _ => null,
        };
        if (element == null) return Fail(30);
        if (referenceOnly && !NullBypassRuntimeCastRecovery.ReferenceType(element)
            || element.HasAnyGenericParameters()
            || element is PointerTypeAnalysisContext or ByRefTypeAnalysisContext
            || element.FullName is not ("System.Int64" or "System.IntPtr")
                && !NullBypassRuntimeCastRecovery.ReferenceType(element)) return Fail(31);
        if (!Compatible(call.Operands[3], element)
                && !Arm64AtomicReferenceProof.Prove(method, call, call.Operands[3], element)) return Fail(32);
        if (!Compatible(call.Operands[4], element)
                && !Arm64AtomicReferenceProof.Prove(method, call, call.Operands[4], element)) return Fail(33);
        if (result.Type != null && !TrivialConstructorRecovery.SameType(result.Type, element)
                && !NullBypassRuntimeCastRecovery.ReferenceType(result.Type)) return Fail(34);
        var matches = new List<MethodAnalysisContext>();
        // Bind the actual corlib declaration, never an injected namesake or a
        // guessed native-address alias. Close generic T from managed storage.
        foreach (var owner in method.AppContext.SystemTypes.SystemObjectType.DeclaringAssembly.Types
            .Where(t => t.FullName == "System.Threading.Interlocked"))
        foreach (var candidate in owner.Methods.Where(m => m.Name == "CompareExchange"
            && m.Definition != null && m.IsStatic && m.Parameters.Count == 3))
        {
            MethodAnalysisContext target;
            if (element.IsValueType)
            {
                if (candidate.GenericParameters.Count != 0) continue;
                target = candidate;
            }
            else
            {
                if (candidate.GenericParameters.Count != 1) continue;
                target = new ConcreteGenericMethodAnalysisContext(candidate, [], [element]);
            }
            if (TrivialConstructorRecovery.SameType(target.ReturnType, element)
                && target.Parameters[0].ParameterType is ByRefTypeAnalysisContext first
                && TrivialConstructorRecovery.SameType(first.ElementType, element)
                && TrivialConstructorRecovery.SameType(target.Parameters[1].ParameterType, element)
                && TrivialConstructorRecovery.SameType(target.Parameters[2].ParameterType, element)) matches.Add(target);
        }
        if (matches.Count != 1) return Fail(4);
        var blocks = graph.Blocks.Where(b => b.Instructions.Contains(call)).ToArray();
        if (blocks.Length != 1) return false;
        var arguments = new[] { call.Operands[3], call.Operands[4] };
        for (var i = 0; i < arguments.Length; i++)
        {
            if (Compatible(arguments[i], element)) continue;
            // This view cannot newly throw: every incoming SSA path was
            // proved null/exactly T above. Keep the original native checks
            // and their exception transport; never narrow the producer shared
            // with other consumers or emit an unchecked ref variance cast.
            var name = "atomic_reference_" + method.Locals.Count;
            var view = new LocalVariable(name, new(null, name), element);
            method.Locals.Add(view);
            blocks[0].Instructions.Insert(blocks[0].Instructions.IndexOf(call),
                new(call.Index, OpCode.CastClass, view, element, arguments[i]));
            arguments[i] = view;
        }
        // Physical input slots are certified before SSA; trailing raw registers
        // are not helper inputs. Their producers/effects remain in the graph.
        call.SetOperands(matches[0], result, location, arguments[0], arguments[1]);
        result.Type = element;
        return true;
    }

    internal static IOperand? ResolveManagedLocation(MethodAnalysisContext method, Instruction call)
        => ResolveManagedAddress(method, call, call.Operands[2]);

    internal static IOperand? ResolveManagedAddress(MethodAnalysisContext method, Instruction consumer, IOperand original)
    {
        if (original is AddressOf or LocalVariable { Type: ByRefTypeAnalysisContext }) return original;
        if (original is not LocalVariable value || method.ControlFlowGraph is not {} graph) return null;
        var definitions = graph.Instructions.Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.Count() == 1 ? g.Single() : null);
        var seen = new HashSet<LocalVariable>();
        while (seen.Add(value) && seen.Count <= 8
            && definitions.TryGetValue(value, out var definition) && definition != null)
        {
            if (!ForwardNullCheckRecovery.DefinitionDominates(graph, definition, consumer)) return null;
            if (definition is { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0,
                    NativeRegisterCopySize: 8, Operands: [LocalVariable, LocalVariable copied] })
            { value = copied; consumer = definition; continue; }
            // (BDSP fork) a static field's address: klass->static_fields + offset (a static event's add/remove CAS loop,
            // Interlocked.CompareExchange(ref s_field, ...)). Exactly one 8-byte static field of the owner at that offset.
            if (definition is { OpCode: OpCode.Add, NativeReadSize: 0, NativeWriteSize: 0, NativeArithmeticSize: 8,
                    Operands: [LocalVariable, LocalVariable { Type: StaticFieldStorageTypeAnalysisContext { OwnerType: { } staticOwner } } storage,
                        Immediate { Value: >= 0 and <= int.MaxValue } staticDisplacement] })
            {
                if (staticOwner.HasAnyGenericParameters() || staticOwner.GenericParameters.Count > 0) return null;
                var staticMatches = staticOwner.Fields.Where(f => f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0
                    && f.BackingData?.FieldOffset == staticDisplacement.Value).ToList();
                if (staticMatches is not [var staticTarget]) return null;
                var staticSize = !staticTarget.FieldType.IsValueType ? 8 : TypeSizes.UnboxedSize(staticTarget.FieldType, 8);
                if (staticSize != 8 || staticTarget.Attributes.HasFlag(FieldAttributes.InitOnly)
                    || staticTarget.Visibility != FieldAttributes.Public && !Reachable(staticTarget, method)) return null;
                return new AddressOf(new FieldReference(staticTarget, storage, (int)staticDisplacement.Value));
            }
            if (definition is not { OpCode: OpCode.Add, NativeReadSize: 0, NativeWriteSize: 0,
                    NativeArithmeticSize: 8,
                    Operands: [LocalVariable, LocalVariable receiver, Immediate { Value: >= 16 and <= int.MaxValue } displacement] }
                || displacement.Value % 8 != 0
                || receiver.Type is not { IsValueType: false, Definition: not null } owner
                || owner.IsInterface || owner.HasAnyGenericParameters()
                || !NullBypassRuntimeCastRecovery.ReferenceType(owner)) return null;
            var offset = (int)displacement.Value;
            var matches = new List<FieldAnalysisContext>();
            var hierarchy = new HashSet<TypeAnalysisContext>();
            for (var type = owner; type != null; type = type.BaseType)
            {
                if (!hierarchy.Add(type) || hierarchy.Count > 32 || type.HasAnyGenericParameters()) return null;
                foreach (var field in type.Fields.Where(f => !f.IsStatic))
                {
                    if (field.BackingData == null || field.Offset != field.DefaultOffset || field.Offset < 0
                        || field.Attributes != field.DefaultAttributes
                        || !TrivialConstructorRecovery.SameType(field.FieldType, field.DefaultFieldType)) return null;
                    if (field.Offset >= offset + 8L) continue;
                    var size = !field.FieldType.IsValueType ? 8 : TypeSizes.UnboxedSize(field.FieldType, 8);
                    if (size <= 0) return null;
                    if (field.Offset + size <= offset) continue;
                    // Reject explicit-layout overlap, interior slots, partial
                    // fields and another field intersecting these eight bytes.
                    if (field.Offset != offset || size != 8) return null;
                    matches.Add(field);
                }
            }
            if (matches.Count != 1) return null;
            var target = matches[0];
            if (target.Attributes.HasFlag(FieldAttributes.InitOnly)
                || target.Attributes.HasFlag(FieldAttributes.Literal)
                || target.Visibility != FieldAttributes.Public && !Reachable(target, method)) return null;
            return new AddressOf(new FieldReference(target, receiver, offset));
        }
        return null;
    }

    // (gap-calls r5) a non-public field the method may reach: its own type's, or (an inlined event accessor of another class of the
    // same assembly: AIStateBase.AddAction's `action.OnFinish += ...` CAS loop on ActionModel's backing field) one of the same
    // assembly - the harness's graft makes the game assembly's non-public members internal
    private static bool Reachable(FieldAnalysisContext field, MethodAnalysisContext method)
        => TrivialConstructorRecovery.SameType(field.DeclaringType, method.DeclaringType)
           || field.DeclaringType?.DeclaringAssembly is { } fieldAssembly && ReferenceEquals(fieldAssembly, method.DeclaringType?.DeclaringAssembly);

    private static bool Compatible(IOperand value, TypeAnalysisContext type) => value switch
    {
        LocalVariable local => TrivialConstructorRecovery.SameType(local.Type, type),
        Immediate { Value: 0 } => !type.IsValueType,
        _ => false,
    };
}
