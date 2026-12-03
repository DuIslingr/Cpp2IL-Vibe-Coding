using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-dispatch r3b) Shared generic code calls the methods of its generic context through the RGCTX: the method's own MethodInfo
// (its hidden last argument) -> klass (+0x18) -> rgctx_data (+0xC0), or MethodInfo -> rgctx_data (+0x30) for a generic method,
// -> entry k (a MethodInfo) -> methodPointer (+0) -> blr. The late passes resolve such calls once the chain is typed, but the
// ABI passes that run before typing (a struct returned through the X8 buffer: List<T>.GetEnumerator in a foreach) only know
// direct calls. This pass follows the chain structurally on the raw registers right after the stack analysis and, when the
// entry is a method whose shared (reference-type) instance has one native body, turns the indirect call into the direct call
// `bl` of that body would have been - then every direct-call pass applies and the MethodInfo argument picks the instance.
public static class RgctxCallTargetRecovery
{
    private abstract record Value;
    private sealed record OwnMethodInfo : Value;
    private sealed record OwnClass : Value;
    private sealed record ClassRgctx : Value;
    private sealed record MethodRgctx : Value;
    private sealed record Entry(bool OfMethod, int Index) : Value;
    private sealed record EntryPointer(Entry Entry) : Value;

    public static bool Run(MethodAnalysisContext method)
    {
        var app = method.AppContext;
        if (app.InstructionSet is not NewArmV8InstructionSet || app.Binary.PointerSizeBytes != 8
            || method is ConcreteGenericMethodAnalysisContext || method.ControlFlowGraph is not { } graph) return false;
        var layout = RuntimeMetadataLayout.For(method);
        if (!layout.IsVerified64) return false;
        var classGeneric = method.DeclaringType?.GenericParameters.Count > 0;
        var methodGeneric = method.GenericParameters.Count > 0;
        if (!classGeneric && !methodGeneric) return false;
        if (MethodInfoRegister(method) is not { } infoRegister) return false;
        if (!graph.Instructions.Any(i => i.OpCode == OpCode.IndirectCall)) return false;

        // forward dataflow of the chain values held in X registers (meet: the same value on every way in)
        var entryState = new Dictionary<string, Value> { [infoRegister] = new OwnMethodInfo() };
        var inStates = new Dictionary<Block, Dictionary<string, Value>?>();
        var outStates = new Dictionary<Block, Dictionary<string, Value>>();
        var order = graph.Blocks.ToList();
        for (var pass = 0; pass < 32; pass++)
        {
            var changed = false;
            foreach (var block in order)
            {
                Dictionary<string, Value> state;
                if (block == graph.EntryBlock) state = new(entryState);
                else
                {
                    var known = block.Predecessors.Where(outStates.ContainsKey).Select(p => outStates[p]).ToList();
                    if (known.Count == 0) continue;
                    state = new(known[0].Where(kv => known.All(k => k.TryGetValue(kv.Key, out var v) && v == kv.Value)));
                }
                var output = Transfer(block, state, layout, null);
                if (!outStates.TryGetValue(block, out var previous) || !Same(previous, output))
                {
                    outStates[block] = output;
                    changed = true;
                }
                inStates[block] = state;
            }
            if (!changed) break;
        }

        var any = false;
        foreach (var block in order)
            if (inStates.TryGetValue(block, out var state) && state != null)
                Transfer(block, new(state), layout, (call, pointer) => any |= Rewrite(method, call, pointer));
        return any;
    }

    private static bool Same(Dictionary<string, Value> a, Dictionary<string, Value> b)
        => a.Count == b.Count && a.All(kv => b.TryGetValue(kv.Key, out var v) && v == kv.Value);

    private static Dictionary<string, Value> Transfer(Block block, Dictionary<string, Value> state, RuntimeMetadataLayout layout,
        System.Action<Instruction, EntryPointer>? onCall)
    {
        foreach (var instruction in block.Instructions)
        {
            if (instruction.OpCode == OpCode.IndirectCall && onCall != null && instruction.Operands.Count == 18
                && instruction.Operands[0] is Register { Name: var target } && state.TryGetValue(target, out var pointer)
                && pointer is EntryPointer entryPointer)
                onCall(instruction, entryPointer);
            if (instruction.OpCode is OpCode.Call or OpCode.CallVoid or OpCode.IndirectCall or OpCode.IndirectJump)
            {
                // AAPCS64: X0-X18 do not survive a call
                foreach (var key in state.Keys.Where(k => !CalleeSaved(k)).ToList()) state.Remove(key);
                continue;
            }
            Value? produced = null;
            if (instruction is { OpCode: OpCode.Move, Operands: [Register, var source] })
            {
                if (source is Register { Name: var copied } && state.TryGetValue(copied, out var value)) produced = value;
                else if (source is MemoryOperand { Base: Register { Name: var baseName }, Index: null, Scale: 0, Addend: var addend }
                         && state.TryGetValue(baseName, out var baseValue) && instruction.NativeReadSize is 0 or 8)
                    produced = (baseValue, addend) switch
                    {
                        (OwnMethodInfo, var a) when a == layout.MethodClass => new OwnClass(),
                        (OwnMethodInfo, var a) when a == layout.MethodRgctx => new MethodRgctx(),
                        (OwnClass, var a) when a == layout.ClassRgctx => new ClassRgctx(),
                        (ClassRgctx, var a) when a >= 0 && a % 8 == 0 => new Entry(false, (int)(a / 8)),
                        (MethodRgctx, var a) when a >= 0 && a % 8 == 0 => new Entry(true, (int)(a / 8)),
                        (Entry entry, 0) => new EntryPointer(entry),
                        _ => null,
                    };
            }
            if (instruction.Destination is Register { Name: var written })
            {
                if (produced != null) state[written] = produced;
                else state.Remove(written);
            }
            if (instruction.ImplicitDefinition is { Name: var implicitName }) state.Remove(implicitName);
        }
        return state;
    }

    private static bool CalleeSaved(string register)
        => register.Length >= 3 && register[0] == 'X' && int.TryParse(register[1..], out var n) && n is >= 19 and <= 28;

    // the X register of the hidden MethodInfo argument: after this and every parameter, all in X registers
    private static string? MethodInfoRegister(MethodAnalysisContext method)
    {
        var integer = method.IsStatic ? 0 : 1;
        foreach (var parameter in method.Parameters)
        {
            var type = parameter.ParameterType;
            if (BaseCallingConventionResolver.IsFloatingPoint(type) || Arm64HfaLayout.Fields(type) != null) continue;
            if (type.IsValueType && !type.IsEnumType && !TypeSizes.IsScalarValueType(type)
                && type is not GenericParameterTypeAnalysisContext) return null;   // structs: not modelled here
            integer++;
        }
        return integer <= 7 ? "X" + integer : null;
    }

    private static bool Rewrite(MethodAnalysisContext method, Instruction call, EntryPointer pointer)
    {
        var resolved = pointer.Entry.OfMethod
            ? RgctxResolver.ResolveMethodEntryFor(method, pointer.Entry.Index)
            : RgctxResolver.ResolveTypeEntryFor(method.DeclaringType!, pointer.Entry.Index);
        if (resolved is not RuntimeMethodInfoAnalysisContext { RepresentedMethod: { } target }) return false;
        if (SharedBody(method, target) is not var (address, instance)) return false;
        // only what the late MethodInfo passes cannot do: a struct result in the caller's X8 buffer (they resolve the rest). The
        // size from a registered instance at that body (the open T inflation has no layout; a reference T is a pointer)
        if (method.AppContext.InstructionSet.CallingConventionResolver?.ReturnsViaHiddenBuffer(instance) != true) return false;
        call.OpCode = OpCode.Call;
        call.SetOperand(0, new Immediate((long)address));
        call.NativeDirectCallTarget = address;
        call.MarkArm64DirectArgumentSnapshot();
        return true;
    }

    // the one native body of the target's instances whose arguments agree with it: an argument that is a generic parameter of
    // the caller shared as a reference type matches any reference type there, any other argument must be the same type
    private static (ulong Address, MethodAnalysisContext Instance)? SharedBody(MethodAnalysisContext caller, MethodAnalysisContext target)
    {
        if (target is not ConcreteGenericMethodAnalysisContext concrete)
            return target.UnderlyingPointer is var direct and not 0 && target.GenericParameters.Count == 0
                   && target.DeclaringType?.GenericParameters.Count is null or 0 ? (direct, target) : null;
        var addresses = new HashSet<ulong>();
        MethodAnalysisContext? representative = null;
        foreach (var candidate in caller.AppContext.ConcreteGenericMethodsByRef.Values)
        {
            if (!ReferenceEquals(candidate.BaseMethodContext, concrete.BaseMethodContext) || candidate.UnderlyingPointer == 0
                || candidate.TypeGenericParameters.Count != concrete.TypeGenericParameters.Count
                || candidate.MethodGenericParameters.Count != concrete.MethodGenericParameters.Count) continue;
            if (!Agree(caller, concrete.TypeGenericParameters, candidate.TypeGenericParameters)
                || !Agree(caller, concrete.MethodGenericParameters, candidate.MethodGenericParameters)) continue;
            addresses.Add(candidate.UnderlyingPointer);
            representative ??= candidate;
        }
        return addresses.Count == 1 ? (addresses.First(), representative!) : null;
    }

    private static bool Agree(MethodAnalysisContext caller, IReadOnlyList<TypeAnalysisContext> wanted, IReadOnlyList<TypeAnalysisContext> actual)
    {
        for (var i = 0; i < wanted.Count; i++)
        {
            if (wanted[i] is GenericParameterTypeAnalysisContext parameter)
            {
                if (!SharedGenericContext.IsReferenceShared(caller, parameter) || actual[i].IsValueType
                    || actual[i] is GenericParameterTypeAnalysisContext) return false;
            }
            else if (wanted[i].HasAnyGenericParameters() || !TrivialConstructorRecovery.SameType(wanted[i], actual[i])) return false;
        }
        return true;
    }
}
