using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// (BDSP gap-classmeta round 4) Link-time optimisation drops the setup of an argument its callee never reads: `Initialize() =>
/// ChangeCategory(nowCategory)` is a lone `b ChangeCategory` with w1 untouched. The recovered call then passes the register's
/// never-written entry value (graft diffscan "unassigned": a local nothing stores). When the argument's register is natively
/// dead in the callee - on every path from its entry the register is written (or the callee returns) before anything reads it -
/// the value cannot matter (the caller's own hidden MethodInfo register, x1 of a lone tail call, is such a value too), and the argument is the parameter type's default (0 / null / default(T)). Anything the walk cannot
/// classify (a call, an indirect branch, a jump into another method, an unknown instruction form) counts as a read.
/// </summary>
public static class DeadArgumentDefaulting
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary is not LibCpp2IL.NintendoSwitch.NsoFile nso
            || method.AppContext.InstructionSet is not InstructionSets.NewArmV8InstructionSet
            || method.AppContext.InstructionSet.CallingConventionResolver is not { } resolver) return 0;
        var written = new HashSet<LocalVariable>(graph.Instructions.Select(i => i.Destination).OfType<LocalVariable>());
        var parameters = new HashSet<LocalVariable>(method.ParameterLocals);
        var count = 0;
        foreach (var call in graph.Instructions)
        {
            if (call is not { OpCode: OpCode.Call or OpCode.CallVoid } || call.Operands.Count == 0 || call.Operands[0] is not MethodAnalysisContext target
                || target.UnderlyingPointer == 0 || target.GenericParameters.Count > 0 || target.DeclaringType?.GenericParameters.Count > 0) continue;
            var first = call.OpCode == OpCode.Call ? (target.IsStatic ? 2 : 3) : (target.IsStatic ? 1 : 2);
            if (call.Operands.Count < first + target.Parameters.Count) continue;
            // the managed parameter -> register map of the callee (plain registers only)
            IOperand[] abi;
            try { abi = resolver.ResolveForManaged(target); } catch (Exception) { continue; }
            var receiver = target.IsStatic ? 0 : 1;
            // (2026-12-04 gap-boot) the receiver of a non-virtual instance call whose callee never reads X0 (`this` unused: clang
            // passes whatever x0 holds - FieldConnector.<PrepareOperation>d__17.MoveNext called ZenmetuProc with x0 = PlayerWork's
            // class handle from the class-init check, "stores O into a I local"): when it is a class handle or of another kind
            // than a reference, null (a `call` never dereferences it; the callee does not either)
            if (!target.IsStatic && target.DeclaringType is { IsValueType: false } && !target.IsVirtual && abi.Length > 0
                && abi[0] is Register { Name: var receiverRegister }
                && call.Operands[first - 1] is var receiverOperand
                && (receiverOperand is TypeAnalysisContext or LocalVariable { Type: RuntimeClassTypeAnalysisContext or RuntimeMethodInfoAnalysisContext }
                    || receiverOperand is LocalVariable { Type: { } receiverType } && (receiverType.IsValueType || receiverType is PointerTypeAnalysisContext or ByRefTypeAnalysisContext)
                    || receiverOperand is LocalVariable receiverHandle && ConstantSlotLoads(graph, receiverHandle))
                && DeadOnEntry(nso, method.AppContext, target.UnderlyingPointer, receiverRegister))
            {
                call.SetOperand(first - 1, new Immediate(0));
                count++;
            }
            for (var p = 0; p < target.Parameters.Count; p++)
            {
                var type = target.Parameters[p].ParameterType;
                // (round 4) a class-init's type handle still in the argument register (`ldr x0, [klass]; ... bl class_init` then the
                // call without setting x0): an Il2CppClass is never a managed argument of a managed parameter type - default when the
                // callee never reads it, else the call is refused (EncountTools.OnPostBattle passed typeof(EncountTools) as bsp)
                if (call.Operands[first + p] is TypeAnalysisContext or LocalVariable { Type: RuntimeClassTypeAnalysisContext or RuntimeMethodInfoAnalysisContext }
                    && type.FullName is not ("System.IntPtr" or "System.UIntPtr" or "System.Type" or "System.Object" or "System.Reflection.MemberInfo"
                        or "System.Reflection.IReflect" or "System.Reflection.ICustomAttributeProvider" or "System.Runtime.InteropServices._MemberInfo"
                        or "System.Runtime.InteropServices._Type" or "System.Reflection.TypeInfo")
                    && !type.FullName.StartsWith("System.Runtime", System.StringComparison.Ordinal)
                    // only where a class handle can never be the value: a managed class/interface/array, an enum or a number
                    && (type is ByRefTypeAnalysisContext { ElementType.IsValueType: false } || !type.IsValueType && type is not ByRefTypeAnalysisContext
                        || type.IsEnumType || TypeSizes.IsScalarValueType(type) && type.FullName is not ("System.Int64" or "System.UInt64"))
                    && type is not PointerTypeAnalysisContext
                    && abi.Length > receiver + p && abi[receiver + p] is Register { Name: var handleRegister })
                {
                    if (DeadInEveryImplementation(nso, method.AppContext, target, handleRegister)
                        && (type is ByRefTypeAnalysisContext || !type.IsValueType || type.IsEnumType || TypeSizes.IsScalarValueType(type)))
                    {
                        if (type is ByRefTypeAnalysisContext { ElementType: { } handleElement })
                        {
                            var handleName = "dead_ref_arg_" + method.Locals.Count;
                            var handleLocal = new LocalVariable(handleName, new Register(null, handleName), handleElement);
                            method.Locals.Add(handleLocal);
                            call.SetOperand(first + p, new AddressOf(handleLocal));
                        }
                        else call.SetOperand(first + p, new Immediate(0));
                    }
                    else if (call.Operands[first + p] is TypeAnalysisContext) continue;   // a typeof() the callee reads: left as it was
                    else
                    {
                        call.OpCode = OpCode.NotImplemented;
                        call.SetOperands(new StringLiteral($"Class metadata handle passed as argument {p} ({type.Name}) of {target.Name}"));
                        count++;
                        break;
                    }
                    count++;
                    continue;
                }
                if (call.Operands[first + p] is not LocalVariable stale || abi.Length <= receiver + p
                    || abi[receiver + p] is not Register { Name: var registerName }) continue;
                // (gap-verify r4) the argument register's value was set before ANOTHER call on the way here (x1..x7 are caller-saved:
                // natively it holds whatever that call left - BattleStr.makeStringWaza passed the boxed waza, x1 of String.Format, as
                // register_PokeNickname's msgFile). Only a callee that never reads it makes that code sound: then the default; else
                // left as it is and reported (CPP2IL_STALE_REPORT=1)
                if (registerName is "X1" or "X2" or "X3" or "X4" or "X5" or "X6" or "X7" && !stale.IsThis && !parameters.Contains(stale)
                    // the value still in a caller-saved register of its own (not a callee-saved copy propagated into the call)
                    && stale.Register.Name is { Length: >= 2 } own && own[0] == 'X' && int.TryParse(own.AsSpan(1), out var ownNumber) && ownNumber is >= 0 and <= 18
                    && CrossesCall(graph, call, stale)
                    && !(type is GenericParameterTypeAnalysisContext || type.HasAnyGenericParameters()))
                {
                    if (DeadInEveryImplementation(nso, method.AppContext, target, registerName))
                    {
                        if (type is ByRefTypeAnalysisContext { ElementType: { } crossedElement })
                        {
                            if (crossedElement is GenericParameterTypeAnalysisContext || crossedElement.HasAnyGenericParameters()) continue;
                            var crossedName = "dead_ref_arg_" + method.Locals.Count;
                            var crossedLocal = new LocalVariable(crossedName, new Register(null, crossedName), crossedElement);
                            method.Locals.Add(crossedLocal);
                            call.SetOperand(first + p, new AddressOf(crossedLocal));
                        }
                        else if (!type.IsValueType || type.IsEnumType || TypeSizes.IsScalarValueType(type)) call.SetOperand(first + p, new Immediate(0));
                        else continue;
                        count++;
                        continue;
                    }
                    if (System.Environment.GetEnvironmentVariable("CPP2IL_STALE_REPORT") == "1")
                        System.Console.Error.WriteLine($"STALE-ACROSS-CALL {method.DeclaringType?.FullName}::{method.Name} {method.UnderlyingPointer:X} arg {p} {registerName} of {target.DeclaringType?.Name}.{target.Name} at {call.NativeAddress:X}");
                }
                // (gap-rejects r9) an unset register, or a leftover of another kind than the parameter (check_current_waza_hinsi(handle,
                // (int)args[0]) with W1 still holding `args`; CreateClientObject(input, server, ..) with X1 holding an enum): invalid IL
                // as it stands, and as dead as an unset one when the callee never reads the register (the same DeadOnEntry proof below)
                var unset = !written.Contains(stale) && !(parameters.Contains(stale) && !stale.IsMethodInfo) && !stale.IsThis;
                // (gap-boot r3) a `ref` argument whose register may still hold a zero on this call (a register web seeded with 0 and
                // carried round a loop; BTL_SERVER.updateSeq calls the seq_*_SWITCH steps without setting x1, which holds 0 on the
                // first pass and &m_seqStep after another step: "stores O into a M local"): a ref is never null, so the value is a
                // leftover - dead when the callee never reads the register (the same proof)
                var mayBeNullRef = type is ByRefTypeAnalysisContext && MayHoldZero(graph, stale);
                // (gap-verify r4) a register web whose values through phis and copies include one of another kind than the parameter
                // (BattleStr.registerWords: x3 holds `args` (int[]) at the loop entry and byte arguments of other calls later; the
                // stale w3 of register_TrainerTypeAndTrainerName is that loop phi - "stores O into a I4 local"): a leftover, as dead
                // as an unset one when the callee never reads the register (the same proof)
                var mixedWeb = !unset && !mayBeNullRef && Kind(type) is { } wantedKind && WebHoldsOtherKind(graph, stale, wantedKind);
                if (!unset && !mayBeNullRef && !mixedWeb && !(Kind(stale.Type) is { } held && Kind(type) is { } wanted && held != wanted)) continue;
                if (type is GenericParameterTypeAnalysisContext || type.HasAnyGenericParameters()) continue;
                IOperand? value;
                if (type is ByRefTypeAnalysisContext { ElementType: { } element })
                {
                    // a dead `ref` argument (Execute(result, ref desc) reached by a lone tail b): a fresh local of its element type
                    if (element is GenericParameterTypeAnalysisContext || element.HasAnyGenericParameters()) continue;
                    var name = "dead_ref_arg_" + method.Locals.Count;
                    var local = new LocalVariable(name, new Register(null, name), element);
                    value = new AddressOf(local);
                    if (!DeadInEveryImplementation(nso, method.AppContext, target, registerName)) continue;
                    method.Locals.Add(local);
                    call.SetOperand(first + p, value);
                    count++;
                    continue;
                }
                value = !type.IsValueType || type.IsEnumType || TypeSizes.IsScalarValueType(type) ? new Immediate(0)
                    : null;
                if (value == null || !DeadInEveryImplementation(nso, method.AppContext, target, registerName)) continue;
                call.SetOperand(first + p, value);
                count++;
            }
        }
        return count;
    }

    // 'O' reference, 'I' integer-like (enum, bool, char, native int), 'F' float, 'P' managed/unmanaged pointer; null for anything
    // else (structs, generic parameters, unknown)
    // (2026-12-04 gap-boot) every value the local can hold is a load of a constant address (a GOT slot: a class handle, `ldr x0,
    // [x23]` with x23 = the slot's address), through phis and copies; never a parameter, `this` or a field of an object
    private static bool ConstantSlotLoads(ISILControlFlowGraph graph, LocalVariable local)
    {
        var definitions = new Dictionary<LocalVariable, List<Instruction>>();
        foreach (var i in graph.Instructions)
            if (i.Destination is LocalVariable d) (definitions.TryGetValue(d, out var l) ? l : definitions[d] = []).Add(i);
        var seen = new HashSet<LocalVariable>();
        var pending = new Stack<LocalVariable>(); pending.Push(local);
        while (pending.TryPop(out var current))
        {
            if (!seen.Add(current)) continue;
            if (seen.Count > 32 || current.IsThis || current.ParameterIndex >= 0 || !definitions.TryGetValue(current, out var defs)) return false;
            foreach (var def in defs)
                switch (def)
                {
                    case { OpCode: OpCode.Phi }:
                        foreach (var input in def.Operands.Skip(1)) if (input is LocalVariable li) pending.Push(li); else return false;
                        break;
                    case { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] }: pending.Push(copied); break;
                    case { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: null, Index: null }] }: break;
                    case { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: LocalVariable slot, Index: null, Addend: 0 }] }
                        when definitions.TryGetValue(slot, out var slotDefs) && slotDefs is [{ OpCode: OpCode.Move, Operands: [_, Immediate or MemoryOperand { Base: null, Index: null }] }]:
                        break;
                    case { OpCode: OpCode.Move, Operands: [_, TypeAnalysisContext] }: break;
                    default: return false;
                }
        }
        return true;
    }

    // (gap-verify r4) some local reaching `local` through phis and plain copies (not itself) has a known kind other than `wanted`
    private static bool WebHoldsOtherKind(ISILControlFlowGraph graph, LocalVariable local, char wanted)
    {
        var definitions = new Dictionary<LocalVariable, List<Instruction>>();
        foreach (var i in graph.Instructions)
            if (i.Destination is LocalVariable d) (definitions.TryGetValue(d, out var l) ? l : definitions[d] = []).Add(i);
        var seen = new HashSet<LocalVariable>();
        var pending = new Stack<LocalVariable>(); pending.Push(local);
        while (pending.TryPop(out var current))
        {
            if (!seen.Add(current) || seen.Count > 64) continue;
            if (!ReferenceEquals(current, local) && Kind(current.Type) is { } held && held != wanted) return true;
            if (!definitions.TryGetValue(current, out var defs)) continue;
            foreach (var def in defs)
                switch (def)
                {
                    case { OpCode: OpCode.Phi }:
                        foreach (var input in def.Operands.Skip(1)) if (input is LocalVariable li) pending.Push(li);
                        break;
                    case { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] }: pending.Push(copied); break;
                    // a MethodInfo / class handle left in the register (BattleSequenceSystem.CommandCallback: x2 = param at entry, a
                    // MethodInfo on the loop's back edge, then the viewSystem argument of PreloadCameraAnimationTrainer)
                    case { OpCode: OpCode.Move, Operands: [_, RuntimeMethodInfoAnalysisContext or TypeAnalysisContext] } when wanted != 'P': return true;
                }
        }
        return false;
    }

    // (gap-verify r4) the value of `local` reaching `call` was written before another call: back from the call through its block
    // (and single predecessors) a call comes before the local's definition. Phi-defined or unknown: false
    private static bool CrossesCall(ISILControlFlowGraph graph, Instruction call, LocalVariable local)
    {
        var block = graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(call));
        if (block == null) return false;
        var at = block.Instructions.IndexOf(call);
        var crossed = false;
        for (var depth = 0; depth < 64; depth++)
        {
            for (var k = at - 1; k >= 0; k--)
            {
                var i = block.Instructions[k];
                if (ReferenceEquals(i.Destination, local)) return crossed && i.OpCode != OpCode.Phi;
                if (i.IsCall || i.OpCode == OpCode.IndirectCall) crossed = true;
            }
            if (block.Predecessors is not [var single] || single == graph.EntryBlock) return false;
            block = single;
            at = block.Instructions.Count;
        }
        return false;
    }

    // (gap-boot r3) some definition reaching the local through phis and copies is the constant 0
    private static bool MayHoldZero(ISILControlFlowGraph graph, LocalVariable local)
    {
        var seen = new HashSet<LocalVariable>();
        var pending = new Stack<LocalVariable>(); pending.Push(local);
        while (pending.TryPop(out var current))
        {
            if (!seen.Add(current) || seen.Count > 64) continue;
            foreach (var def in graph.Instructions)
            {
                if (!ReferenceEquals(def.Destination, current)) continue;
                switch (def)
                {
                    case { OpCode: OpCode.Phi }:
                        foreach (var input in def.Operands.Skip(1))
                            if (input is LocalVariable li) pending.Push(li);
                            else if (input is Immediate { Value: 0 }) return true;
                        break;
                    case { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] }: pending.Push(copied); break;
                    case { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 }] }: return true;
                }
            }
        }
        return false;
    }

    private static char? Kind(TypeAnalysisContext? type)
    {
        if (type == null || type is GenericParameterTypeAnalysisContext) return null;
        if (type is ByRefTypeAnalysisContext or PointerTypeAnalysisContext) return 'P';
        if (!type.IsValueType) return 'O';
        if (type.IsEnumType) return 'I';
        return type.FullName switch
        {
            "System.Boolean" or "System.Char" or "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16" or "System.Int32"
                or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr" => 'I',
            "System.Single" or "System.Double" => 'F',
            _ => null
        };
    }

    // register "X1"/"V0": its bank and number
    private static (bool Float, int Number)? Parse(string name)
        => name.Length >= 2 && name[0] is 'X' or 'V' && int.TryParse(name.AsSpan(1), out var n) && n is >= 0 and <= 7 ? (name[0] == 'V', n) : null;

    private static (bool Float, int Number)? Classify(Arm64Register register)
    {
        var name = register.ToString();
        if (name.Length < 2 || !int.TryParse(name.AsSpan(1), out var n)) return null;
        return name[0] switch
        {
            'X' or 'W' => (false, n),
            'V' or 'Q' or 'D' or 'S' or 'H' or 'B' => (true, n),
            _ => null,
        };
    }

    // (gap-boot r2) the case targets of a recognised jump table whose BR is at `branch`, recognised the way the lifter does on the
    // whole function from `entry` to the next method's start (cached per function); null when its tables are not a closed set
    private static readonly System.Collections.Concurrent.ConcurrentDictionary<ulong, IReadOnlyList<InstructionSets.Arm64JumpTableRecovery.Table>> FunctionTables = new();
    // (gen-mem) keyed by the address in one binary: emptied when a run ends (the next run may be another game)
    internal static void ResetRunState() => FunctionTables.Clear();
    private static ulong[]? JumpTableTargets(LibCpp2IL.NintendoSwitch.NsoFile nso, ApplicationAnalysisContext app, ulong entry, ulong branch)
    {
        var tables = FunctionTables.GetOrAdd(entry, _ =>
        {
            var body = new List<Arm64Instruction>();
            for (var at = entry; body.Count < 16384; at += 4)
            {
                if (at != entry && app.MethodsByAddress.ContainsKey(at)) break;
                if (nso.ReadOnlyMappedData(at, 4) is not { } bytes) break;
                try { body.Add(Disassembler.Disassemble(bytes, at, new Disassembler.Options(true, true, false)).Single()); }
                catch (Exception) { return []; }
            }
            return InstructionSets.Arm64JumpTableRecovery.RecognizeAll(body, (address, length) => nso.ReadOnlyMappedData(address, length));
        });
        return tables.Count == 0 ? null : tables.FirstOrDefault(t => t.Targets.Length > 0 && TableBranch(t, entry) == branch)?.Targets;
    }
    private static ulong TableBranch(InstructionSets.Arm64JumpTableRecovery.Table table, ulong entry) => entry + (ulong)(4 * table.BranchIndex);

    // On every native path from `entry` the register is written before it is read (or the function returns)
    // (gap-classmeta r6) per (function, register): the proofs of direct callees, reused across call sites
    private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<ApplicationAnalysisContext, System.Collections.Concurrent.ConcurrentDictionary<(ulong, string), bool>> Proofs = new();

    // (gap-battleui r2) a callvirt of an overridable method runs the receiver's override: the argument is dead only when it is dead
    // on entry to EVERY implementation of the slot in the classes deriving from the declaring one (BattleViewBase.CMD_TokWin_*
    // are empty virtuals that never read the position; BattleViewSystem's overrides do - BTL_CLIENT.scProc_ACTOP_SwapTokusei
    // passed 0 for pos1 / pos2)
    // (gen-mem) per method, weakly: a strong static keyed by the context kept the whole model alive after a run
    private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<MethodAnalysisContext, System.Collections.Concurrent.ConcurrentDictionary<string, bool>> EveryImplementation = new();
    private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<ApplicationAnalysisContext, Dictionary<TypeAnalysisContext, List<TypeAnalysisContext>>> Derived = new();

    internal static bool DeadInEveryImplementation(LibCpp2IL.NintendoSwitch.NsoFile nso, ApplicationAnalysisContext app, MethodAnalysisContext target, string registerName)
    {
        // an interface method or a delegate's Invoke runs code the call site cannot name: never proven dead here
        if (target.DeclaringType is { } owner && (owner.IsInterface || owner.IsDelegate)) return false;
        if (!target.IsVirtual || (target.Attributes & System.Reflection.MethodAttributes.Final) != 0
            || target.DeclaringType is not { } declaring || (declaring.Attributes & System.Reflection.TypeAttributes.Sealed) != 0
            || target.Definition is not { } definition)
            return DeadOnEntry(nso, app, target.UnderlyingPointer, registerName);
        return EveryImplementation.GetValue(target, _ => new()).GetOrAdd(registerName, _ =>
        {
            if (!DeadOnEntry(nso, app, target.UnderlyingPointer, registerName)) return false;
            var open = (declaring as GenericInstanceTypeAnalysisContext)?.GenericType ?? declaring;
            var subclasses = Derived.GetValue(app, BuildDerived);
            lock (subclasses)
            {
                if (!subclasses.TryGetValue(open, out var below)) return true;
                foreach (var type in below)
                {
                    if (MetadataResolver.ResolveVTableSlot(app, type, definition.slot) is not { } implementation) return false;
                    var pointer = implementation is ConcreteGenericMethodAnalysisContext concrete ? concrete.BaseMethodContext.UnderlyingPointer : implementation.UnderlyingPointer;
                    if (pointer == 0 || !DeadOnEntry(nso, app, pointer, registerName)) return false;
                }
            }
            return true;
        });
    }

    // every class below each class (open definitions of generic bases)
    private static Dictionary<TypeAnalysisContext, List<TypeAnalysisContext>> BuildDerived(ApplicationAnalysisContext app)
    {
        var result = new Dictionary<TypeAnalysisContext, List<TypeAnalysisContext>>();
        foreach (var type in app.AllTypes)
        {
            if (type.IsInterface || type.IsValueType) continue;
            var seen = 0;
            for (var b = type.BaseType; b != null && seen++ < 64; b = b.BaseType)
            {
                var key = (b as GenericInstanceTypeAnalysisContext)?.GenericType ?? b;
                if (!result.TryGetValue(key, out var list)) result[key] = list = new();
                list.Add(type);
            }
        }
        return result;
    }

    internal static bool DeadOnEntry(LibCpp2IL.NintendoSwitch.NsoFile nso, ApplicationAnalysisContext app, ulong entry, string registerName)
        => DeadOnEntry(nso, app, entry, registerName, 0);

    // (gap-boot r3) callees are followed to any depth (memoised per function and register), not 3 levels: a proof cut short - by
    // the depth guard or by a call cycle back into a function still being walked - is "read" for this walk only and is not
    // remembered, so a later query from elsewhere walks it again (a depth-3 cut-off used to be cached as that function's answer)
    private const int MaxCallDepth = 24;
    [ThreadStatic] private static HashSet<(ulong, string)>? InProgress;
    [ThreadStatic] private static int CutShort;

    private static bool DeadOnEntry(LibCpp2IL.NintendoSwitch.NsoFile nso, ApplicationAnalysisContext app, ulong entry, string registerName, int depth)
    {
        var proofs = Proofs.GetValue(app, _ => new());
        if (proofs.TryGetValue((entry, registerName), out var known)) return known;
        InProgress ??= [];
        if (depth > MaxCallDepth || !InProgress.Add((entry, registerName))) { CutShort++; return false; }
        var before = CutShort;
        bool result;
        try { result = DeadOnEntryWalk(nso, app, entry, registerName, depth); }
        finally { InProgress.Remove((entry, registerName)); }
        if (!result && System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_DEADENTRY") != null)
            Console.Error.WriteLine($"DEADENTRY {entry:X} {registerName} depth {depth}: read or unknown at {FailedAt:X}");
        // a "dead" answer never rests on a cut-short callee (that answer is "read", which ends the walk)
        if (result || CutShort == before) proofs[(entry, registerName)] = result;
        return result;
    }

    [ThreadStatic] private static ulong FailedAt;

    // the integer register k (0..7) of a virtual call's MethodInfo, the call `blr target` right after (straight line, at most 8
    // instructions back) `ldp target, xk, [base, #o]` or `ldr target, [base, #o]` + `ldr xk, [base, #o + 8]`, neither register written
    // again before the call; null for any other form (an interface helper's result, a delegate's fields, a stack-passed MethodInfo)
    private static int? VirtualCallMethodInfoRegister(LibCpp2IL.NintendoSwitch.NsoFile nso, ulong call, Arm64Register target)
    {
        if (Classify(target) is not { Float: false } targetNumber) return null;
        var window = new List<Arm64Instruction>();
        for (var k = 1; k <= 8; k++)
        {
            if (call < (ulong)(4 * k) || nso.ReadOnlyMappedData(call - (ulong)(4 * k), 4) is not { } word) break;
            Arm64Instruction i;
            try { i = Disassembler.Disassemble(word, call - (ulong)(4 * k), new Disassembler.Options(true, true, false)).Single(); }
            catch (Exception) { break; }
            if (i.Mnemonic is Arm64Mnemonic.B or Arm64Mnemonic.BL or Arm64Mnemonic.BLR or Arm64Mnemonic.BR or Arm64Mnemonic.RET
                or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ) break;   // the straight line starts after it
            window.Add(i);  // nearest first
        }
        bool Writes(Arm64Instruction i, Arm64Register r) => i.Op0Kind == Arm64OperandKind.Register && Classify(i.Op0Reg) is { } d && Classify(r) is { } w && d == w
            && !(i.Mnemonic.ToString().StartsWith("ST") || i.Mnemonic.ToString() is "CMP" or "CMN" or "TST" or "CCMP" or "CCMN" or "NOP" or "PRFM")
            || i.Mnemonic.ToString().StartsWith("LDP") && i.Op1Kind == Arm64OperandKind.Register && Classify(i.Op1Reg) is { } d2 && Classify(r) is { } w2 && d2 == w2;
        static bool PlainOffset(Arm64Instruction i) => i.MemBase != Arm64Register.INVALID && i.MemIndexMode == Arm64MemoryIndexMode.Offset && i.MemAddendReg == Arm64Register.INVALID;
        if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_DEADENTRY") != null)
            foreach (var w in window) Console.Error.WriteLine($"VCALL {call:X} {w.Address:X} {w.Mnemonic} op0 {w.Op0Kind}:{w.Op0Reg} op1 {w.Op1Kind}:{w.Op1Reg} op2 {w.Op2Kind} base {w.MemBase} mode {w.MemIndexMode} off {w.MemOffset} addend {w.MemAddendReg}");
        for (var n = 0; n < window.Count; n++)
        {
            var i = window[n];
            if (!Writes(i, target)) continue;
            var mnemonic = i.Mnemonic.ToString();
            if (mnemonic == "LDP" && i.Op1Kind == Arm64OperandKind.Register && PlainOffset(i)
                && Classify(i.Op1Reg) is { Float: false, Number: < 8 } pair && Classify(i.Op0Reg) == targetNumber && i.Op0Reg.ToString().StartsWith("X"))
                return window.Take(n).Any(later => Writes(later, i.Op1Reg)) ? null : pair.Number;
            if (mnemonic != "LDR" || !PlainOffset(i) || !i.Op0Reg.ToString().StartsWith("X")) return null;
            // the MethodInfo word next to the slot, from the same base (which nothing between writes)
            for (var m = 0; m < window.Count; m++)
            {
                var j = window[m];
                if (m == n || j.Mnemonic.ToString() != "LDR" || !PlainOffset(j) || j.MemBase != i.MemBase
                    || j.MemOffset != i.MemOffset + 8 || !j.Op0Reg.ToString().StartsWith("X") || Classify(j.Op0Reg) is not { Float: false, Number: < 8 } info) continue;
                var from = System.Math.Min(m, n); var to = System.Math.Max(m, n);
                if (window.Take(m).Any(later => Writes(later, j.Op0Reg)) || window.Skip(from + 1).Take(to - from - 1).Any(between => Writes(between, i.MemBase))) continue;
                return info.Number;
            }
            return null;
        }
        return null;
    }

    private static bool DeadOnEntryWalk(LibCpp2IL.NintendoSwitch.NsoFile nso, ApplicationAnalysisContext app, ulong entry, string registerName, int depth)
    {
        if (Parse(registerName) is not { } wanted) return false;
        var keys = app.GetOrCreateKeyFunctionAddresses();
        // IL2CPP runtime helpers and how many integer argument registers each reads (x0.. x(n-1)); no float arguments
        var helpers = new Dictionary<ulong, int>();
        void Helper(ulong address, int arguments) { if (address != 0) helpers[address] = arguments; }
        Helper(keys.il2cpp_codegen_initialize_method, 1); Helper(keys.il2cpp_vm_metadatacache_initializemethodmetadata, 1);
        Helper(keys.il2cpp_codegen_initialize_runtime_metadata, 1);
        Helper(keys.il2cpp_runtime_class_init_actual, 1); Helper(keys.il2cpp_runtime_class_init_export, 1); Helper(keys.il2cpp_codegen_runtime_class_init, 1);
        Helper(keys.il2cpp_codegen_object_new, 1); Helper(keys.il2cpp_vm_object_new, 1); Helper(keys.il2cpp_object_new, 1);
        Helper(keys.il2cpp_codegen_write_barrier, 2); Helper(keys.SzArrayNew, 2); Helper(keys.il2cpp_vm_array_new_specific, 2);
        // (gap-classmeta r6) the exception factories of injected checks (IndexOutOfRange, ArrayTypeMismatch, Overflow: their own
        // constants only; InvalidCast(obj, klass) reads two) read at most x0, x1; and the raisers, which read x0, x1
        // (exception, method) and never return: past a raise the register is dead (storeBestScoredActions' bounds-check throw).
        // (gap-boot r3) for x0 / x1 a factory is walked like any callee (IndexOutOfRange's `b FromNameMsg` thunk sets x0..x3 from
        // its own constants before its call - seq_NEW_STARTUP_SWITCH's bounds-check throw left x1 "read")
        var factories = new HashSet<ulong>(keys.ExceptionHelperOverrides.Keys);
        var raisers = new HashSet<ulong>(keys.KnownRaisers) { keys.il2cpp_raise_exception, keys.il2cpp_vm_exception_raise, keys.il2cpp_codegen_raise_exception };
        raisers.Remove(0);
        var visited = new HashSet<ulong>();
        var pending = new Stack<ulong>();
        pending.Push(entry);
        while (pending.TryPop(out var address))
        {
            FailedAt = address;
            if (!visited.Add(address)) continue;
            // (gap-boot r2) 16384, was 1024: put_core (every argument format) walks ~5000 instructions
            if (visited.Count > 16384 || nso.ReadOnlyMappedData(address, 4) is not { } word) return false;
            if (address != entry && app.MethodsByAddress.ContainsKey(address)) return false; // ran into another method
            Arm64Instruction n;
            try { n = Disassembler.Disassemble(word, address, new Disassembler.Options(true, true, false)).Single(); }
            catch (Exception) { return false; }
            var mnemonic = n.Mnemonic.ToString();
            // a runtime helper (metadata/class init, object/array allocation, write barrier) reads only its own argument registers;
            // the rest of x0..x7 / v0..v7 it clobbers (caller-saved) - the register is dead on this path from here
            if (n.Mnemonic == Arm64Mnemonic.BL && raisers.Contains(n.BranchTarget))
            {
                if (!wanted.Float && wanted.Number < 2) return false;
                continue;   // never returns: no successor
            }
            if (n.Mnemonic == Arm64Mnemonic.BL && factories.Contains(n.BranchTarget) && (wanted.Float || wanted.Number >= 2)) continue;
            if (n.Mnemonic == Arm64Mnemonic.BL && helpers.TryGetValue(n.BranchTarget, out var helperArguments))
            {
                if (!wanted.Float && wanted.Number < helperArguments) return false;
                continue;
            }
            // (gap-classmeta r6) a direct call of a managed method (CheckMapBgmState -> get_ZoneData with x0 still the entry value):
            // the register is read only if that callee reads it on entry (the same walk); past the call it is clobbered (an argument
            // register is caller-saved). (gap-boot r3) any depth, and a call of native runtime code too (the same walk on its code: an
            // import thunk's BR, an unknown form, reads)
            if (n.Mnemonic == Arm64Mnemonic.BL)
            {
                if (!DeadOnEntry(nso, app, n.BranchTarget, registerName, depth + 1)) return false;
                continue;
            }
            // (2026-12-04 gap-boot r2) a switch's jump table (the lifter's own recognition, on the whole function): its cases are the
            // successors; the table's load and arithmetic were walked above like any instruction (ServerCommandQueue
            // .Put_ToReservedPos -> put_reserved_pos_core -> put_core: x4 is never set by the caller - LTO - and never read)
            if (n.Mnemonic == Arm64Mnemonic.BR && JumpTableTargets(nso, app, entry, address) is { } cases)
            {
                foreach (var caseTarget in cases) pending.Push(caseTarget);
                continue;
            }
            // (gap-battleui r4) a virtual call: IL2CPP loads the slot's method pointer and its MethodInfo (the next word) and passes
            // the MethodInfo after the last integer argument, so the target reads x0..xk and nothing above (Net.Client
            // .OnReceivePacketEx: `pr.Reset()` = ldp x9, x1, [vtable, #slot]; blr x9 - x3 never set by the caller and dead here)
            if (n.Mnemonic == Arm64Mnemonic.BLR && !wanted.Float && VirtualCallMethodInfoRegister(nso, address, n.Op0Reg) is { } methodInfoRegister)
            {
                if (wanted.Number <= methodInfoRegister) return false;
                continue;   // clobbered past the call (caller-saved)
            }
            if (n.Mnemonic is Arm64Mnemonic.BLR or Arm64Mnemonic.BR or Arm64Mnemonic.SVC or Arm64Mnemonic.BRK)
                return false; // passes arguments on / unknown
            if (n.Mnemonic == Arm64Mnemonic.RET) continue;
            var registers = new List<(Arm64Register Register, bool Destination)>();
            var destinationFirst = !(mnemonic.StartsWith("ST") || mnemonic is "CMP" or "CMN" or "TST" or "CCMP" or "CCMN" or "FCMP" or "FCMPE"
                or "FCCMP" or "FCCMPE" or "CBZ" or "CBNZ" or "TBZ" or "TBNZ" or "B" or "NOP" or "PRFM");
            // read-modify-write of the destination
            var destinationRead = mnemonic is "MOVK" or "BFI" or "BFXIL" or "BFM" or "INS" or "FMLA" or "FMLS" or "SLI" or "SRI"
                || mnemonic.StartsWith("LD") && !(mnemonic.StartsWith("LDR") || mnemonic.StartsWith("LDUR") || mnemonic.StartsWith("LDP"));
            var pairLoad = mnemonic.StartsWith("LDP") || mnemonic.StartsWith("LDNP");
            void Add(Arm64OperandKind kind, Arm64Register register, int position)
            {
                if (kind != Arm64OperandKind.Register) return;
                var isDestination = destinationFirst && (position == 0 || pairLoad && position == 1);
                registers.Add((register, isDestination));
            }
            Add(n.Op0Kind, n.Op0Reg, 0); Add(n.Op1Kind, n.Op1Reg, 1); Add(n.Op2Kind, n.Op2Reg, 2); Add(n.Op3Kind, n.Op3Reg, 3);
            if (n.MemIsPreIndexed || n.Op0Kind == Arm64OperandKind.Memory || n.Op1Kind == Arm64OperandKind.Memory
                || n.Op2Kind == Arm64OperandKind.Memory || n.Op3Kind == Arm64OperandKind.Memory)
            {
                registers.Add((n.MemBase, false));
                if (n.MemAddendReg != Arm64Register.INVALID) registers.Add((n.MemAddendReg, false));
            }
            var reads = registers.Any(r => (!r.Destination || destinationRead) && Classify(r.Register) == wanted);
            if (reads) return false;
            var writes = registers.Any(r => r.Destination && Classify(r.Register) == wanted);
            // a partial vector-lane write (INS) does not kill the register; covered by destinationRead above
            if (writes) continue;
            var target = n.Mnemonic is Arm64Mnemonic.B or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ
                ? (ulong?)(n.Mnemonic is Arm64Mnemonic.B ? n.BranchTarget
                    : (ulong)((long)n.Address + (n.Mnemonic is Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ ? n.Op2Imm : n.Op1Imm)))
                : null;
            if (target is { } t)
            {
                // tail call into another method: the register is read if that method reads it on entry
                if (app.MethodsByAddress.ContainsKey(t))
                {
                    if (!DeadOnEntry(nso, app, t, registerName, depth + 1)) return false;
                    if (n.Mnemonic == Arm64Mnemonic.B && n.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL) continue;
                    pending.Push(address + 4);
                    continue;
                }
                pending.Push(t);
            }
            var unconditional = n.Mnemonic == Arm64Mnemonic.B && n.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL;
            if (!unconditional) pending.Push(address + 4);
        }
        return true;
    }
}
