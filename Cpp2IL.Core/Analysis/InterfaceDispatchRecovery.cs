using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// Recovers interface calls from GetInterfaceInvokeData which is usually inlined. that method scans klass->interfaceOffsets
// for the declaring interface, indexes the vtable with (entryOffset + slot), or falls back to a slow path
// helper when the scan fails.
public static class InterfaceDispatchRecovery
{
    public static void Run(MethodAnalysisContext method)
        => RunWithState(method);

    internal sealed record RecoveryState(ISILControlFlowGraph Graph,List<(Instruction Dispatch,Match Lookup)> Lookups,
        List<OwnedDceLookupAnchor> EliminatedAnchors);

    internal static RecoveryState? RunWithState(MethodAnalysisContext method,RecoveryState? previous=null)
    {
        // offsets below are the 64-bit Il2CppClass layout
        if (method.AppContext.Binary.PointerSizeBytes != 8)
            return null;

        var cfg = method.ControlFlowGraph!;
        // Opt-in local diagnostics only; do not change recovery or its gates.
        var trace=System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_INTERFACE_RVAS")?.Split(',')
            .Any(r=>string.Equals(r.Trim(),method.UnderlyingPointer.ToString("X"),System.StringComparison.OrdinalIgnoreCase))==true;
        if(trace)
        {
            System.Console.Error.WriteLine("INTERFACE BEFORE: "+method.FullName);
            foreach(var local in method.Locals)
                System.Console.Error.WriteLine("LOCAL "+local.Name+" TYPE "+local.Type?.FullName);
            foreach(var block in cfg.Blocks)
                System.Console.Error.WriteLine(block+"Successors: "+string.Join(",",block.Successors.Select(s=>s.ID)));
        }

        var definitions = new Dictionary<LocalVariable, Instruction>();
        var homeBlock = new Dictionary<Instruction, Block>();

        foreach (var block in cfg.Blocks)
        {
            foreach (var instruction in block.Instructions)
            {
                homeBlock[instruction] = block;
                if (instruction.Destination is LocalVariable destination)
                    definitions[destination] = instruction;
            }
        }

        var changed = false;
        var matchedLookups=new List<(Instruction Dispatch,Match Lookup)>();
        var eliminatedAnchors=previous!=null && ReferenceEquals(previous.Graph,cfg)
            ? new List<OwnedDceLookupAnchor>(previous.EliminatedAnchors) : [];
        // Local state from THIS method/graph only. An early resolved call no
        // longer looks indirect on the typed retry, but its exact still-live
        // phi/call identities retain the original proof. Recompute every
        // escape/side-effect check below; stale/removed/foreign entries reject.
        if(previous!=null && ReferenceEquals(previous.Graph,cfg))
            foreach(var pending in previous.Lookups)
                if((IsCurrentResolvedLookup(cfg,pending.Dispatch,pending.Lookup.InvokeDataPhi,
                    pending.Lookup.Resolved) || eliminatedAnchors.Any(receipt=>receipt.IsCurrent(cfg,pending.Dispatch,pending.Lookup)))
                    && homeBlock.TryGetValue(pending.Lookup.InvokeDataPhi,out var merge)
                    && ReferenceEquals(merge,pending.Lookup.Merge))
                    matchedLookups.Add(pending);

        foreach (var block in cfg.Blocks.ToList())
        {
            foreach (var instruction in block.Instructions.ToList())
            {
                if (instruction.OpCode is not (OpCode.IndirectCall or OpCode.IndirectJump))
                    continue;

                if (MatchDispatch(method, instruction, definitions, homeBlock, out var siblings) is not { } match)
                {
                    if(trace) System.Console.Error.WriteLine("INTERFACE UNMATCHED: "+instruction);
                    continue;
                }

                if(trace) System.Console.Error.WriteLine($"INTERFACE MATCHED index={instruction.Index}: "+match.Resolved.FullName);

                if (!RewriteDispatch(method, instruction, block, match, definitions))
                {
                    if(trace) System.Console.Error.WriteLine($"INTERFACE REJECT index={instruction.Index} gate=aggregate-arguments");
                    continue;
                }
                matchedLookups.Add((instruction,match));
                // (gap-dispatch) the other lookups of a merged dispatch: excised like their own
                foreach (var sibling in siblings ?? [])
                    matchedLookups.Add((instruction,sibling));
                changed = true;
            }
        }

        // (BDSP fork) the split form: clang tail-duplicated the dispatch, so the fast (vtable) and slow (helper) paths each make
        // their own indirect call and only the call RESULTS merge - no invoke-data phi for MatchDispatch. Both calls are the same
        // interface call, so: the slow path's call becomes the interface callvirt (interface + slot from the helper's own
        // arguments, as MatchDispatch reads them), the helper goes, and the lookup's count test (klass->interface_offsets_count)
        // jumps straight to that path - the scan and the duplicated fast call become unreachable and are removed.
        changed |= RecoverSplitDispatches(method, cfg, trace);

        // IL emission consumes explicit parameters only. For fully known,
        // non-generic managed calls, one trailing runtime MethodInfo is not a
        // C# argument and must not keep an unrelated lookup alive.
        var trimmedMetadata = false;
        // (BDSP 2026-12-02) with no matched lookup every predicate below is false (each needs a matched phi): skip the walk and
        // its per-instruction enumerables, the same result for the ~all methods without an interface dispatch
        if (matchedLookups.Count > 0)
        foreach(var instruction in cfg.Blocks.SelectMany(b=>b.Instructions))
            if(instruction.Operands.Count>0 && (IsMatchedInvokeDataInfo(instruction.Operands[^1],definitions,
                matchedLookups.Select(m=>m.Lookup.InvokeDataPhi))
                || IsMatchedLookupMetadataPhi(instruction.Operands[^1],definitions,homeBlock,
                    matchedLookups.Select(m=>m.Lookup.InvokeDataPhi))
                || IsMatchedLookupMetadataPhi(instruction.Operands[^1],definitions,homeBlock,
                    matchedLookups.Select(m=>m.Lookup.InvokeDataPhi),
                    local=>method.Locals.Contains(local) && local.Type is null && !local.IsThis
                        && !local.IsReturn && !local.IsReturnBuffer && local.ParameterIndex<0,
                    local=>IsKnownVTableMethodInfo(method,local,definitions))
                || IsMatchedSlowSlotPhi(instruction.Operands[^1],definitions,
                    matchedLookups.Select(m=>m.Lookup.InvokeDataPhi),
                    matchedLookups.Select(m=>m.Lookup.SlowCall.Operands[4]))))
            {
                var trimmed = TrimIgnoredMethodInfo(instruction);
                changed |= trimmed;
                trimmedMetadata |= trimmed;
            }

        // Pruning a proven ignored operand makes its ordinary metadata phi
        // and +8 load dead. Use the existing all-use DCE proof before checking
        // lookup escape/deadness; do not exempt a still-live metadata consumer.
        if (trimmedMetadata)
            eliminatedAnchors.AddRange(OwnedDceLookupAnchor.Eliminate(cfg,matchedLookups));

        // A later proven dispatch can still carry stale raw argument-register
        // phis while we inspect an earlier lookup. Resolve ALL dispatches before
        // testing deadness; never ignore an unresolved call's uses.
        // Hidden MethodInfo register junk from an earlier lookup may be an
        // extra argument of a later slow lookup. Prove/remove later regions
        // first so earlier deadness sees the actual surviving graph. All
        // closed-region, side-effect and escape proofs remain mandatory.
        foreach(var (dispatch,lookup) in matchedLookups.AsEnumerable().Reverse())
            TryExciseLookup(cfg,lookup,definitions,homeBlock,
                trace ? gate=>System.Console.Error.WriteLine($"INTERFACE LOOKUP index={dispatch.Index} gate={gate}") : null);

        if (changed)
            eliminatedAnchors.AddRange(OwnedDceLookupAnchor.Eliminate(cfg,matchedLookups));
        return new(cfg,matchedLookups,eliminatedAnchors);
    }

    internal static bool IsCurrentResolvedLookup(ISILControlFlowGraph graph,Instruction dispatch,
        Instruction phi,MethodAnalysisContext target)
        => graph.Instructions.Contains(dispatch) && graph.Instructions.Contains(phi)
            && dispatch.NativeVirtualDispatch && dispatch.OpCode is OpCode.Call or OpCode.CallVoid
            && dispatch.Operands.Count>0 && ReferenceEquals(dispatch.Operands[0],target)
            && phi is {OpCode:OpCode.Phi,Destination:LocalVariable};

    private const int InvokeDataShift = 4; // sizeof(VirtualInvokeData) == 16

    internal record struct Match(
        MethodAnalysisContext Resolved,
        Instruction InvokeDataPhi,
        Block Merge,
        Instruction SlowCall,
        LocalVariable KlassLocal);

    private static Match? MatchDispatch(MethodAnalysisContext method, Instruction dispatch, Dictionary<LocalVariable, Instruction> definitions, Dictionary<Instruction, Block> homeBlock,
        out List<Match>? siblings)
    {
        siblings = null;
        Match? Reject(string gate)
        {
            if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_INTERFACE_RVAS")?.Split(',')
                .Any(r=>string.Equals(r.Trim(),method.UnderlyingPointer.ToString("X"),System.StringComparison.OrdinalIgnoreCase))==true)
                System.Console.Error.WriteLine($"INTERFACE REJECT index={dispatch.Index} gate={gate}");
            return null;
        }
        // the call target loads VirtualInvokeData::methodPtr, separately or folded in
        var targetLoad = dispatch.Operands[0] switch
        {
            MemoryOperand folded => folded,
            LocalVariable target when Definition(definitions, target) is { OpCode: OpCode.Move, Operands: [_, MemoryOperand loaded] } => loaded,
            _ => default(MemoryOperand?)
        };

        if (targetLoad is not { Index: null, Scale: 0, Addend: 0, Base: LocalVariable invokeData })
        {
            // (gap-dispatch) a merged dispatch: clang duplicated one interface call's lookup onto two paths (the argument differs:
            // `view.M(cond ? 1 : 0)`) and only the call itself is shared - its target is a phi of each lookup's methodPtr load.
            // Every input must be a complete lookup of the same interface method; each is excised on its own.
            if (dispatch.OpCode != OpCode.IndirectCall || dispatch.Operands[0] is not LocalVariable mergedTarget
                || Definition(definitions, mergedTarget) is not { OpCode: OpCode.Phi } targetPhi || targetPhi.Operands.Count < 3)
                return Reject("invoke-data-load");
            var parts = new List<Match>();
            foreach (var input in targetPhi.Operands.Skip(1))
            {
                if (input is not LocalVariable loadedTarget
                    || Definition(definitions, loadedTarget) is not { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable partData }] }
                    || MatchInvokeData(method, partData, definitions, homeBlock, Reject, dispatch) is not { } part)
                    return Reject("merged-dispatch-input");
                if (parts.Count > 0 && !SameInterfaceMethod(parts[0].Resolved, part.Resolved))
                    return Reject("merged-dispatch-methods");
                if (parts.Any(p => ReferenceEquals(p.InvokeDataPhi, part.InvokeDataPhi)))
                    return Reject("merged-dispatch-shared-lookup");
                parts.Add(part);
            }
            // the same object on every path: each lookup's slow helper and the shared call take one value
            var receiver = dispatch.Operands.Count > 2 && dispatch.Operands[2] is LocalVariable callReceiver ? CopyRoot(definitions, callReceiver, 0) : null;
            if (receiver == null || parts.Any(p => p.SlowCall.Operands.Count < 3 || p.SlowCall.Operands[2] is not LocalVariable helperObject
                    || !ReferenceEquals(CopyRoot(definitions, helperObject, 0), receiver)))
                return Reject("merged-dispatch-receiver");
            siblings = parts.Skip(1).ToList();
            return parts[0];
        }

        return MatchInvokeData(method, invokeData, definitions, homeBlock, Reject, dispatch);
    }

    // the value a local copies: through register copies and phis whose every input is the same value (else the local itself)
    private static LocalVariable CopyRoot(Dictionary<LocalVariable, Instruction> definitions, LocalVariable local, int depth)
    {
        if (depth > 16) return local;
        switch (Definition(definitions, local))
        {
            case { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] }:
                return CopyRoot(definitions, copied, depth + 1);
            case { OpCode: OpCode.Phi } phi when phi.Operands.Count > 1 && phi.Operands.Skip(1).All(o => o is LocalVariable):
                var roots = phi.Operands.Skip(1).Select(o => CopyRoot(definitions, (LocalVariable)o, depth + 1)).Distinct().ToList();
                return roots.Count == 1 ? roots[0] : local;
            default:
                return local;
        }
    }

    private static bool SameInterfaceMethod(MethodAnalysisContext a, MethodAnalysisContext b)
        => ReferenceEquals(a, b) || a.Definition != null && ReferenceEquals(a.Definition, b.Definition)
            && a is not ConcreteGenericMethodAnalysisContext && b is not ConcreteGenericMethodAnalysisContext;

    private static Match? MatchInvokeData(MethodAnalysisContext method, LocalVariable invokeData,
        Dictionary<LocalVariable, Instruction> definitions, Dictionary<Instruction, Block> homeBlock, System.Func<string, Match?> Reject,
        Instruction dispatch)
    {
        if (Definition(definitions, invokeData) is not { OpCode: OpCode.Phi, Operands: [_, LocalVariable first, LocalVariable second] } phi)
            return Reject("invoke-data-phi");

        var firstDefinition = Definition(definitions, first);
        var secondDefinition = Definition(definitions, second);

        var slowCall = firstDefinition is { OpCode: OpCode.Call } 
            ? firstDefinition
            : secondDefinition is { OpCode: OpCode.Call } ? secondDefinition : null;
        var vtableEntry = ReferenceEquals(slowCall, firstDefinition) ? secondDefinition : firstDefinition;

        // slow path is GetInterfaceInvokeDataFromVTableSlowPath(obj, interface, slot), never resolved
        if (slowCall is not { Operands: [Immediate, _, _, var interfaceArg, var slotArg, ..] })
            return Reject("slow-helper-call");

        if (ResolveDispatchInterface(interfaceArg, definitions) is not { } declaringInterface)
            return Reject("interface-metadata");

        if (declaringInterface is RuntimeMethodInfoAnalysisContext
            || !(declaringInterface is GenericInstanceTypeAnalysisContext { GenericType.IsInterface: true } || declaringInterface.IsInterface))
            return Reject("declaring-interface");

        if (ResolveDispatchOperand(slotArg, definitions) is not Immediate slotImmediate
            || slotImmediate.Value is < 0 or > ushort.MaxValue)
            return Reject("slot-immediate");

        var slot = (int)slotImmediate.Value;

        // fast path computes klass + vtableOffset + ((entryOffset + slot) << 4) (the +slot folds away for slot 0)
        if (MatchVTableEntryChain(definitions, vtableEntry, slot, RuntimeMetadataLayout.For(method).VTable,
                klass => ProveEntryCorrespondence(method, definitions, homeBlock, klass, slowCall, dispatch)) is not { } klassLocal)
            return Reject("vtable-chain");

        if (ResolveInterfaceSlot(declaringInterface, slot) is not { } resolved)
            return Reject("interface-slot-binding");

        if (!homeBlock.TryGetValue(phi, out var merge))
            return Reject("phi-owner-block");

        return new Match(resolved, phi, merge, slowCall, klassLocal);
    }

    private static LocalVariable? MatchVTableEntryChain(Dictionary<LocalVariable, Instruction> definitions, Instruction? vtableEntry, int slot, long vtableOffset,
        System.Func<LocalVariable, bool>? klassProof = null)
    {
        // Native code also groups this as (klass + (index << 4)) + vtableOffset.
        // Keep both exact associations; never drop or guess the shift/offset.
        Instruction? groupedShift = null;
        if (vtableEntry is { OpCode: OpCode.Add, Operands: [_, LocalVariable inner, Immediate outerOffset] }
            && outerOffset.Value == vtableOffset)
        {
            vtableEntry = ChaseCopies(definitions, inner);
            if (vtableEntry is not { OpCode: OpCode.Add, Operands: [_, LocalVariable left, LocalVariable right] })
                return null;
            var shiftedSide = Definition(definitions, right) is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Index: null, Scale: 0, Addend: 0 }] }
                ? left : right;
            groupedShift = ChaseCopies(definitions, shiftedSide);
        }

        if (vtableEntry is not { OpCode: OpCode.Add, Operands: [_, LocalVariable addLeft, LocalVariable addRight] })
            return null;

        var (klassCandidate, sum) = Definition(definitions, addRight) is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Index: null, Scale: 0, Addend: 0 }] }
            ? (addRight, addLeft)
            : (addLeft, addRight);
        // (gap-dispatch) a one-input phi (its other edge was a removed check's throw path) is the load it copies - and DCE may
        // fold it away before the excision looks for the klass block
        for (var hops = 0; hops < 8 && Definition(definitions, klassCandidate) is { OpCode: OpCode.Phi, Operands: [_, LocalVariable only] }; hops++)
            klassCandidate = only;

        // the receiver's klass load - or (BDSP 2026-11-30) the exact class itself: after an exact-class test (a sealed isinst)
        // clang walks the constant class's interface table instead of obj->klass's; metadata resolution has made it typeof(T).
        // The slow path still takes the object, so the call stays an interface call on it.
        if (Definition(definitions, klassCandidate) is not { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable }] }
            and not { OpCode: OpCode.Move, Operands: [_, TypeAnalysisContext and not (RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext
                or PointerTypeAnalysisContext or ByRefTypeAnalysisContext)] }
            && !SameObjectKlass(definitions, klassCandidate) && klassProof?.Invoke(klassCandidate) != true)
            return null;

        if (groupedShift == null)
        {
            if (ChaseCopies(definitions, sum) is not { OpCode: OpCode.Add, Operands: [_, LocalVariable shifted, Immediate tableOffset] }
                || tableOffset.Value != vtableOffset)
                return null;
            groupedShift = ChaseCopies(definitions, shifted);
        }

        if (groupedShift is not { OpCode: OpCode.ShiftLeft, Operands: [_, LocalVariable index, Immediate { Value: InvokeDataShift }] })
            return null;

        var entryOffset = ChaseCopies(definitions, index);

        // ADD Xn,Xn,Wm,UXTW #4 lifts as two exact integer conversions
        // followed by the scale above. Retain the low-word truncation contract;
        // do not treat an arbitrary cast, signed extension or addend as a copy.
        if (entryOffset is { OpCode: OpCode.NumericConvert,
                Operands: [_, TypeAnalysisContext { FullName: "System.UInt64" },
                    TypeAnalysisContext { FullName: "System.UInt32" }, LocalVariable narrowed] }
            && ChaseCopies(definitions, narrowed) is { OpCode: OpCode.NumericConvert,
                Operands: [_, TypeAnalysisContext { FullName: "System.UInt32" },
                    TypeAnalysisContext { FullName: "System.UInt32" }, LocalVariable beforeExtension] })
            entryOffset = ChaseCopies(definitions, beforeExtension);

        if (entryOffset is { OpCode: OpCode.Add, Operands: [_, LocalVariable beforeSlot, Immediate slotAddend] })
        {
            if (slotAddend.Value != slot)
                return null;

            entryOffset = ChaseCopies(definitions, beforeSlot);
        }
        else if (slot != 0)
            return null;

        if (entryOffset is not { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: not null }] })
            return null;

        return klassCandidate;
    }

    // (gap-eh round 5) a rotated loop loads obj->klass once before the loop and once at its bottom: the lookup reads their phi.
    // Every terminal of the phi/copy closure is `[o]` of the same (single-definition) object local o: the same class pointer.
    private static bool SameObjectKlass(Dictionary<LocalVariable, Instruction> definitions, LocalVariable klass)
    {
        LocalVariable? owner = null;
        var seen = new HashSet<LocalVariable>();
        var pending = new Stack<LocalVariable>();
        pending.Push(klass);
        while (pending.TryPop(out var local))
        {
            if (!seen.Add(local) || seen.Count > 32) { if (seen.Count > 32) return false; continue; }
            switch (Definition(definitions, local))
            {
                case { OpCode: OpCode.Phi } phi:
                    foreach (var input in phi.Operands.Skip(1))
                        if (input is LocalVariable next) pending.Push(next); else return false;
                    break;
                case { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] }:
                    pending.Push(copied);
                    break;
                case { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable obj }] }
                    // (gap-dispatch) an untyped object too (before typing): the single-load path above takes any [o] as well
                    when obj.Type is null or { IsValueType: false } && (owner == null || ReferenceEquals(owner, obj)):
                    owner = obj;
                    break;
                default:
                    return false;
            }
        }
        // the object itself never changes between the loads: one definition at most (a parameter or SSA value)
        return owner != null && (Definition(definitions, owner) is not { OpCode: OpCode.Phi });
    }

    // (gap-dispatch) a lookup entered from several places, each loading the klass of a DIFFERENT value (two loads of one field:
    // Timeup reloads this.nowOpenWindow after a store and jumps back into the scan): the klass phi then merges [o1], [o2]. The
    // call is right when, on every path from a klass load to the call, the object the slow helper and the call take is the one
    // that klass was read from, and every use of the klass phi sees that load. Proven by walking every such path with the
    // values of the phi/copy webs involved (a phi takes its input on the edge walked), the loop states bounded.
    private static bool ProveEntryCorrespondence(MethodAnalysisContext method, Dictionary<LocalVariable, Instruction> definitions,
        Dictionary<Instruction, Block> homeBlock, LocalVariable klass, Instruction slowCall, Instruction dispatch)
    {
        if (method.ControlFlowGraph is not { } cfg || dispatch.Operands.Count < 3 || dispatch.Operands[2] is not LocalVariable receiver
            || slowCall.Operands.Count < 3 || slowCall.Operands[2] is not LocalVariable helperObject
            || !homeBlock.TryGetValue(dispatch, out var target)) return false;
        // the klass web and its loads
        var tracked = new HashSet<LocalVariable>();
        var loads = new Dictionary<Instruction, LocalVariable>();   // klass load -> object
        var pending = new Stack<LocalVariable>(); pending.Push(klass);
        while (pending.TryPop(out var local))
        {
            if (!tracked.Add(local)) continue;
            if (tracked.Count > 64) return false;
            switch (Definition(definitions, local))
            {
                case { OpCode: OpCode.Phi } phi:
                    foreach (var input in phi.Operands.Skip(1)) if (input is LocalVariable l) pending.Push(l); else return false;
                    break;
                case { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] }: pending.Push(copied); break;
                case { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable owner }] } load
                    when owner.Type is null or { IsValueType: false } && homeBlock.ContainsKey(load):
                    loads[load] = owner; break;
                default: return false;
            }
        }
        if (loads.Count is < 2 or > 8) return false;
        // the receiver webs (phis and copies down to their leaves)
        void Web(LocalVariable start)
        {
            var work = new Stack<LocalVariable>(); work.Push(start);
            while (work.TryPop(out var local))
            {
                if (!tracked.Add(local) || tracked.Count > 256) continue;
                switch (Definition(definitions, local))
                {
                    case { OpCode: OpCode.Phi } phi: foreach (var input in phi.Operands.Skip(1).OfType<LocalVariable>()) work.Push(input); break;
                    case { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] }: work.Push(copied); break;
                }
            }
        }
        Web(receiver); Web(helperObject);
        if (tracked.Count > 256) return false;
        // blocks the call can be reached from
        var reach = new HashSet<Block>(); var back = new Queue<Block>(); back.Enqueue(target);
        while (back.TryDequeue(out var b)) if (reach.Add(b)) { if (reach.Count > 512) return false; foreach (var p in b.Predecessors) back.Enqueue(p); }
        var states = new Queue<(Block Block, int Start, Dictionary<LocalVariable, LocalVariable> Env, LocalVariable Object, LocalVariable Klass)>();
        foreach (var (load, owner) in loads)
        {
            var home = homeBlock[load];
            if (!reach.Contains(home)) continue;
            states.Enqueue((home, home.Instructions.IndexOf(load) + 1, new(), owner, (LocalVariable)load.Destination!));
        }
        var seen = new HashSet<string>();
        var budget = 4096;
        while (states.TryDequeue(out var state))
        {
            if (--budget < 0) return false;
            var (block, start, env, obj, kls) = state;
            var key = block.ID + ":" + start + ":" + obj.GetHashCode() + ":" + kls.GetHashCode() + ":"
                + string.Join(",", env.OrderBy(e => e.Key.GetHashCode()).Select(e => e.Key.GetHashCode() + "=" + e.Value.GetHashCode()));
            if (!seen.Add(key)) continue;
            LocalVariable Eval(LocalVariable l) => env.TryGetValue(l, out var v) ? v : l;
            var stopped = false;
            for (var i = start; i < block.Instructions.Count && !stopped; i++)
            {
                var instruction = block.Instructions[i];
                if (instruction.OpCode == OpCode.Phi) continue;
                if (ReferenceEquals(instruction, slowCall) && !ReferenceEquals(Eval(helperObject), obj)) return false;
                if (ReferenceEquals(instruction, dispatch))
                {
                    if (!ReferenceEquals(Eval(receiver), obj)) return false;
                    stopped = true; break;
                }
                // every read of the klass web sees the current entry's load
                foreach (var used in UsedLocals(instruction))
                    if (ReferenceEquals(used, klass) && !ReferenceEquals(Eval(klass), kls)) return false;
                if (loads.TryGetValue(instruction, out var nextOwner))
                {
                    obj = Eval(nextOwner); kls = (LocalVariable)instruction.Destination!;
                    env = new(env) { [kls] = kls };
                    continue;
                }
                if (instruction.Destination is LocalVariable written && tracked.Contains(written))
                {
                    env = new(env);
                    if (instruction is { OpCode: OpCode.Move, Operands: [_, LocalVariable source] }) env[written] = Eval(source);
                    else env.Remove(written);
                }
            }
            if (stopped) continue;
            foreach (var successor in block.Successors.Distinct())
            {
                if (!reach.Contains(successor)) continue;
                var edges = Enumerable.Range(0, successor.Predecessors.Count).Where(k => ReferenceEquals(successor.Predecessors[k], block)).ToList();
                if (edges.Count == 0) return false;
                var next = new Dictionary<LocalVariable, LocalVariable>(env);
                foreach (var phi in successor.Instructions.Where(x => x.OpCode == OpCode.Phi && x.Destination is LocalVariable d && tracked.Contains(d)))
                {
                    if (phi.Operands.Count - 1 != successor.Predecessors.Count) return false;
                    var values = edges.Select(k => phi.Operands[k + 1] is LocalVariable l ? Eval(l) : null).Distinct().ToList();
                    if (values.Count != 1 || values[0] == null) return false;
                    next[(LocalVariable)phi.Destination!] = values[0]!;
                }
                states.Enqueue((successor, 0, next, obj, kls));
            }
        }
        return true;
    }

    private static Instruction? Definition(Dictionary<LocalVariable, Instruction> definitions, LocalVariable local)
        => definitions.TryGetValue(local, out var definition) ? definition : null;

    // RGCTX resolution produces an exact Il2CppClass metadata operand. Its
    // represented interface is the lookup key, not the synthetic handle type.
    // Never infer this from a local's Type alone or unwrap arbitrary handles.
    internal static TypeAnalysisContext? ResolveDispatchInterface(IOperand operand,
        Dictionary<LocalVariable, Instruction> definitions)
    {
        if (ResolveDispatchOperand(operand, definitions) is not TypeAnalysisContext type)
            return null;
        if (type is RuntimeClassTypeAnalysisContext handle)
        {
            if (!ReferenceEquals(handle.AppContext, handle.RepresentedType.AppContext))
                return null;
            type = handle.RepresentedType;
        }
        return type is not RuntimeMethodInfoAnalysisContext
            && (type is GenericInstanceTypeAnalysisContext { GenericType.IsInterface: true } || type.IsInterface)
                ? type : null;
    }

    internal static IOperand? ResolveDispatchOperand(IOperand operand, Dictionary<LocalVariable, Instruction> definitions)
    {
        // MetadataResolver can replace the call argument itself, not just its
        // defining Move. Accept only the same exact metadata/immediate terminals.
        var visited = new HashSet<LocalVariable>();
        while (operand is LocalVariable local)
        {
            if (!visited.Add(local)) return null;
            var definition = Definition(definitions, local);
            if (definition is { OpCode: OpCode.Move, Operands: [_, var source] })
                operand = source;
            // (BDSP 2026-12-02) a merge of the same metadata on every path (a rotated loop reloads the interface class before
            // each lookup: phi(typeof(IEnumerator), typeof(IEnumerator))): that value, whichever way control came
            else if (definition is { OpCode: OpCode.Phi } && SamePhiTerminal(local, definitions) is { } merged)
                operand = merged;
            // ARM64 MOV-immediate is also encoded as ORR with the zero register.
            // This pass runs before ConstantFolder; recognize only that exact
            // constant materialization, never infer metadata from arithmetic.
            else if (definition is { OpCode: OpCode.Or, NativeFloatingPointSize: 0,
                         Operands: [_, Immediate left, Immediate right] }
                     && (left.Value == 0 || right.Value == 0))
                operand = new Immediate(left.Value | right.Value);
            else return null;
        }
        return operand is TypeAnalysisContext or Immediate ? operand : null;
    }

    // every input of a phi closure (phis of phis, copies) ends in the one same metadata / immediate terminal
    private static IOperand? SamePhiTerminal(LocalVariable phiLocal, Dictionary<LocalVariable, Instruction> definitions)
    {
        IOperand? terminal = null;
        var seen = new HashSet<LocalVariable>();
        var work = new Stack<LocalVariable>();
        work.Push(phiLocal);
        while (work.Count > 0)
        {
            var current = work.Pop();
            if (!seen.Add(current)) continue;
            switch (Definition(definitions, current))
            {
                case { OpCode: OpCode.Phi } phi:
                    foreach (var input in phi.Operands.Skip(1))
                        if (input is LocalVariable l) work.Push(l); else return null;
                    break;
                case { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] }:
                    work.Push(copied);
                    break;
                case { OpCode: OpCode.Move, Operands: [_, var source] } when source is TypeAnalysisContext or Immediate:
                    if (terminal == null) terminal = source;
                    else if (!SameTerminal(terminal, source)) return null;
                    break;
                default:
                    return null;
            }
        }
        return terminal;
        static bool SameTerminal(IOperand a, IOperand b) => a switch
        {
            Immediate ia => b is Immediate ib && ia.Value == ib.Value,
            TypeAnalysisContext ta => b is TypeAnalysisContext tb && ReferenceEquals(ta, tb),
            _ => false,
        };
    }

    // A later resolved interface lookup can leave its exact slow-path SLOT
    // input in the same native register as an earlier lookup's MethodInfo.
    // Only prune a known nongeneric call's ignored hidden operand, and only
    // when the complete phi closure contains BOTH a full matched metadata
    // load and the actual slot operand identity of a resolved lookup here.
    // This never declares arbitrary integers/pointers to be MethodInfo.
    internal static bool IsMatchedSlowSlotPhi(IOperand operand,
        Dictionary<LocalVariable,Instruction> definitions,
        IEnumerable<Instruction> matchedPhis,IEnumerable<IOperand> matchedSlots)
    {
        var phis=matchedPhis.ToArray();
        var slots=matchedSlots.OfType<LocalVariable>()
            .Where(definitions.ContainsKey).ToHashSet();
        if(phis.Length==0 || slots.Count==0)return false;
        var active=new HashSet<LocalVariable>();
        var sawInfo=false;var sawSlot=false;var sawPhi=false;var budget=256;
        bool Visit(IOperand value)
        {
            if(--budget<0 || value is not LocalVariable local)return false;
            if(slots.Contains(local)){sawSlot=true;return true;}
            if(!definitions.TryGetValue(local,out var definition))return false;
            if(definition is {OpCode:OpCode.Move,NativeReadSize:8}
                && IsMatchedInvokeDataInfo(local,definitions,phis))
            {sawInfo=true;return true;}
            if(!active.Add(local))return false;
            try
            {
                if(definition is {OpCode:OpCode.Move,Operands:[_,var source]})return Visit(source);
                if(definition.OpCode!=OpCode.Phi || definition.Operands.Count<3)return false;
                sawPhi=true;return definition.Operands.Skip(1).All(Visit);
            }
            finally{active.Remove(local);}
        }
        return Visit(operand) && sawPhi && sawInfo && sawSlot;
    }

    internal static bool TrimIgnoredMethodInfo(Instruction instruction)
    {
        if(instruction.OpCode is not (OpCode.Call or OpCode.CallVoid)
            || instruction.Operands[0] is not MethodAnalysisContext target
            || target.GenericParameters.Count!=0 || target.DeclaringType is null
            || target.DeclaringType.GenericParameters.Count!=0
            || target.DeclaringType is GenericInstanceTypeAnalysisContext
            || target is ConcreteGenericMethodAnalysisContext)return false;
        var explicitCount=(instruction.OpCode==OpCode.Call ? 2 : 1)
            +(target.IsStatic ? 0 : 1)+target.Parameters.Count;
        if(instruction.Operands.Count!=explicitCount+1)return false;
        // Never infer a signature from a raw register bank or trim missing args.
        if(target.AppContext.InstructionSet.CallingConventionResolver?.HasRawArgumentLayout(instruction,target.AppContext)==true)
            return false;
        var hidden=instruction.Operands[explicitCount];
        if(hidden is not (LocalVariable or RuntimeMethodInfoAnalysisContext)
            && hidden is not Immediate {Value:0})return false;
        instruction.RemoveOperandAt(explicitCount);
        return true;
    }

    internal static bool IsMatchedInvokeDataInfo(IOperand operand,Dictionary<LocalVariable,Instruction> definitions,
        IEnumerable<Instruction> matchedPhis)
    {
        // Do not globally strip metadata: other recovery passes use it even
        // when IL emission ignores it. Only a proven VirtualInvokeData+8 load
        // from THIS run's resolved interface lookup may be pruned here.
        return operand is LocalVariable local && Definition(definitions,local) is
            {OpCode:OpCode.Move,Operands:[_,MemoryOperand {Addend:8,Index:null,Scale:0,Base:LocalVariable pointer}]}
            && Definition(definitions,pointer) is {} phi && matchedPhis.Any(p=>ReferenceEquals(p,phi));
    }

    internal static bool IsMatchedLookupMetadataPhi(IOperand operand,
        Dictionary<LocalVariable, Instruction> definitions, Dictionary<Instruction, Block> homes,
        IEnumerable<Instruction> matchedPhis, System.Func<LocalVariable,bool>? ignoredNativeIncoming=null,
        System.Func<LocalVariable,bool>? knownMetadataLeaf=null)
    {
        // The slow interface path may set a caller's hidden MethodInfo register
        // to zero. Later ordinary joins retain that phi as a trailing hidden
        // argument to a known NON-generic managed call, keeping the whole lookup
        // alive. Accept only incoming MethodInfo/zero leaves, with an actual phi
        // in THIS matched lookup's merge. Never globally trim arbitrary metadata.
        var matched = matchedPhis.ToArray();
        var merges = matched.Where(homes.ContainsKey).Select(p => homes[p]).ToHashSet();
        if (merges.Count == 0) return false;
        var path = new HashSet<LocalVariable>();
        var sawIncoming = false; var sawIgnoredIncoming = false; var sawZero = false;
        var sawMerge = false; var sawMatchedInfo = false; var budget = 256;
        bool Visit(IOperand value)
        {
            if (--budget < 0) return false;
            // MetadataResolver can already have replaced the incoming load
            // with its exact metadata-backed MethodInfo operand. Follow that
            // proven value too; a plain type, address, injected method, or
            // method from a different application is not such evidence.
            if (value is RuntimeMethodInfoAnalysisContext info
                && (info.RepresentedMethod.Definition != null
                    || info.RepresentedMethod is ConcreteGenericMethodAnalysisContext concrete
                        && concrete.BaseMethodContext.Definition != null
                        && ReferenceEquals(info.AppContext, concrete.BaseMethodContext.AppContext))
                && ReferenceEquals(info.AppContext, info.RepresentedMethod.AppContext))
            { sawIncoming = true; return true; }
            if (value is Immediate { Value: 0 }) { sawZero = true; return true; }
            if (value is not LocalVariable local) return false;
            if (!definitions.TryGetValue(local, out var definition))
            {
                sawIncoming |= local.IsMethodInfo;
                if(local.IsMethodInfo)return true;
                // Only the exact hidden operand of a known non-generic call
                // may opt in. Its OTHER phi leaf must be a full MethodInfo
                // load from THIS proven lookup; no arbitrary dead phi, zero
                // route, parameter, field read or foreign lookup qualifies.
                var ignored=ignoredNativeIncoming?.Invoke(local)==true;
                sawIgnoredIncoming |= ignored;
                return ignored;
            }
            // Another ordinary join can combine the caller's incoming metadata
            // with MethodInfo loaded from THIS already resolved dispatch. This
            // remains metadata even when the join is outside the lookup merge.
            // A raw pointer/read, foreign lookup or partial load proves nothing.
            if (definition is { OpCode: OpCode.Move, NativeReadSize: 8 }
                && IsMatchedInvokeDataInfo(local, definitions, matched))
            { sawMatchedInfo = true; return true; }
            // A previous, independently resolved virtual call can leave its
            // MethodInfo half in this register. Require that exact typed native
            // slot/header read; arbitrary defined register values still reject.
            if(knownMetadataLeaf?.Invoke(local)==true)
            { sawIncoming=true; return true; }
            if (!path.Add(local)) return false;
            try
            {
                if (definition is { OpCode: OpCode.Move, Operands: [_, var source] }) return Visit(source);
                if (definition.OpCode != OpCode.Phi || definition.Operands.Count < 3 || !homes.TryGetValue(definition, out var home)) return false;
                sawMerge |= merges.Contains(home);
                return definition.Operands.Skip(1).All(Visit);
            }
            finally { path.Remove(local); }
        }
        return Visit(operand) && (sawIgnoredIncoming ? sawMatchedInfo
            : sawIncoming && (sawMatchedInfo || sawZero && sawMerge));
    }

    internal static bool IsKnownVTableMethodInfo(MethodAnalysisContext method,LocalVariable value,
        Dictionary<LocalVariable,Instruction> definitions)
    {
        if(method.AppContext.InstructionSet is not Cpp2IL.Core.InstructionSets.NewArmV8InstructionSet
            || !RuntimeMetadataLayout.IsVerifiedProfile(method.AppContext.UnityVersion)
            || method.AppContext.Binary.PointerSizeBytes!=8)return false;
        return IsKnownVTableMethodInfo(method,value,definitions,RuntimeMetadataLayout.For(method));
    }

    internal static bool IsKnownVTableMethodInfo(MethodAnalysisContext method,LocalVariable value,
        Dictionary<LocalVariable,Instruction> definitions,RuntimeMetadataLayout layout)
    {
        if(!layout.IsVerified64 || method.AppContext.Binary.PointerSizeBytes!=8
            || method.ControlFlowGraph is not {} cfg
            || !definitions.TryGetValue(value,out var load)
            || load is not {OpCode:OpCode.Move,NativeReadSize:8,
                Operands:[_,MemoryOperand {Base:LocalVariable {Type:RuntimeClassTypeAnalysisContext klassType} klass,
                    Index:null,Scale:0} memory]}
            || !definitions.TryGetValue(klass,out var header)
            || header is not {OpCode:OpCode.Move,NativeReadSize:8,
                Operands:[_,MemoryOperand {Base:LocalVariable receiver,Addend:0,Index:null,Scale:0}]}
            || receiver.Type is not {IsValueType:false} receiverType
            || receiverType is PointerTypeAnalysisContext or ByRefTypeAnalysisContext or RuntimeClassTypeAnalysisContext
            || !TrivialConstructorRecovery.SameType(receiverType,klassType.RepresentedType)
            || cfg.Instructions.Count(i=>ReferenceEquals(i.Destination,value))!=1
            || cfg.Instructions.Count(i=>ReferenceEquals(i.Destination,klass))!=1
            || !ForwardNullCheckRecovery.DefinitionDominates(cfg,header,load))return false;
        var offset=memory.Addend-layout.VTable-8;
        if(offset<0 || offset%16!=0 || offset/16>int.MaxValue)return false;
        var target=MetadataResolver.ResolveVTableSlot(method.AppContext,receiverType,(int)(offset/16));
        return target is {IsVirtual:true,IsStatic:false,GenericParameters.Count:0}
            && !target.ReturnType.HasAnyGenericParameters()
            && target.Parameters.All(p=>!p.ParameterType.HasAnyGenericParameters());
    }

    private static Instruction? ChaseCopies(Dictionary<LocalVariable, Instruction> definitions, LocalVariable local)
    {
        var visited = new HashSet<LocalVariable>();

        while (visited.Add(local))
        {
            if (Definition(definitions, local) is not { } definition)
                return null;

            if (definition is { OpCode: OpCode.Move, Operands: [_, LocalVariable source] })
            {
                local = source;
                continue;
            }

            return definition;
        }

        return null;
    }

    internal static MethodAnalysisContext? ResolveInterfaceSlot(TypeAnalysisContext declaringInterface, int slot)
    {
        if (declaringInterface is GenericInstanceTypeAnalysisContext genericInstance)
        {
            var baseMethod = genericInstance.GenericType.Methods.FirstOrDefault(m => m.Definition?.slot == slot);
            return baseMethod == null ? null : new ConcreteGenericMethodAnalysisContext(baseMethod, genericInstance.GenericArguments, []);
        }

        return declaringInterface.Methods.FirstOrDefault(m => m.Definition?.slot == slot);
    }

    private static bool RecoverSplitDispatches(MethodAnalysisContext method, ISILControlFlowGraph cfg, bool trace)
    {
        var layout = RuntimeMetadataLayout.For(method);
        if (trace) System.Console.Error.WriteLine($"INTERFACE SPLIT START vtable=0x{layout.VTable:X} verified={layout.IsVerified64}");
        if (!layout.IsVerified64 || layout.VTable != 0x130) return false;   // the 2019.4 shape (interface_offsets_count at +0x126)
        var any = false;
        for (var again = true; again;)
        {
            again = false;
            var definitions = new Dictionary<LocalVariable, Instruction>();
            var uses = new Dictionary<LocalVariable, int>();
            var homeBlock = new Dictionary<Instruction, Block>();
            foreach (var block in cfg.Blocks)
                foreach (var instruction in block.Instructions)
                {
                    homeBlock[instruction] = block;
                    if (instruction.Destination is LocalVariable destination) definitions[destination] = instruction;
                    foreach (var operand in instruction.Operands)
                        if (!ReferenceEquals(operand, instruction.Destination))
                            CountUses(operand, uses);
                }
            foreach (var block in cfg.Blocks.ToList())
                foreach (var dispatch in block.Instructions.ToList())
                {
                    if (dispatch.OpCode is not (OpCode.IndirectCall or OpCode.IndirectJump)) continue;
                    var targetLoad = dispatch.Operands[0] switch
                    {
                        MemoryOperand folded => folded,
                        LocalVariable target when Definition(definitions, target) is { OpCode: OpCode.Move, Operands: [_, MemoryOperand loaded] } => loaded,
                        _ => default(MemoryOperand?)
                    };
                    if (trace) System.Console.Error.WriteLine($"INTERFACE SPLIT CANDIDATE index={dispatch.Index} load={targetLoad} def={(targetLoad?.Base is LocalVariable dl ? Definition(definitions, dl)?.ToString() : "-")}");
                    if (targetLoad is not { Index: null, Scale: 0, Addend: 0, Base: LocalVariable invokeData }
                        || Definition(definitions, invokeData) is not { OpCode: OpCode.Call, Operands: [Immediate, LocalVariable, _, var interfaceArg, var slotArg, ..] } slowCall
                        || !homeBlock.TryGetValue(slowCall, out var slowBlock) || !ReferenceEquals(slowBlock, block))
                        continue;
                    if (ResolveDispatchInterface(interfaceArg, definitions) is not { } declaringInterface
                        || declaringInterface is RuntimeMethodInfoAnalysisContext
                        || !(declaringInterface is GenericInstanceTypeAnalysisContext { GenericType.IsInterface: true } || declaringInterface.IsInterface)
                        || ResolveDispatchOperand(slotArg, definitions) is not Immediate { Value: >= 0 and <= ushort.MaxValue } slotImmediate
                        || ResolveInterfaceSlot(declaringInterface, (int)slotImmediate.Value) is not { } resolved)
                    {
                        if (trace) System.Console.Error.WriteLine("INTERFACE SPLIT REJECT index=" + dispatch.Index);
                        continue;
                    }
                    // the helper's result may only feed this dispatch's [r] / [r+8] loads
                    var helperResult = (LocalVariable)slowCall.Operands[1];
                    var loads = block.Instructions.Where(i => i is { OpCode: OpCode.Move, Operands: [LocalVariable, MemoryOperand { Base: var b, Index: null }] } && ReferenceEquals(b, helperResult)).ToList();
                    if (uses.GetValueOrDefault(helperResult) != loads.Count || loads.Count is 0 or > 2)
                    { if (trace) System.Console.Error.WriteLine($"INTERFACE SPLIT USES index={dispatch.Index} uses={uses.GetValueOrDefault(helperResult)} loads={loads.Count}"); continue; }
                    // the lookup's count test: a predecessor of the slow block branching on [klass + 0x126]
                    var head = block.Predecessors.FirstOrDefault(p => p.Instructions.Any(i => i is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Addend: 0x126, Index: null }] })
                        && p.Instructions.LastOrDefault() is { OpCode: OpCode.ConditionalJump } && p.Successors.Count == 2);
                    if (head == null) { if (trace) System.Console.Error.WriteLine("INTERFACE SPLIT NO-HEAD index=" + dispatch.Index); continue; }

                    if (!RewriteDispatch(method, dispatch, block, new Match(resolved, slowCall, block, slowCall, helperResult), definitions))
                    { if (trace) System.Console.Error.WriteLine("INTERFACE SPLIT AGGREGATE index=" + dispatch.Index); continue; }
                    slowCall.OpCode = OpCode.Nop; slowCall.SetOperands();
                    var other = head.Successors.First(x => !ReferenceEquals(x, block));
                    cfg.RemoveEdge(head, other);
                    var terminator = head.Instructions[^1];
                    terminator.OpCode = OpCode.Jump; terminator.SetOperands(block);
                    head.CalculateBlockType();
                    cfg.RemoveUnreachableBlocks();
                    method.DominatorInfo = null;
                    if (trace) System.Console.Error.WriteLine($"INTERFACE SPLIT MATCHED index={dispatch.Index}: {resolved.FullName}");
                    any = again = true;
                    goto restart;
                }
            restart:;
        }
        return any;
    }

    private static void CountUses(IOperand operand, Dictionary<LocalVariable, int> uses)
    {
        switch (operand)
        {
            case LocalVariable local: uses[local] = uses.GetValueOrDefault(local) + 1; break;
            case MemoryOperand memory:
                if (memory.Base is { } b) CountUses(b, uses);
                if (memory.Index is { } x) CountUses(x, uses);
                break;
        }
    }

    private static int RegisterFloatLanes(MethodAnalysisContext target)
    {
        var floating = 0;
        foreach (var parameter in target.Parameters)
            if (Arm64HfaLayout.Fields(parameter.ParameterType) is { } lanes) floating = floating + lanes.Length <= 8 ? floating + lanes.Length : 8;
            else if (BaseCallingConventionResolver.IsFloatingPoint(parameter.ParameterType) && floating < 8) floating++;
        return floating;
    }

    // (gap-dispatch) the value the method wrote to the call's outgoing slot [sp + offset] (width bytes) last before the call: the
    // nearest write of that slot going back from the call through single-predecessor blocks, with no call in between (a callee
    // may reuse its argument area) - else unknown
    private static IOperand? OutgoingStackArgument(MethodAnalysisContext method, Instruction call, long offset, int width)
    {
        if (StackAnalyzer.OutgoingSlotName(call, offset) is not { } slot || method.ControlFlowGraph is not { } cfg) return null;
        var block = cfg.Blocks.FirstOrDefault(b => b.Instructions.Contains(call));
        var index = block?.Instructions.IndexOf(call) ?? -1;
        for (var hops = 0; block != null && hops < 16; hops++)
        {
            for (var i = index - 1; i >= 0; i--)
            {
                var instruction = block.Instructions[i];
                if (instruction.OpCode is OpCode.Call or OpCode.CallVoid or OpCode.IndirectCall or OpCode.IndirectJump) return null;
                if (instruction.Destination is LocalVariable { Register.Name: var name } written && name == slot)
                    return instruction.OpCode == OpCode.Move && instruction.NativeWriteSize == width ? written : null;
                // a write through the slot's address or a wider/narrower overlapping slot: not provable
                if (instruction.Operands.Any(o => o is AddressOf { Target: LocalVariable { Register.Name: var addressed } } && addressed == slot)) return null;
            }
            if (block.Predecessors.Count != 1) return null;
            block = block.Predecessors[0];
            index = block.Instructions.Count;
        }
        return null;
    }

    // false (and the dispatch left exactly as it was) when the arguments cannot be mapped: an HFA / 9..16-byte struct parameter
    // whose lanes are not provably this call's (MetadataResolver's virtual-call rule) or that the remap could not assemble
    private static bool RewriteDispatch(MethodAnalysisContext method, Instruction dispatch, Block block, Match match, Dictionary<LocalVariable, Instruction> definitions)
    {
        var resolved = match.Resolved;
        var callingConventions = resolved.AppContext.InstructionSet.CallingConventionResolver;
        var isTailCall = dispatch.OpCode == OpCode.IndirectJump;
        var originalOpCode = dispatch.OpCode;
        var originalOperands = dispatch.Operands.ToList();
        // (gap-verify r5) a float result comes back in V0: the V0 reads after the call name the value from before it (RandomWithWeight
        // .Lotto compared and subtracted a stale float instead of IHaveWeight.lotteryWeight) - rebound as for virtual calls
        var preCallV0 = MetadataResolver.PreCallV0(dispatch, resolved);
        var originalVirtual = dispatch.NativeVirtualDispatch;
        var originalStorage = dispatch.NativeReturnStorageSize;
        var wasRaw = callingConventions?.HasRawArgumentLayout(dispatch, resolved.AppContext) == true;
        // (gap-dispatch) float lanes of an HFA parameter (SetRotationVec(Vector3) in s0..s2): an earlier call's HFA return lane
        // is named as that call's result; every lane must be written after the last call before this one (else refused)
        if (resolved.Parameters.Any(p => Arm64HfaLayout.Fields(p.ParameterType) != null))
        {
            if (!wasRaw || dispatch.Operands.Count != 18) return false;
            var snapshot = dispatch.Operands.ToList();
            // the V lanes the parameters take in registers (AAPCS64: an HFA that does not fit goes wholly to the stack and
            // closes V0-V7; later floats follow it there) - stack-passed ones are read from the outgoing slots below
            var registerLanes = RegisterFloatLanes(resolved);
            LateHfaReturnRecovery.DefineRawCallLanes(method, dispatch, registerLanes,
                lane => !MetadataResolver.LaneWrittenSinceLastCall(method, dispatch, snapshot[2 + 8 + lane]));
            if (!Enumerable.Range(0, registerLanes).All(lane => MetadataResolver.LaneWrittenSinceLastCall(method, dispatch, dispatch.Operands[2 + 8 + lane])))
            {
                dispatch.SetOperands(originalOperands);
                return false;
            }
        }

        // an IndirectJump's return register operand is a stale use rather than a return slot, so rebuild from scratch
        if (isTailCall)
        {
            var operands = new List<IOperand> { resolved };

            if (!resolved.IsVoid)
                operands.Add(new LocalVariable("interfaceTailCallResult", callingConventions?.ReturnRegister(resolved) ?? new Register(null, "rax")));

            operands.AddRange(dispatch.Operands.Skip(2));
            dispatch.SetOperands(operands);
        }
        else
        {
            if (resolved.IsVoid)
                dispatch.RemoveOperandAt(1);
            // (2026-12-04 gap-boot r4) a target returning a large struct through X8 (the slot recorded before SSA): the result is
            // that slot's local, not X0 - as MetadataResolver does for virtual calls (gap-calls r10). CheckAttackMotionTimming's
            // `wazaParam = pViewSystem.GetWazaParam()` landed in an unused X0 local, the copy of the buffer read an unassigned one
            else if (callingConventions is Arm64CallingConventionResolver arm64 && arm64.ReturnsViaHiddenBuffer(resolved)
                && arm64.HiddenReturnBufferRegister(resolved)?.Name == "X8" && MetadataResolver.HiddenBufferLocal(method, dispatch) is { } bufferLocal
                && !(dispatch.Operands[1] is LocalVariable unusedResult && method.ControlFlowGraph!.Instructions
                    .Any(i => !ReferenceEquals(i, dispatch) && i.Operands.Any(o => MetadataResolver.Mentions(o, unusedResult)))))
            {
                dispatch.SetOperand(1, bufferLocal);
                dispatch.NativeReturnStorageSize = (int)arm64.ReturnStorageSize(resolved);
            }

            dispatch.SetOperand(0, resolved);
        }

        dispatch.OpCode = resolved.IsVoid ? OpCode.CallVoid : OpCode.Call;
        dispatch.NativeVirtualDispatch = true;
        // the caller lets an aggregate parameter be assembled into a typed temp (without it the call stayed raw and its
        // arguments were read one register each: SetRotationVec got the receiver and 0)
        callingConventions?.RemapRawArguments(dispatch, resolved, method, (offset, width) => OutgoingStackArgument(method, dispatch, offset, width));
        if (wasRaw && callingConventions!.HasRawArgumentLayout(dispatch, resolved.AppContext))
        {
            dispatch.OpCode = originalOpCode;
            dispatch.SetOperands(originalOperands);
            dispatch.NativeVirtualDispatch = originalVirtual;
            dispatch.NativeReturnStorageSize = originalStorage;
            return false;
        }

        if (preCallV0 != null && dispatch.OpCode == OpCode.Call) MetadataResolver.RebindFloatResult(method, dispatch, preCallV0);

        // name [phi+8] as the hidden MethodInfo param, like ResolveVirtualCalls. A tail call's target
        // register doubles as an argument slot, so a stale [phi] load can turn up as an argument too,
        // and gets a placeholder so the VirtualInvokeData pointer still dies.
        var assembly = resolved.DeclaringType?.DeclaringAssembly ?? method.DeclaringType?.DeclaringAssembly;
        for (var i = 1; i < dispatch.Operands.Count; i++)
        {
            if (dispatch.Operands[i] is not LocalVariable argument
                || Definition(definitions, argument) is not { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Index: null, Scale: 0, Base: LocalVariable loadBase } load] }
                || !ReferenceEquals(Definition(definitions, loadBase), match.InvokeDataPhi))
                continue;

            if (load.Addend == 8 && assembly != null)
                dispatch.SetOperand(i, new RuntimeMethodInfoAnalysisContext(resolved, assembly));
            else if (load.Addend == 0)
                dispatch.SetOperand(i, new Immediate(0));
        }

        if (isTailCall)
        {
            var returnOperands = !method.IsVoid && !resolved.IsVoid
                ? new List<IOperand> { dispatch.Operands[1] }
                : [];

            block.AddInstruction(new Instruction(-1, OpCode.Return, returnOperands));
            block.CalculateBlockType();
        }
        return true;
    }

    // Bailing here is fine, it just leaves the (already resolved) call with dead lookup around it
    private static void TryExciseLookup(ISILControlFlowGraph cfg, Match match, Dictionary<LocalVariable, Instruction> definitions, Dictionary<Instruction, Block> homeBlock,
        System.Action<string>? trace=null)
    {
        // (gen-mem) the trace lives in a thread static for the region walk only: a pool thread outlives the run
        DbgRegion = trace;
        try { ExciseLookup(cfg, match, definitions, homeBlock, trace); }
        finally { DbgRegion = null; }
    }

    private static void ExciseLookup(ISILControlFlowGraph cfg, Match match, Dictionary<LocalVariable, Instruction> definitions, Dictionary<Instruction, Block> homeBlock,
        System.Action<string>? trace)
    {
        var merge = match.Merge;

        if (!homeBlock.TryGetValue(match.SlowCall, out var slowBlock))
        { trace?.Invoke("slow-block"); return; }

        // (gap-dispatch) a one-input phi (the other edge was a removed check's throw path) is the klass load it copies
        var klassDefinition = Definition(definitions, match.KlassLocal);
        for (var hops = 0; hops < 8 && klassDefinition is { OpCode: OpCode.Phi, Operands: [_, LocalVariable only] }; hops++)
            klassDefinition = Definition(definitions, only);
        if (klassDefinition == null
            || !homeBlock.TryGetValue(klassDefinition, out var head) || head == merge)
        { trace?.Invoke("head-block"); return; }

        // (gap-eh round 5) a register the lookup never touches still gets a merge phi when several region blocks reach the merge
        // (a loop counter in x20): on the way from each entry every input is one value from outside the region - after the cut
        // the phi takes that value per entry (a copy when there is one entry)
        List<(Instruction Phi, LocalVariable[] Values)> carried = [];
        HashSet<Instruction> carriedPhis = [];
        List<Instruction> removable = [];
        bool MergePhisResolve(List<Block> entries, HashSet<Block> cut, bool quiet)
        {
            carried = [];
            if (merge.Predecessors.All(cut.Contains))
                foreach (var phi in merge.Instructions.Where(i => i.OpCode == OpCode.Phi && i.Destination is LocalVariable))
                    if (HeadValues(phi, merge, entries, cut, definitions, homeBlock) is { } values) carried.Add((phi, values));
            carriedPhis = carried.Select(c => c.Phi).ToHashSet();
            return DeadPhiClosure(cfg.Blocks.Where(b=>!cut.Contains(b)).SelectMany(b=>b.Instructions),
                    merge.Instructions.Where(i=>i.OpCode==OpCode.Phi && !carriedPhis.Contains(i)),out removable,quiet ? null : trace,StaleArgument)
                && !removable.Any(carriedPhis.Contains);
        }

        List<Block> heads;
        // (gap-dispatch) the klass block's cut can take in a value computed before the count test (a class-test select:
        // `item = button as AdventureNoteItem` in OnSelectItemScrollViewItem) whose merge phi then stays live: a smaller
        // dominating cut leaves it outside, where the phi carries it
        if (TryFindLookupRegion(cfg, head, merge, match.SlowCall, out head, out var region,
                (candidate, cut) => MergePhisResolve([candidate], cut, true))) heads = [head];
        else if (!TryFindMultiHeadRegion(cfg, merge, match.SlowCall, definitions, out heads, out region))
        { trace?.Invoke("closed-pure-region"); return; }

        if (!MergePhisResolve(heads, region, false))
        { trace?.Invoke("live-merge-phis"); return; }

        var removedLoads = removable.Where(i => i is { OpCode: OpCode.Move, Destination: LocalVariable, Operands: [_, MemoryOperand] })
            .ToDictionary(i => (LocalVariable)i.Destination!, i => ((MemoryOperand)i.Operands[1]).Addend);
        // the removed merge phis' values left as stale raw argument registers in later calls: zero
        var removedPhis = removable.Where(i => i is { OpCode: OpCode.Phi, Destination: LocalVariable }).Select(i => (LocalVariable)i.Destination!).ToHashSet();
        foreach (var consumer in cfg.Blocks.Where(b => !region.Contains(b)).SelectMany(b => b.Instructions))
            if (consumer.OpCode != OpCode.Phi)
                for (var i = 1; i < consumer.Operands.Count; i++)
                    if (consumer.Operands[i] is LocalVariable stale && removedPhis.Contains(stale) && StaleArgument(consumer, stale))
                        // a constant on every path (the slot clang may reuse as a later argument): that constant; else 0
                        consumer.SetOperand(i, SamePhiTerminal(stale, definitions) is Immediate same ? same : new Immediate(0));
        if (removedLoads.Count > 0)
        {
            var assembly = match.Resolved.DeclaringType?.DeclaringAssembly;
            foreach (var consumer in cfg.Blocks.Where(b => !region.Contains(b)).SelectMany(b => b.Instructions))
                for (var i = 1; i < consumer.Operands.Count; i++)
                    if (consumer.Operands[i] is LocalVariable value && removedLoads.TryGetValue(value, out var addend)
                        && StaleArgument(consumer, value))
                        consumer.SetOperand(i, addend == 8 && assembly != null
                            ? new RuntimeMethodInfoAnalysisContext(match.Resolved, assembly) : new Immediate(0));
        }

        foreach (var instruction in removable)
        {
            instruction.OpCode = OpCode.Nop;
            instruction.SetOperands();
        }

        foreach (var (phi, values) in carried)
        {
            if (values.Length == 1) phi.SetOperands(phi.Destination!, values[0]);
            else phi.SetOperands(new List<IOperand> { phi.Destination! }.Concat(values).ToList());
            if (values.Length == 1) phi.OpCode = OpCode.Move;
        }
        if (carried.Any(c => c.Values.Length == 1))
        {
            var copies = merge.Instructions.Where(i => carried.Any(c => ReferenceEquals(c.Phi, i)) && i.OpCode == OpCode.Move).ToList();
            foreach (var copy in copies) merge.Instructions.Remove(copy);
            var firstNonPhi = merge.Instructions.FindIndex(i => i.OpCode != OpCode.Phi);
            merge.Instructions.InsertRange(firstNonPhi < 0 ? merge.Instructions.Count : firstNonPhi, copies);
        }
        merge.Predecessors.RemoveAll(region.Contains);
        foreach (var entry in heads)
        {
            foreach (var successor in entry.Successors)
                successor.Predecessors.Remove(entry);
            entry.Successors.Clear();
            entry.Successors.Add(merge);

            var terminator = entry.Instructions[^1];
            if (terminator.OpCode is OpCode.Jump or OpCode.ConditionalJump)
            {
                terminator.OpCode = OpCode.Jump;
                terminator.SetOperands(merge);
            }
            else
                entry.AddInstruction(new Instruction(-1, OpCode.Jump, merge));

            entry.CalculateBlockType();
            merge.Predecessors.Add(entry);
        }

        foreach (var block in region)
        {
            foreach (var successor in block.Successors)
                successor.Predecessors.Remove(block);
            foreach (var predecessor in block.Predecessors)
                predecessor.Successors.Remove(block);

            block.Successors.Clear();
            block.Predecessors.Clear();
            cfg.Blocks.Remove(block);
        }
    }

    // The klass pointer can be loaded BEFORE a source-level branch and reused
    // by several independent interface lookups. Its defining block is then
    // not this lookup's entry. Choose a smaller DOMINATING closed cut, keeping
    // every instruction in its entry block and every original escape/effect
    // check. Never consume the intervening business branch or its callbacks.
    internal static bool TryFindLookupRegion(ISILControlFlowGraph cfg, Block klassHead, Block merge,
        Instruction slowCall, out Block head, out HashSet<Block> region,
        System.Func<Block, HashSet<Block>, bool>? accept = null)
    {
        head=klassHead;region=[];
        var slowBlock=cfg.Blocks.SingleOrDefault(b=>b.Instructions.Contains(slowCall));
        if(slowBlock==null)return false;
        bool Proved(Block candidate,out HashSet<Block> found) =>
            TryCollectRegion(cfg,candidate,merge,out found) && found.Contains(slowBlock)
            && RegionIsSideEffectFree(found,slowCall) && !AnyValueEscapes(cfg,found,merge)
            && (accept == null || accept(candidate, found));
        if(Proved(klassHead,out region))return true;
        if(cfg.Blocks.Count>256)return false;
        var dominance=new DominatorInfo(cfg);
        if(!dominance.Dominates(klassHead,merge))return false;
        var visited=new HashSet<Block>();var current=merge;
        while(dominance.ImmediateDominators.TryGetValue(current,out var parent)
            && parent!=null && visited.Add(parent))
        {
            current=parent;
            if(ReferenceEquals(current,klassHead))break;
            if(!dominance.Dominates(klassHead,current) || current.Instructions.Count==0
                || current.Instructions[^1].OpCode is not (OpCode.Jump or OpCode.ConditionalJump))continue;
            if(Proved(current,out var found)){head=current;region=found;return true;}
        }
        region=[];return false;
    }

    // (gap-eh round 5) a rotated loop enters one lookup from two places (before the loop and at its bottom), each with its own
    // `count = klass->interface_offsets_count; if (count == 0) slow else scan`: the region is everything from those tests to
    // the merge. Each entry is a block ending in such a test of a count it loads itself; the region is closed (entered only from
    // them, left only to the merge), holds the slow call, and has no effect or escaping value.
    private static bool TryFindMultiHeadRegion(ISILControlFlowGraph cfg, Block merge, Instruction slowCall,
        Dictionary<LocalVariable, Instruction> definitions, out List<Block> heads, out HashSet<Block> region)
    {
        heads = []; region = [];
        var slowBlock = cfg.Blocks.SingleOrDefault(b => b.Instructions.Contains(slowCall));
        if (slowBlock == null) return false;
        bool CountTest(Block block)
        {
            if (block.Successors.Count != 2 || block.Instructions.LastOrDefault() is not
                { OpCode: OpCode.ConditionalJump, Operands: [Block, LocalVariable flag] }) return false;
            var condition = flag;
            for (var n = 0; n < 6; n++)
            {
                if (Definition(definitions, condition) is not { } d || !block.Instructions.Contains(d)) return false;
                if (d is { OpCode: OpCode.Not or OpCode.Move, Operands: [_, LocalVariable inner] }) { condition = inner; continue; }
                if (d is not { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var a, var b] }) return false;
                var count = (a is Immediate { Value: 0 } ? b : b is Immediate { Value: 0 } ? a : null) as LocalVariable;
                return count != null && Definition(definitions, count) is { OpCode: OpCode.Move, NativeReadSize: 2,
                        Operands: [_, MemoryOperand { Index: null, Scale: 0, Addend: 0x126 }] } load
                    && block.Instructions.Contains(load);
            }
            return false;
        }
        var found = new HashSet<Block>(); var entries = new HashSet<Block>();
        var queue = new Queue<Block>(merge.Predecessors);
        while (queue.TryDequeue(out var block))
        {
            if (block == merge || block == cfg.EntryBlock || block == cfg.ExitBlock || found.Count > 64) return false;
            if (found.Contains(block) || entries.Contains(block)) continue;
            if (CountTest(block)) { entries.Add(block); continue; }
            found.Add(block);
            foreach (var predecessor in block.Predecessors) queue.Enqueue(predecessor);
        }
        if (entries.Count < 2 || !found.Contains(slowBlock)) return false;
        foreach (var block in found)
            if (block.Predecessors.Any(p => !found.Contains(p) && !entries.Contains(p))
                || block.Successors.Any(s => s != merge && !found.Contains(s))) return false;
        // an entry leaves only into the region (never straight to the merge: it would end up its predecessor twice)
        if (entries.Any(e => e.Successors.Any(s => !found.Contains(s)))) return false;
        if (!RegionIsSideEffectFree(found, slowCall) || AnyValueEscapes(cfg, found, merge)) return false;
        heads = entries.ToList(); region = found;
        return true;
    }

    // the value a merge phi has on the way from each entry: through the region's copies and phis, following only the edges
    // that way can take, one value from outside the region per entry (else null)
    private static LocalVariable[]? HeadValues(Instruction phi, Block merge, List<Block> heads, HashSet<Block> region,
        Dictionary<LocalVariable, Instruction> definitions, Dictionary<Instruction, Block> homeBlock)
    {
        var values = new LocalVariable[heads.Count];
        for (var h = 0; h < heads.Count; h++)
        {
            var head = heads[h];
            // the region blocks this entry reaches
            var reach = new HashSet<Block>(); var walk = new Queue<Block>(head.Successors.Where(region.Contains));
            while (walk.TryDequeue(out var r)) if (reach.Add(r)) foreach (var n in r.Successors.Where(region.Contains)) walk.Enqueue(n);
            LocalVariable? origin = null;
            var constants = new List<IOperand>();
            var seen = new HashSet<(LocalVariable, Block?)>();
            var pending = new Stack<LocalVariable>();
            for (var k = 1; k < phi.Operands.Count; k++)
                if (reach.Contains(merge.Predecessors[k - 1]))
                {
                    if (phi.Operands[k] is not LocalVariable input) return null;
                    pending.Push(input);
                }
            if (phi.Operands.Count - 1 != merge.Predecessors.Count) return null;
            while (pending.TryPop(out var current))
            {
                if (!seen.Add((current, null)) ) continue;
                if (seen.Count > 64) return null;
                var definition = Definition(definitions, current);
                if (definition == null || !homeBlock.TryGetValue(definition, out var home) || !region.Contains(home))
                {
                    // (gap-dispatch) copies of one SSA value are that value: the slow path reloads a spilled receiver from its
                    // stack slot after the helper call (x12 = stack_B8 before the lookup and again on the slow path)
                    if (origin != null && !ReferenceEquals(origin, current))
                    {
                        var root = CopyRoot(definitions, current, 0);
                        if (!ReferenceEquals(CopyRoot(definitions, origin, 0), root)) return null;
                        origin = root;
                        continue;
                    }
                    origin = current;
                    continue;
                }
                if (!reach.Contains(home)) continue;
                switch (definition)
                {
                    case { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] }: pending.Push(copied); break;
                    // (gap-dispatch) a constant the region rematerializes (fmov s7, wzr again after the slow helper call
                    // clobbered it): equal to an outside value holding the same constant
                    case { OpCode: OpCode.Move, Operands: [_, Immediate or FloatLiteral or DoubleLiteral] }:
                        constants.Add(definition.Operands[1]);
                        break;
                    case { OpCode: OpCode.Phi }:
                        if (definition.Operands.Count - 1 != home.Predecessors.Count) return null;
                        for (var k = 1; k < definition.Operands.Count; k++)
                        {
                            var from = home.Predecessors[k - 1];
                            if (!ReferenceEquals(from, head) && !reach.Contains(from)) continue;
                            if (definition.Operands[k] is LocalVariable l) pending.Push(l); else return null;
                        }
                        break;
                    default: return null;
                }
            }
            if (origin == null || ReferenceEquals(origin, phi.Destination)) return null;
            if (constants.Count > 0
                && !(Definition(definitions, CopyRoot(definitions, origin, 0)) is { OpCode: OpCode.Move, Operands: [_, var outside] }
                     && constants.All(c => c.Equals(outside))))
                return null;
            values[h] = origin;
        }
        return values;
    }

    // The region has to be closed, so nothing else may enter or leave it
    [System.ThreadStatic] internal static System.Action<string>? DbgRegion;
    private static bool TryCollectRegion(ISILControlFlowGraph cfg, Block head, Block merge, out HashSet<Block> region)
    {
        region = [];

        var queue = new Queue<Block>(merge.Predecessors);

        while (queue.Count > 0)
        {
            var block = queue.Dequeue();

            if (block == head)
                continue;

            if (block == merge || block == cfg.EntryBlock || block == cfg.ExitBlock || region.Count > 64)
            { DbgRegion?.Invoke($"collect-hit {block.ID} merge={merge.ID} entry={block==cfg.EntryBlock} count={region.Count}"); return false; }

            if (!region.Add(block))
                continue;

            foreach (var predecessor in block.Predecessors)
                queue.Enqueue(predecessor);
        }

        if (region.Count == 0)
            return false;

        var collected = region;
        foreach (var block in collected)
        {
            if (block.Predecessors.Any(p => p != head && !collected.Contains(p)))
            { DbgRegion?.Invoke($"foreign-pred {block.ID} <- {string.Join(",",block.Predecessors.Where(p => p != head && !collected.Contains(p)).Select(p=>p.ID))} head={head.ID}"); return false; }
            if (block.Successors.Any(s => s != merge && !collected.Contains(s)))
            { DbgRegion?.Invoke($"foreign-succ {block.ID} -> {string.Join(",",block.Successors.Where(s => s != merge && !collected.Contains(s)).Select(p=>p.ID))}"); return false; }
        }

        // we rewrite the head's terminator, so it can't branch anywhere else
        return head.Successors.All(s => s == merge || collected.Contains(s));
    }

    private static bool RegionIsSideEffectFree(HashSet<Block> region, Instruction slowCall)
    {
        foreach (var block in region)
        {
            foreach (var instruction in block.Instructions)
            {
                if (ReferenceEquals(instruction, slowCall))
                    continue;

                var harmless = instruction.OpCode switch
                {
                    OpCode.Nop or OpCode.Jump or OpCode.ConditionalJump or OpCode.Phi => true,
                    OpCode.NumericConvert => instruction is { NativeFloatingPointSize: 0,
                        Operands: [LocalVariable, TypeAnalysisContext { FullName: "System.UInt32" or "System.UInt64" },
                            TypeAnalysisContext { FullName: "System.UInt32" }, LocalVariable] },
                    OpCode.Move or OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide or OpCode.Modulo
                        or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.And or OpCode.Or or OpCode.Xor
                        or OpCode.Not or OpCode.Negate
                        or (>= OpCode.CheckEqual and <= OpCode.CheckLessOrEqual)
                        => instruction.Destination is LocalVariable,
                    _ => false,
                };

                if (!harmless)
                { DbgRegion?.Invoke($"effect {block.ID}: {instruction}"); return false; }
            }
        }

        return true;
    }

    // Merge phis are exempt, their deadness gets checked separately
    private static bool AnyValueEscapes(ISILControlFlowGraph cfg, HashSet<Block> region, Block merge)
    {
        var regionDefs = new HashSet<LocalVariable>();
        foreach (var block in region)
            foreach (var instruction in block.Instructions)
                // (2026-12-04 gap-boot) not an EH shadow slot (NativeTryRegions.ShadowFixUps): only the handler reads one (its
                // copy-back, and the try marker's address of it), and only as stored before the protected call that threw - the
                // region's store is the shadow of its slow-path call, which goes with the region; every protected call left
                // stores its own shadow first (FieldConnector.SetupOperation: the inlined IDisposable lookup of `using (sw)`)
                if (instruction.Destination is LocalVariable destination && !NativeTryRegions.IsShadowSlot(destination))
                    regionDefs.Add(destination);

        foreach (var block in cfg.Blocks)
        {
            if (region.Contains(block))
                continue;

            foreach (var instruction in block.Instructions)
            {
                if (instruction.OpCode == OpCode.Phi && block == merge)
                    continue;

                if (Uses(instruction, regionDefs))
                { DbgRegion?.Invoke($"escape {block.ID}: {instruction}"); return true; }
            }
        }

        return false;
    }

    // They may only feed loads off the VirtualInvokeData pointer, which must themselves be dead
    // (BDSP 2026-11-30) uses inside the lookup region do not count: they go with it. In a loop, a merge phi of a stale argument
    // register flows back into the NEXT iteration's slow-path call (it passes x3.. through untouched) - dead once excised.
    private static bool MergePhisAreDead(ISILControlFlowGraph cfg, Block merge, HashSet<Block> region, out List<Instruction> removable,
        System.Action<string>? trace=null)
        => DeadPhiClosure(cfg.Blocks.Where(b=>!region.Contains(b)).SelectMany(b=>b.Instructions),
                          merge.Instructions.Where(i=>i.OpCode==OpCode.Phi),out removable,trace,StaleArgument);

    // a call that lists the value only as a raw argument register: the invoke data's MethodInfo* (or method pointer) left in
    // x1..x7 by the dispatch and passed along by later calls' raw register lists. Never the call target or its result.
    internal static bool StaleArgument(Instruction consumer, LocalVariable value)
        => consumer.OpCode is OpCode.Call or OpCode.CallVoid or OpCode.IndirectCall or OpCode.IndirectJump
            && !ReferenceEquals(consumer.Destination, value) && consumer.Operands.Count > 1
            && !ReferenceEquals(consumer.Operands[0], value)
            && !(consumer.OpCode is OpCode.Call or OpCode.IndirectCall && ReferenceEquals(consumer.Operands[1], value))
            && !consumer.Operands.Any(o => o is not LocalVariable && UsedLocalsOf(o).Contains(value));

    private static IEnumerable<LocalVariable> UsedLocalsOf(IOperand operand) => OperandLocals(operand);

    internal static bool DeadPhiClosure(IEnumerable<Instruction> instructions, IEnumerable<Instruction> roots,
        out List<Instruction> removable, System.Action<string>? trace=null,
        System.Func<Instruction, LocalVariable, bool>? argumentUse=null)
    {
        removable = [];
        var all=instructions.ToArray();
        var useSites = new Dictionary<LocalVariable, List<Instruction>>();
        foreach (var instruction in all)
        {
            foreach (var used in UsedLocals(instruction))
            {
                if (!useSites.TryGetValue(used, out var sites)) useSites[used] = sites = [];
                sites.Add(instruction);
            }
        }
        var definitions=all.Where(i=>i.Destination is LocalVariable)
            .GroupBy(i=>(LocalVariable)i.Destination!).ToDictionary(g=>g.Key,g=>g.Count());
        var queue=new Queue<Instruction>(roots);
        var proved=new HashSet<Instruction>();
        while (queue.TryDequeue(out var phi))
        {
            if (!proved.Add(phi))continue;
            if (phi.OpCode!=OpCode.Phi || phi.Destination is not LocalVariable phiDest
                || definitions.GetValueOrDefault(phiDest)!=1)
                return false;
            foreach (var use in useSites.TryGetValue(phiDest, out var phiUses) ? phiUses : [])
            {
                // Phi-only use chains and cycles are pure. Traverse ALL their
                // consumers; any real use aborts before anything is modified.
                if (use.OpCode==OpCode.Phi) { queue.Enqueue(use); continue; }
                // (BDSP 2026-12-02) a later call listing the merged value only as a stale raw argument register (the slot or
                // interface class left in x1/x2 by the lookup, carried in the next call's register list): not observable -
                // the excision zeroes it there
                if (argumentUse != null && argumentUse(use, phiDest)) continue;
                if (use is not { OpCode: OpCode.Move, Operands: [LocalVariable loaded, MemoryOperand] }
                    || definitions.GetValueOrDefault(loaded)!=1
                    || (useSites.TryGetValue(loaded, out var loadUses)
                        && loadUses.Any(consumer=>consumer.OpCode!=OpCode.Phi
                            && !(argumentUse != null && argumentUse(consumer, loaded)))))
                {
                    trace?.Invoke("phi-use:"+phiDest+":"+use);
                    if(use.Destination is LocalVariable result && useSites.TryGetValue(result,out var consumers))
                        foreach(var consumer in consumers)trace?.Invoke("loaded-use:"+result+":"+consumer);
                    return false;
                }
                // Stale native argument registers can carry a lookup load into
                // later metadata phis. A load whose ONLY consumers are phis is
                // not observable yet: prove their entire closure too. Never
                // ignore a return, comparison, copy, call, store or second load.
                if(useSites.TryGetValue(loaded,out var downstream))
                    foreach(var consumer in downstream)
                        if(consumer.OpCode==OpCode.Phi)queue.Enqueue(consumer);
                proved.Add(use);
            }
        }
        removable=proved.ToList();
        return true;
    }

    private static bool Uses(Instruction instruction, HashSet<LocalVariable> candidates)
        => UsedLocals(instruction).Any(candidates.Contains);

    internal static IEnumerable<LocalVariable> UsedLocals(Instruction instruction)
    {
        for (var i = 0; i < instruction.Operands.Count; i++)
        {
            if (instruction.Operands[i] is LocalVariable
                && ReferenceEquals(instruction.Operands[i], instruction.Destination))
                continue;

            foreach (var local in OperandLocals(instruction.Operands[i]))yield return local;
        }
    }

    private static IEnumerable<LocalVariable> OperandLocals(IOperand operand)
    {
        switch (operand)
        {
            case LocalVariable local:yield return local;break;
            case AddressOf address:
                foreach(var local in OperandLocals(address.Target))yield return local;
                break;
            case MemoryOperand memory:
                if(memory.Base!=null)foreach(var local in OperandLocals(memory.Base))yield return local;
                if(memory.Index!=null)foreach(var local in OperandLocals(memory.Index))yield return local;
                break;
            case FieldReference field:
                yield return field.Local;
                if(field.Parent!=null)foreach(var local in OperandLocals(field.Parent))yield return local;
                break;
            case ArrayAccess access:
                yield return access.Array;
                foreach(var local in OperandLocals(access.Index))yield return local;
                break;
            case ArrayLength length:yield return length.Array;break;
        }
    }
}
