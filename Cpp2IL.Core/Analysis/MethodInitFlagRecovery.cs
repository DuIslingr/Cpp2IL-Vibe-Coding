using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (BDSP 2026-11-30) IL2CPP's per-method metadata guard, `if (!s_Il2CppMethodInitialized) { initialize_method(..); flag = true; }`,
// inlined into a caller's body mid-method, with clang duplicating the following business code into both arms (so the guard is no
// "init region rejoining the main path" the guard remover can excise). Both arms compute the same managed result - the native
// takes the initialized arm on every call after the first - so take it always: the branch on the flag byte becomes a jump to
// the initialized arm, and the init arm (metadata init, flag store, class-init checks, the duplicated code) goes unreachable.
// Fingerprint, not an address range: the flag is a byte at a fixed address, tested for bit 0, and the other arm stores 1 to that
// same byte in a block only it reaches.
public static class MethodInitFlagRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.AppContext.InstructionSet is not InstructionSets.NewArmV8InstructionSet
            || !RuntimeMetadataLayout.IsVerifiedProfile(method.AppContext.UnityVersion)
            || method.ControlFlowGraph is not { } cfg) return 0;
        // The flag store's address is a constant, or (BDSP) a register holding the flag's page plus an offset
        // (adrp x21, page; ...; strb w8, [x21, #off]) - the register defined once, by that constant.
        // (gap-memory r19) several definitions are fine when every one sets the same page (MessageFormatter.FormatMessage: x26 =
        // the flag page re-set on each path that reaches the inlined guard, typed Int32 by its other uses)
        static long? PageValue(Instruction i) => i switch
        {
            { OpCode: OpCode.Move, Operands: [_, Immediate { Value: > 0 } page] } => page.Value,
            // (gap-e2e) or page + offset left as an add of two immediates (adrp x8, page; add x8, x8, #0x654; strb w21, [x8]:
            // SessionConnector.GetAllSessionProperty)
            { OpCode: OpCode.Add, Operands: [_, Immediate { Value: > 0 } a, Immediate { Value: >= 0 and < 0x1000 } b] } => a.Value + b.Value,
            _ => null,
        };
        // (gap-battlelogic r2) ...or copies of such locals around a loop (Handler.Waza.common_GuardUpByPokeType: x20 = the page on the
        // way in, `mov x20, x23` beside it on the back edge - v233 = page | v163, v163 = v233)
        var constants = ConstantWeb(cfg, PageValue);
        // (BDSP) ...or the flag's address loaded from a GOT slot (ldr x20, [got]; ldrb w8, [x20]; ...; strb w8, [x20]):
        // keyed as the negated slot address - every load of that slot yields the same flag.
        // (several definitions are fine when every one loads the SAME slot: clang's two copies of the guard merged)
        var slots = cfg.Instructions.Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!)
            .Where(g => g.All(i => i is { OpCode: OpCode.Move, NativeReadSize: 8, Operands: [_, MemoryOperand { Base: null, Index: null, Addend: > 0 }] })
                && g.Select(i => ((MemoryOperand)i.Operands[1]).Addend).Distinct().Count() == 1)
            .ToDictionary(g => g.Key, g => ((MemoryOperand)g.First().Operands[1]).Addend);
        // ...and locals that only ever copy such a slot pointer (phi copies after SSA, possibly in a cycle: v105 = [slot] or
        // v115; v115 = v105). Optimistic: every local defined only by slot loads / copies, then drop any whose copy sources
        // are not all the same slot, until stable.
        var candidates = cfg.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .Where(g => g.All(d => d is { OpCode: OpCode.Move, NativeReadSize: 8, Operands: [_, MemoryOperand { Base: null, Index: null, Addend: > 0 }] }
                or { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, LocalVariable] }))
            .ToDictionary(g => g.Key, g => g.ToList());
        var value = new Dictionary<LocalVariable, long>(slots);
        for (var changed2 = true; changed2;)
        {
            changed2 = false;
            foreach (var (local, list) in candidates)
            {
                if (value.ContainsKey(local)) continue;
                foreach (var d in list)
                    if (d.Operands[1] is MemoryOperand m) { value[local] = m.Addend; changed2 = true; break; }
                    else if (d.Operands[1] is LocalVariable src && value.TryGetValue(src, out var v)) { value[local] = v; changed2 = true; break; }
            }
        }
        for (var removed = true; removed;)
        {
            removed = false;
            foreach (var (local, list) in candidates)
            {
                if (!value.TryGetValue(local, out var mine)) continue;
                if (list.All(d => d.Operands[1] is MemoryOperand m ? m.Addend == mine
                        : d.Operands[1] is LocalVariable src && value.TryGetValue(src, out var v) && v == mine)) continue;
                value.Remove(local); removed = true;
            }
        }
        foreach (var (local, v) in value) slots[local] = v;
        long Key(MemoryOperand memory) => memory switch
        {
            { Base: null, Index: null, Addend: var a } => a,
            { Base: LocalVariable page, Index: null, Addend: var a } when constants.TryGetValue(page, out var p) => p + a,
            { Base: LocalVariable pointer, Index: null, Addend: 0 } when slots.TryGetValue(pointer, out var slot) => -slot,
            _ => 0,
        };
        long StoreAddress(Instruction store) => store.Operands[0] is MemoryOperand memory ? Key(memory) : 0;
        // the stored 1 may be a register set once to 1 (mov w8, #1; strb w8, [x20])
        // (gap-e2e) every definition the constant 1 (a callee-saved w27 = 1 set on two ways in: EffectManager OpLoad MoveNext)
        // (gap-battlelogic r2) or a copy of such a local (the loop-carried w23 = 1 of common_GuardUpByPokeType)
        var ones = ConstantWeb(cfg, d => d is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 1 }] } ? 1 : null)
            .Keys.ToHashSet();
        var stores = cfg.Instructions.Where(i => i is { OpCode: OpCode.Move, Operands: [MemoryOperand, var one] }
            && (one is Immediate { Value: 1 } || one is LocalVariable oneLocal && ones.Contains(oneLocal))
            && StoreAddress(i) != 0).ToArray();
        if (stores.Length == 0) return 0;
        var changes = 0;
        // (BDSP fork) every guard first: several tests of one flag may share the init arm (a re-test later in the method
        // jumping to the same init block) - the arm is then taken by none of them
        var found = new List<(Block Guard, Instruction Jump, Block Init, Block Initialized, long Address)>();
        foreach (var guard in cfg.Blocks.ToArray())
        {
            if (!cfg.Blocks.Contains(guard) || guard.Successors.Count != 2 || guard.Successors.Distinct().Count() != 2
                || guard.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump, Operands: [Block taken, LocalVariable condition] } jump)
                continue;
            var defs = cfg.Instructions.Where(i => i.Destination is LocalVariable)
                .GroupBy(i => (LocalVariable)i.Destination!).Where(g => g.Count() == 1).ToDictionary(g => g.Key, g => g.Single());
            // condition -> (flag & 1) ==/!= 0, through Nots and copies
            var whenTrue = true; IOperand c = condition; Instruction? compare = null; var seen = new HashSet<LocalVariable>();
            while (c is LocalVariable l && seen.Add(l) && defs.TryGetValue(l, out var d))
            {
                if (d is { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] }) { c = copied; continue; }
                if (d is { OpCode: OpCode.Not, Operands: [_, LocalVariable inner] }) { whenTrue = !whenTrue; c = inner; continue; }
                compare = d; break;
            }
            // (gap-e2e) or the byte compared with 1 (`ldrb w10, [flag]; cmp w10, #1; b.ne init`: AudioInstance.Stop)
            if (compare is not { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, LocalVariable masked, Immediate { Value: 0 or 1 } against] }
                || !defs.TryGetValue(masked, out var and)) continue;
            // (flag & 1) == 0 (tbz), or the whole byte == 0 (cbz w8 after ldrb: the flag is only ever 0 or 1)
            IOperand flagValue;
            if (and is { OpCode: OpCode.And, Operands: [_, var masked1, Immediate { Value: 1 }] }) flagValue = masked1;
            else if (and is { OpCode: OpCode.Move, NativeReadSize: 1, Operands: [_, MemoryOperand] }) flagValue = masked;
            else continue;
            MemoryOperand? flag = flagValue is MemoryOperand direct ? direct : null;
            if (flag == null && flagValue is LocalVariable loaded && defs.TryGetValue(loaded, out var load)
                && load is { OpCode: OpCode.Move, NativeReadSize: 1, Operands: [_, MemoryOperand m] }) flag = m;
            if (flag is not { } flagMemory || Key(flagMemory) is var address && address == 0) continue;
            // the arm the jump takes when the flag is clear is the init arm
            var notSetWhenTrue = (compare.OpCode == OpCode.CheckEqual) == (against.Value == 0);
            var init = notSetWhenTrue == whenTrue ? taken : guard.Successors.First(b => !ReferenceEquals(b, taken));
            var initialized = guard.Successors.First(b => !ReferenceEquals(b, init));
            found.Add((guard, jump, init, initialized, address));
        }
        foreach (var (guard, jump, init, initialized, address) in found)
        {
            if (!cfg.Blocks.Contains(guard) || !cfg.Blocks.Contains(init) || !guard.Successors.Contains(init)) continue;
            // the fingerprint: the init arm sets this very flag, in a block only it reaches; every way into the arm is a
            // guard of this flag taking it as the clear side
            var dominance = new DominatorInfo(cfg);
            if (!init.Predecessors.All(p => found.Any(f => ReferenceEquals(f.Guard, p) && ReferenceEquals(f.Init, init) && f.Address == address))
                || !stores.Any(s => StoreAddress(s) == address
                    && cfg.Blocks.FirstOrDefault(b => b.Instructions.Contains(s)) is { } home
                    && (dominance.Dominates(init, home) || SharedInitStore(cfg, found.Where(f => f.Address == address).Select(f => (f.Guard, f.Init)).ToList(), init, home))))
                continue;
            jump.OpCode = OpCode.Jump;
            jump.SetOperands(initialized);
            cfg.RemoveEdge(guard, init);
            guard.CalculateBlockType();
            changes++;
        }
        if (changes > 0) cfg.RemoveUnreachableBlocks();
        if (changes > 0) DeadCodeEliminator.Run(cfg);
        // (gap-e2e) a guard whose clear arm is the shared store block itself qualifies only once the other guards' arms into
        // that block are gone: again until nothing changes
        if (changes > 0) changes += Run(method);
        return changes;
    }

    // (gap-e2e) several guards of one inlined callee's flag whose clear arms (phi copies only) meet in ONE flag-store block
    // (BOPokemon.UpdateAnimSpeed: three copies of the inlined guard, store block preds 62, 84, 122): no single arm dominates the
    // store, but the arms together do - every path from the entry to it takes the clear side of a guard of this flag - and this
    // arm reaches it
    private static bool SharedInitStore(Graphs.ISILControlFlowGraph cfg, List<(Block Guard, Block Init)> guards, Block init, Block home)
    {
        // the clear arms (the store block itself may be one: a guard jumping straight to it) and the guard -> store edges
        var arms = guards.Select(g => g.Init).Where(b => !ReferenceEquals(b, home)).ToHashSet();
        var direct = guards.Where(g => ReferenceEquals(g.Init, home)).Select(g => g.Guard).ToHashSet();
        bool Reaches(Block from, bool blocking)
        {
            var seen = new HashSet<Block>(); var work = new Stack<Block>(); work.Push(from);
            while (work.Count > 0)
            {
                var b = work.Pop();
                if (!seen.Add(b)) continue;
                if (blocking && arms.Contains(b)) continue;
                foreach (var next in b.Successors)
                {
                    if (ReferenceEquals(next, home)) { if (!(blocking && direct.Contains(b))) return true; continue; }
                    work.Push(next);
                }
            }
            return false;
        }
        return Reaches(init, false) && !Reaches(cfg.EntryBlock, true);
    }

    // locals whose every definition is a constant definition (value) or a plain copy of another such local, all with one value
    // (optimistic: assume every candidate, drop any with a disagreeing or unknown source, until stable)
    private static Dictionary<LocalVariable, long> ConstantWeb(ISILControlFlowGraph cfg, System.Func<Instruction, long?> value)
    {
        var groups = cfg.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .Where(g => g.All(d => value(d) != null || d is { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, LocalVariable] }))
            .ToDictionary(g => g.Key, g => g.ToList());
        var result = new Dictionary<LocalVariable, long>();
        foreach (var (local, list) in groups)
        {
            var direct = list.Select(value).Where(v => v != null).Distinct().ToList();
            if (direct.Count == 1) result[local] = direct[0]!.Value;
        }
        // copies only: take a source's value
        for (var grew = true; grew;)
        {
            grew = false;
            foreach (var (local, list) in groups)
                if (!result.ContainsKey(local))
                    foreach (var d in list)
                        if (d.Operands[1] is LocalVariable src && result.TryGetValue(src, out var v)) { result[local] = v; grew = true; break; }
        }
        for (var removed = true; removed;)
        {
            removed = false;
            foreach (var (local, list) in groups)
            {
                if (!result.TryGetValue(local, out var mine)) continue;
                if (list.All(d => value(d) is { } c ? c == mine : d.Operands[1] is LocalVariable src && result.TryGetValue(src, out var v) && v == mine)) continue;
                result.Remove(local); removed = true;
            }
        }
        return result;
    }
}
