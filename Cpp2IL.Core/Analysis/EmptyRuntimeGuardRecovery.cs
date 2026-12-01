using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// Known init calls can disappear before argument trimming makes the remaining
// init region empty. This pass removes no call or application operation: it
// only collapses the now-empty, reconverging native class-flag branch.
public static class EmptyRuntimeGuardRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        // (BDSP fork) any verified profile; the class-flag offsets come from its layout
        if (method.AppContext.Binary.PointerSizeBytes != 8
            || !RuntimeMetadataLayout.IsVerifiedProfile(method.AppContext.UnityVersion)) return 0;
        var requested = System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_EMPTY_GUARD_RVAS");
        var trace = requested != null && requested.Split(',').Any(r => string.Equals(r.Trim(),
            method.UnderlyingPointer.ToString("X"), System.StringComparison.OrdinalIgnoreCase));
        return RecoverToFixedPoint(method.ControlFlowGraph!, trace ? System.Console.WriteLine : null, RuntimeMetadataLayout.For(method).InitializedFlag);
    }

    public static int RecoverToFixedPoint(ISILControlFlowGraph cfg, System.Action<string>? trace = null, long initializedFlag = 0x126)
    {
        var count=0;
        var changed=true;
        while(changed)
        {
            changed=false;
            foreach(var guard in cfg.Blocks.ToArray())
            {
                if(!cfg.Blocks.Contains(guard))continue;
                trace?.Invoke("EMPTY_GUARD_BEFORE " + guard);
                var recovered=TryRecover(cfg,guard,initializedFlag);
                trace?.Invoke("EMPTY_GUARD_RESULT " + guard.ID + " " + recovered);
                if(recovered){count++;changed=true;}
            }
            // Collapsing a later flag test can make earlier branch-local class
            // pointer copies dead. Reconsider only after proven dead code is
            // removed; every successful rewrite removes at least one block.
            if(changed)DeadCodeEliminator.Run(cfg);
        }
        return count;
    }

    public static bool TryRecover(ISILControlFlowGraph cfg, Block guard, long initializedFlag = 0x126)
    {
        // (BDSP 2026-11-30) a flag test whose two edges already reach the same block (its empty arm was folded away): a jump
        if (guard.Instructions.LastOrDefault() is { OpCode: OpCode.ConditionalJump, Operands: [Block only, LocalVariable] } same
            && guard.Successors.Count > 0 && guard.Successors.All(b => ReferenceEquals(b, only))
            && FlagTest(cfg, guard, initializedFlag))
        {
            same.OpCode = OpCode.Jump; same.SetOperands(only);
            guard.Successors.Clear(); guard.Successors.Add(only);
            only.Predecessors.RemoveAll(p => ReferenceEquals(p, guard)); only.Predecessors.Add(guard);
            guard.CalculateBlockType();
            return true;
        }
        if (guard.BlockType != BlockType.TwoWay || guard.Successors.Count != 2
            || guard.Instructions.LastOrDefault() is not
                { OpCode: OpCode.ConditionalJump, Operands: [Block destination, LocalVariable predicate] }
            || !guard.Successors.Contains(destination)) return false;
        var tests = guard.Instructions.Where(i => ReferenceEquals(i.Destination, predicate)).ToArray();
        // (BDSP 2026-11-30) through boolean Nots in the guard: the collapse below tries both arms, so polarity is irrelevant
        for (var hops = 0; hops < 4 && tests is [{ OpCode: OpCode.Not, Operands: [_, LocalVariable inverted] }]; hops++)
            tests = guard.Instructions.Where(i => ReferenceEquals(i.Destination, inverted)).ToArray();
        if (tests.Length != 1 || tests[0] is not
            { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, LocalVariable masked, Immediate { Value: 0 }] }) return false;
        var masks = guard.Instructions.Where(i => ReferenceEquals(i.Destination, masked)).ToArray();
        if (masks.Length != 1 || masks[0] is not
            { OpCode: OpCode.And, Operands: [_, var flagValue, Immediate mask] }
            || RuntimeClassFlagSnapshot.Resolve(cfg,guard,masks[0],flagValue) is not
                MemoryOperand { Base: LocalVariable { Type: RuntimeClassTypeAnalysisContext }, Index: null, Scale: 0 } flag
            || !((flag.Addend == initializedFlag && mask.Value == 1) || (flag.Addend == initializedFlag + 1 && mask.Value == 2)
                // (BDSP 2026-11-30) has_cctor read as bit 9 of the 16-bit word at the initialized flag (ldrh; tbz #9)
                || (flag.Addend == initializedFlag && mask.Value == 0x200))) return false;
        return Collapse(cfg, guard, guard.Successors[0], guard.Successors[1])
            || Collapse(cfg, guard, guard.Successors[1], guard.Successors[0]);
    }

    // (BDSP 2026-11-30) an out-of-SSA copy between two locals that only ever hold the same metadata constant (the class the
    // guard tests, rematerialised on both paths): a no-op on the arm, so the arm is still empty
    private static bool SameConstantCopy(ISILControlFlowGraph cfg, Block guard, Instruction i)
    {
        if (i is not { OpCode: OpCode.Move, Operands: [LocalVariable to, LocalVariable from] }
            || Constant(cfg, to) is not { } a || !TrivialConstructorRecovery.SameType(a, Constant(cfg, from))) return false;
        // `to` already holds it on the way in: another definition in the guard or a block dominating it
        var dominance = new DominatorInfo(cfg);
        return cfg.Blocks.Any(b => (ReferenceEquals(b, guard) || dominance.Dominates(b, guard))
            && b.Instructions.Any(x => !ReferenceEquals(x, i) && ReferenceEquals(x.Destination, to)));
    }

    private static TypeAnalysisContext? Constant(ISILControlFlowGraph cfg, LocalVariable local)
    {
        TypeAnalysisContext? value = null;
        var seen = new HashSet<LocalVariable>(); var pending = new Stack<LocalVariable>(); pending.Push(local);
        while (pending.TryPop(out var l))
        {
            if (!seen.Add(l)) continue;
            if (seen.Count > 8) return null;
            foreach (var d in cfg.Instructions.Where(x => ReferenceEquals(x.Destination, l)))
            {
                if (d is { OpCode: OpCode.Move, Operands: [_, TypeAnalysisContext t] } && t is not (RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext))
                {
                    if (value != null && !TrivialConstructorRecovery.SameType(value, t)) return null;
                    value = t;
                }
                else if (d is { OpCode: OpCode.Move, Operands: [_, LocalVariable other] }) pending.Push(other);
                else return null;
            }
        }
        return value;
    }

    private static bool FlagTest(ISILControlFlowGraph cfg, Block guard, long initializedFlag)
    {
        if (guard.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump, Operands: [Block, LocalVariable predicate] }) return false;
        var tests = guard.Instructions.Where(i => ReferenceEquals(i.Destination, predicate)).ToArray();
        for (var hops = 0; hops < 4 && tests is [{ OpCode: OpCode.Not, Operands: [_, LocalVariable inverted] }]; hops++)
            tests = guard.Instructions.Where(i => ReferenceEquals(i.Destination, inverted)).ToArray();
        if (tests is not [{ OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, LocalVariable masked, Immediate { Value: 0 }] }]) return false;
        var masks = guard.Instructions.Where(i => ReferenceEquals(i.Destination, masked)).ToArray();
        return masks is [{ OpCode: OpCode.And, Operands: [_, var flagValue, Immediate mask] }]
            && RuntimeClassFlagSnapshot.Resolve(cfg, guard, masks[0], flagValue) is
                MemoryOperand { Base: LocalVariable { Type: RuntimeClassTypeAnalysisContext }, Index: null, Scale: 0 } flag
            && ((flag.Addend == initializedFlag && mask.Value is 1 or 0x200) || (flag.Addend == initializedFlag + 1 && mask.Value == 2));
    }

    private static bool Collapse(ISILControlFlowGraph cfg, Block guard, Block entry, Block merge)
    {
        if (merge == cfg.EntryBlock || merge == cfg.ExitBlock
            || merge.Instructions.Any(i => i.OpCode == OpCode.Phi)) return false;
        var region = new HashSet<Block>();
        var previous = guard;
        var current = entry;
        while (current != merge)
        {
            if (region.Count >= 8 || !region.Add(current) || current == guard
                || current == cfg.EntryBlock || current == cfg.ExitBlock
                || current.Predecessors.Count != 1 || current.Predecessors[0] != previous
                || current.Successors.Count != 1
                || current.Instructions.Any(i => i.OpCode is not (OpCode.Nop or OpCode.Jump) && !SameConstantCopy(cfg, guard, i))
                ) return false;
            // an explicit jump, or (BDSP 2026-11-30) a fall-through into the single successor
            var next = current.Instructions.LastOrDefault(i => i.OpCode != OpCode.Nop) is { OpCode: OpCode.Jump, Operands: [Block jumped] }
                ? jumped : current.Successors[0];
            if (next != current.Successors[0]) return false;
            previous = current;
            current = next;
        }
        if (region.Count == 0) return false;
        MetadataInitGuardRemover.Excise(cfg, guard, entry, merge, region);
        return true;
    }
}
