using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (BDSP, 2026-11-30) `x as T` lowered to a conditional select (csel) instead of a branch on the result:
//
//   depth:    if (klass(x).depth < T.depth) goto FAIL         <- clang threaded the "not an instance" case straight to the
//   ancestor: if (klass(x).hierarchy[T.depth-1] != T) R = null else R = x   (csel; the two arms join)   shared failure,
//   ...       (effect-free code: other null checks)                         because every later path with R == null
//   retest:   if (klass(x).hierarchy[T.depth-1] != T) goto FAIL             ends there with no effect on the way
//
// The isinst kernel (InlineClassTestRecovery) needs both "not an instance" edges on one block. Hierarchy(): point the depth
// failure at the R = null arm, and rewrite each re-test of the hierarchy slot as R == null (they are the same value on every path
// that reaches them: R is x on the success arm, null on the failure arm). Taken only when everything from the join to the
// re-tests is effect-free and every way out of it is FAIL or a re-test whose "not an instance" edge is FAIL - then running it for
// the depth failure too reaches FAIL exactly as before (the original's own mismatch path already does that).
//
// Sealed(): an exact klass compare against a sealed class (IL2CPP's IsInstSealed / CastclassSealed kernel) on an object proven
// non-null at that point is `x is T`: insert isinst and test its result instead of the raw klass pointer.
public static class SelectClassTestRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.AppContext.InstructionSet is not InstructionSets.NewArmV8InstructionSet
            || !RuntimeMetadataLayout.IsVerifiedProfile(method.AppContext.UnityVersion)
            || method.AppContext.Binary.PointerSizeBytes != 8 || method.ControlFlowGraph is not { } cfg) return 0;
        var changes = Hierarchy(method, cfg) + Sealed(method, cfg);
        if (changes > 0)
        {
            // the select's result now has the tested type: its member accesses resolve against T, not the declared type
            MetadataResolver.ResolveFieldOffsets(method);
            DeadCodeEliminator.Run(cfg);
        }
        return changes;
    }

    private static Dictionary<LocalVariable, Instruction> Defs(ISILControlFlowGraph cfg)
        => cfg.Blocks.SelectMany(b => b.Instructions).Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!).Where(g => g.Count() == 1).ToDictionary(g => g.Key, g => g.Single());

    private static IOperand Resolve(IOperand value, IReadOnlyDictionary<LocalVariable, Instruction> defs)
    {
        var seen = new HashSet<LocalVariable>();
        while (value is LocalVariable local && seen.Add(local) && defs.TryGetValue(local, out var d)
               && d is { OpCode: OpCode.Move, Operands: [_, var source] } && source is LocalVariable or TypeAnalysisContext) value = source;
        return value;
    }

    private static TypeAnalysisContext? Class(IOperand value, IReadOnlyDictionary<LocalVariable, Instruction> defs)
        => Resolve(value, defs) switch
        {
            LocalVariable { Type: RuntimeClassTypeAnalysisContext runtime } => runtime.RepresentedType,
            RuntimeClassTypeAnalysisContext runtime => runtime.RepresentedType,
            TypeAnalysisContext type when type is not (RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext) => type,
            _ => null
        };

    // the flag a conditional jump tests, through boolean Nots: (the compare, whether the jump is taken when it is true)
    private static (Instruction compare, bool jumpsWhenTrue)? Condition(Instruction jump, IReadOnlyDictionary<LocalVariable, Instruction> defs)
    {
        if (jump is not { OpCode: OpCode.ConditionalJump, Operands: [Block, var condition] }) return null;
        var whenTrue = true; var seen = new HashSet<LocalVariable>();
        while (condition is LocalVariable flag && seen.Add(flag) && defs.TryGetValue(flag, out var d))
        {
            if (d is { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] }) { condition = copied; continue; }
            if (d is { OpCode: OpCode.Not, Operands: [_, LocalVariable inner] } && flag.Type?.FullName == "System.Boolean")
            { whenTrue = !whenTrue; condition = inner; continue; }
            return (d, whenTrue);
        }
        return null;
    }

    private static Block Other(Block block, Block one) => block.Successors.First(b => !ReferenceEquals(b, one));

    private static void Retarget(Block from, Block oldTarget, Block newTarget)
    {
        for (var i = 0; i < from.Successors.Count; i++)
            if (ReferenceEquals(from.Successors[i], oldTarget)) from.Successors[i] = newTarget;
        oldTarget.Predecessors.Remove(from);
        newTarget.Predecessors.Add(from);
        var jump = from.Instructions.Last();
        if (jump.OpCode == OpCode.ConditionalJump && ReferenceEquals(jump.Operands[0], oldTarget)) jump.SetOperand(0, newTarget);
    }

    private static Instruction[] Real(Block b) => b.Instructions.Where(i => i.OpCode != OpCode.Nop).ToArray();

    // an arm of the select: R = value, then (jump or fall through) to the join
    private static (LocalVariable result, IOperand value)? Arm(Block arm, Block ancestor)
    {
        if (arm.Predecessors.Count != 1 || !ReferenceEquals(arm.Predecessors[0], ancestor) || arm.Successors.Count != 1) return null;
        var real = Real(arm);
        if (real.Length == 2 && real[1].OpCode == OpCode.Jump) real = real[..1];
        if (real is not [{ OpCode: OpCode.Move, Destination: LocalVariable result, Operands: [_, var value] }]) return null;
        return (result, value);
    }

    private static int Hierarchy(MethodAnalysisContext method, ISILControlFlowGraph cfg)
    {
        if (!cfg.Instructions.Any(i => i is { OpCode: OpCode.Move, NativeReadSize: 1, Operands: [_, MemoryOperand { Addend: var a }] }
                && a == RuntimeMetadataLayout.HierarchyDepthOf(method))) return 0;
        var changes = 0;
        foreach (var depth in cfg.Blocks.ToArray())
        {
            if (!cfg.Blocks.Contains(depth) || depth.Successors.Count != 2 || depth.Successors.Distinct().Count() != 2
                || depth.Instructions.LastOrDefault()?.OpCode != OpCode.ConditionalJump) continue;
            foreach (var ancestor in depth.Successors.ToArray())
            {
                var fail = Other(depth, ancestor);
                // (gap-battleui r4) the depth failure already IS the self-select's null arm: only give the select its own result
                if (ancestor.Predecessors.Count == 1 && ancestor.Successors.Count == 2 && ancestor.Successors.Distinct().Count() == 2
                    && ancestor.Successors.Contains(fail))
                {
                    if (SplitSharedSelfSelect(method, cfg, depth, ancestor, fail)) changes++;
                    continue;
                }
                if (ancestor.Predecessors.Count != 1 || ancestor.Successors.Count != 2 || ancestor.Successors.Distinct().Count() != 2
                    || ancestor.Successors.Contains(fail)) continue;
                foreach (var nullArm in ancestor.Successors.ToArray())
                {
                    SplitSelfSelect(method, cfg, ancestor, nullArm, fail);
                    if (TryHierarchy(method, cfg, depth, ancestor, fail, nullArm)) { changes++; goto next; }
                }
            }
            next: ;
        }
        return changes;
    }

    // (gap-eh round 5) `csel x8, x8, xzr, eq`: the select writes over its own input, so the match arm is empty (x stays x) and
    // the null arm is x = 0 (BattleSequenceSystem.DprParticleCreateSeal). Give the select its own result R: the null arm writes
    // R = 0, the match arm R = x, and every read of x after the join (all dominated by it) reads R - the same value on each
    // path. Untouched unless x's only other write dominates the ancestor and nothing past the join reads x without the join
    // dominating it.
    private static void SplitSelfSelect(MethodAnalysisContext method, ISILControlFlowGraph cfg, Block ancestor, Block nullArm, Block? fail = null)
    {
        var valueArm = Other(ancestor, nullArm);
        if (Arm(nullArm, ancestor) is not { result: var x, value: Immediate { Value: 0 } }
            || valueArm.Predecessors.Count != 1 || valueArm.Successors.Count != 1
            || !ReferenceEquals(valueArm.Successors[0], nullArm.Successors[0])
            || Real(valueArm).Any(i => i.OpCode != OpCode.Jump)
            || x.Type is not { IsValueType: false } || method.ParameterLocals.Contains(x)) return;
        var join = valueArm.Successors[0];
        if (join.Predecessors.Count != 2 || ReferenceEquals(join, cfg.ExitBlock)) return;
        var writes = cfg.Instructions.Where(i => ReferenceEquals(i.Destination, x)).ToArray();
        var dominance = new DominatorInfo(cfg);
        var nullWrite = nullArm.Instructions.First(i => ReferenceEquals(i.Destination, x));
        // (gap-battleui r4) the depth failure's own `x = 0` (its own null copy of the consumer follows: MenuInstance.Remove) stays x's:
        // it is no write the join sees
        var failZero = fail == null ? null : writes.FirstOrDefault(i => i is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 }] } && fail.Instructions.Contains(i));
        if (failZero != null) writes = writes.Where(i => !ReferenceEquals(i, failZero)).ToArray();
        if (writes.Length != 2) return;
        var other = writes.Single(i => !ReferenceEquals(i, nullWrite));
        var otherBlock = cfg.Blocks.FirstOrDefault(b => b.Instructions.Contains(other));
        if (otherBlock == null || ReferenceEquals(otherBlock, nullArm) || !dominance.Dominates(otherBlock, ancestor)) return;
        // the blocks reached from the join before x's other write runs again: each read of x there must be dominated by the join
        var reached = new HashSet<Block>(); var pending = new Queue<Block>(); pending.Enqueue(join);
        while (pending.TryDequeue(out var block))
        {
            if (!reached.Add(block) || ReferenceEquals(block, otherBlock)) continue;
            foreach (var next in block.Successors) pending.Enqueue(next);
        }
        reached.Remove(otherBlock);
        bool Reads(Instruction i) => i.Operands.Where((o, n) => !(n == 0 && ReferenceEquals(o, i.Destination))).Any(o => Uses(o, x));
        // (gap-battleui r4) blocks entered only with x null that dereference it first (the consumer's null copy after the depth
        // failure's `x = 0` and x's own null test: MenuInstance.Remove) fault there: nothing after them runs on those ways
        var faulting = failZero == null ? new HashSet<Block>() : cfg.Blocks.Where(b => b.Predecessors.Count > 0
            && b.Instructions.FirstOrDefault(i => i.OpCode != OpCode.Nop) is { OpCode: OpCode.Move, Operands: [LocalVariable, var first] }
            && (first is MemoryOperand { Base: LocalVariable fb } && ReferenceEquals(fb, x))
            && b.Predecessors.All(p => p.Instructions.LastOrDefault(i => ReferenceEquals(i.Destination, x)) is { } last && ReferenceEquals(last, failZero)
                && p.Successors.Count == 1 || NullEdgeOf(p, b, x))).ToHashSet();
        bool DominatedByJoin(Block b)
        {
            if (dominance.Dominates(join, b)) return true;
            if (faulting.Count == 0) return false;
            var seen = new HashSet<Block>(); var walk = new Queue<Block>(); walk.Enqueue(cfg.EntryBlock);
            while (walk.TryDequeue(out var w))
            {
                if (ReferenceEquals(w, b)) return false;
                if (!seen.Add(w) || ReferenceEquals(w, join) || faulting.Contains(w)) continue;
                foreach (var next in w.Successors) walk.Enqueue(next);
            }
            return true;
        }
        if (reached.Any(b => b.Instructions.Any(i => i.OpCode == OpCode.Phi && Reads(i))
                || !DominatedByJoin(b) && b.Instructions.Any(Reads))) return;
        // what the faulting copies reach (before x's other write): its reads too only on ways through the join or a faulting copy
        var faultReached = new HashSet<Block>();
        foreach (var f in faulting)
        {
            var fw = new Queue<Block>(); fw.Enqueue(f);
            while (fw.TryDequeue(out var w))
            {
                if (ReferenceEquals(w, otherBlock) || !faultReached.Add(w)) continue;
                foreach (var next in w.Successors) fw.Enqueue(next);
            }
        }
        if (faultReached.Any(b => !faulting.Contains(b) && (b.Instructions.Any(i => i.OpCode == OpCode.Phi && Reads(i)) || !DominatedByJoin(b) && b.Instructions.Any(Reads)))) return;
        var result = new LocalVariable("select_" + ancestor.ID, new(null, "select_" + ancestor.ID), x.Type);
        method.Locals.Add(result);
        nullWrite.SetOperand(0, result);
        var index = valueArm.Instructions.LastOrDefault()?.Index ?? nullWrite.Index;
        var copy = new Instruction(index, OpCode.Move, result, x);
        if (valueArm.Instructions.LastOrDefault()?.OpCode == OpCode.Jump) valueArm.Instructions.Insert(valueArm.Instructions.Count - 1, copy);
        else valueArm.Instructions.Add(copy);
        // the faulting null copies read R too (null there, as x is): R = 0 where their ways in make x null
        var rewritten = new HashSet<Block>(reached);
        foreach (var f in faulting)
        {
            foreach (var p in f.Predecessors)
            {
                var zeroAt = p.Instructions.IndexOf(failZero!);
                var at = zeroAt >= 0 ? zeroAt + 1 : p.Instructions.Count - 1;
                p.Instructions.Insert(at, new Instruction(nullWrite.Index, OpCode.Move, result, new Immediate(0)));
            }
        }
        rewritten.UnionWith(faultReached);
        foreach (var block in rewritten)
            foreach (var instruction in block.Instructions)
                for (var n = 0; n < instruction.Operands.Count; n++)
                    if (!(n == 0 && ReferenceEquals(instruction.Operands[n], instruction.Destination)))
                        instruction.SetOperand(n, InlineClassCastRecovery.Replace(instruction.Operands[n], x, result));
    }

    // (gap-battleui r4) `x = x as T` where both failures share the null arm `x = 0` and x's own null test before the kernel jumps
    // straight to the join (BoxWindow.MoveItem: x24 = userParam; cbz x24 -> join; depth fail / slot mismatch -> x24 = 0; match ->
    // join). R of its own: the null arm writes R = 0, the match arm R = x, the null test's block R = 0 before its branch (x is null
    // on that edge; the arms overwrite it on the other), and every read of x past the join (all dominated by it) reads R.
    private static bool SplitSharedSelfSelect(MethodAnalysisContext method, ISILControlFlowGraph cfg, Block depth, Block ancestor, Block nullArm)
    {
        var valueArm = Other(ancestor, nullArm);
        var nullReal = Real(nullArm);
        if (nullReal.Length == 2 && nullReal[1].OpCode == OpCode.Jump) nullReal = nullReal[..1];
        if (nullReal is not [{ OpCode: OpCode.Move, Destination: LocalVariable x, Operands: [_, Immediate { Value: 0 }] } nullWrite]
            || nullArm.Successors.Count != 1 || nullArm.Predecessors.Count != 2 || !nullArm.Predecessors.Contains(depth) || !nullArm.Predecessors.Contains(ancestor)
            || valueArm.Predecessors.Count != 1 || valueArm.Successors.Count != 1 || !ReferenceEquals(valueArm.Successors[0], nullArm.Successors[0])
            || Real(valueArm).Any(i => i.OpCode != OpCode.Jump)
            || x.Type is not { IsValueType: false } || method.ParameterLocals.Contains(x) || depth.Predecessors.Count != 1) return false;
        var join = valueArm.Successors[0];
        var guard = depth.Predecessors[0];
        var defs = Defs(cfg);
        // the join's third way in: x's null test right before the kernel
        if (ReferenceEquals(join, cfg.ExitBlock) || join.Predecessors.Count != 3 || !join.Predecessors.Contains(guard)
            || guard.Successors.Count != 2 || !guard.Successors.Contains(depth)
            || Condition(guard.Instructions[^1], defs) is not ({ OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, LocalVariable tested, Immediate { Value: 0 }] } nullTest, var whenTrue)
            || !ReferenceEquals(tested, x) || guard.Instructions[^1].Operands[0] is not Block taken
            || ((nullTest.OpCode == OpCode.CheckEqual) == whenTrue ? taken : Other(guard, taken)) is var onNull && !ReferenceEquals(onNull, join)) return false;
        var writes = cfg.Instructions.Where(i => ReferenceEquals(i.Destination, x)).ToArray();
        if (writes.Length != 2) return false;
        var dominance = new DominatorInfo(cfg);
        var other = writes.Single(i => !ReferenceEquals(i, nullWrite));
        var otherBlock = cfg.Blocks.FirstOrDefault(b => b.Instructions.Contains(other));
        if (otherBlock == null || !dominance.Dominates(otherBlock, guard)) return false;
        var reached = new HashSet<Block>(); var pending = new Queue<Block>(); pending.Enqueue(join);
        while (pending.TryDequeue(out var block))
        {
            if (!reached.Add(block) || ReferenceEquals(block, otherBlock)) continue;
            foreach (var next in block.Successors) pending.Enqueue(next);
        }
        reached.Remove(otherBlock);
        bool Reads(Instruction i) => i.Operands.Where((o, n) => !(n == 0 && ReferenceEquals(o, i.Destination))).Any(o => Uses(o, x));
        if (reached.Contains(depth) || reached.Any(b => b.Instructions.Any(i => i.OpCode == OpCode.Phi && Reads(i))
                || !dominance.Dominates(join, b) && b.Instructions.Any(Reads))) return false;
        // R has the tested type (the slot compare's class), so its member reads resolve against T
        var tested2 = Condition(ancestor.Instructions[^1], defs) is ({ Operands: [_, var l, var r] }, _) ? Class(r, defs) ?? Class(l, defs) : null;
        if (tested2 == null || tested2.IsValueType) return false;
        var result = new LocalVariable("select_" + ancestor.ID, new(null, "select_" + ancestor.ID), tested2);
        method.Locals.Add(result);
        nullWrite.SetOperand(0, result);
        var copy = new Instruction(valueArm.Instructions.LastOrDefault()?.Index ?? nullWrite.Index, OpCode.Move, result, x);
        if (valueArm.Instructions.LastOrDefault()?.OpCode == OpCode.Jump) valueArm.Instructions.Insert(valueArm.Instructions.Count - 1, copy);
        else valueArm.Instructions.Add(copy);
        guard.Instructions.Insert(guard.Instructions.Count - 1, new Instruction(guard.Instructions[^1].Index, OpCode.Move, result, new Immediate(0)));
        foreach (var block in reached)
            foreach (var instruction in block.Instructions)
                for (var n = 0; n < instruction.Operands.Count; n++)
                    if (!(n == 0 && ReferenceEquals(instruction.Operands[n], instruction.Destination)))
                        instruction.SetOperand(n, InlineClassCastRecovery.Replace(instruction.Operands[n], x, result));
        return true;
    }

    // `to` is the side of guard's branch taken when x is null
    private static bool NullEdgeOf(Block guard, Block to, LocalVariable x)
    {
        if (guard.Successors.Count != 2 || guard.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump, Operands: [Block taken, LocalVariable flag] }) return false;
        var inverted = false; var condition = flag;
        for (var hop = 0; hop < 8; hop++)
        {
            var d = guard.Instructions.LastOrDefault(i => ReferenceEquals(i.Destination, condition));
            if (d is { OpCode: OpCode.Not, Operands: [_, LocalVariable inner] }) { inverted = !inverted; condition = inner; continue; }
            if (d is not { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, LocalVariable tested, Immediate { Value: 0 }] } || !ReferenceEquals(tested, x)) return false;
            if (guard.Instructions.Skip(guard.Instructions.IndexOf(d) + 1).Any(i => ReferenceEquals(i.Destination, x))) return false;
            var jumpsOnNull = (d.OpCode == OpCode.CheckEqual) != inverted;
            return ReferenceEquals(jumpsOnNull ? taken : guard.Successors.First(b => !ReferenceEquals(b, taken)), to);
        }
        return false;
    }

    private static bool TryHierarchy(MethodAnalysisContext method, ISILControlFlowGraph cfg, Block depth, Block ancestor, Block fail, Block nullArm)
    {
        var valueArm = Other(ancestor, nullArm);
        if (Arm(nullArm, ancestor) is not { value: Immediate { Value: 0 } } nul
            || Arm(valueArm, ancestor) is not { } val || !ReferenceEquals(nul.result, val.result)
            || !ReferenceEquals(nullArm.Successors[0], valueArm.Successors[0])) return false;
        var join = nullArm.Successors[0];
        var result = nul.result;
        // (gap-eh round 7) the depth failure may itself be `R = 0` straight to the join (shared with a null test of x before the
        // kernel: BagItemPanel.SetupCategoryButtons) - the null arm's twin
        // (a join that is only a jump on counts as its target: clang's trampoline)
        var joinTarget = join.Successors.Count == 1 && Real(join) is [{ OpCode: OpCode.Jump }] ? join.Successors[0] : join;
        var zeroJump = fail.Successors.Count == 1 && (ReferenceEquals(fail.Successors[0], join) || ReferenceEquals(fail.Successors[0], joinTarget))
            && Real(fail) is var failReal && (failReal.Length == 2 && failReal[1].OpCode == OpCode.Jump ? failReal[..1] : failReal) is
                [{ OpCode: OpCode.Move, Operands: [LocalVariable zeroed, Immediate { Value: 0 }] }] && ReferenceEquals(zeroed, result);
        // (gap-eh round 10) or the depth block itself ends by setting R = 0 (the join's phi copy, run on both its edges) and its
        // failure IS the join (LoadObjectCreate_Asset): the failure edge is the null arm's twin
        var depthZeroWrite = ReferenceEquals(join, fail) ? depth.Instructions.LastOrDefault(i => ReferenceEquals(i.Destination, result)) : null;
        var depthZero = depthZeroWrite is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 }] }
            && depth.Instructions.Skip(depth.Instructions.IndexOf(depthZeroWrite) + 1)
                .All(i => !i.Operands.Where((o, n) => !(n == 0 && ReferenceEquals(o, i.Destination))).Any(o => Uses(o, result)))
            && join.Predecessors.Count == 3 && join.Predecessors.Contains(depth);
        if (!(join.Predecessors.Count == 2 || zeroJump && join.Predecessors.Count == 3 && join.Predecessors.Contains(fail) || depthZero)
            || ReferenceEquals(join, fail) && !depthZero) return false;
        // (gap-eh round 4) or the depth failure runs a copy of what follows the join, with null in place of R
        // (NullSelectTailEquivalence): then it may as well go through the null arm and the join
        var duplicate = zeroJump || depthZero || NullSelectTailEquivalence.Same(cfg, fail, join, result, [ancestor, nullArm, valueArm]);
        var trace = System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_CLASSTEST") is { } filter && method.FullName.Contains(filter);
        void Trace(string why)
        {
            if (trace) System.Console.Error.WriteLine($"selecttest {method.FullName} b{depth.ID}: duplicate={duplicate} miss L{NullSelectTailEquivalence.MissLine}: {why}");
        }
        var writes = cfg.Instructions.Count(i => ReferenceEquals(i.Destination, result));
        if (duplicate && !depthZero) writes -= fail.Instructions.Count(i => i is { OpCode: OpCode.Move, Operands: [LocalVariable d, Immediate { Value: 0 }] }
            && ReferenceEquals(d, result));
        if (depthZero) writes--;
        // the null test before the kernel may set R = x for its null way (x is null there: R = 0); on the way into the kernel R
        // is written again before anything reads it (the arms, or the null arm the depth failure now goes to)
        Instruction? guardCopy = null;
        if (duplicate && depth.Predecessors is [var guard] && val.value is LocalVariable source
            && guard.Instructions.Where(i => ReferenceEquals(i.Destination, result)).ToArray() is
                [{ OpCode: OpCode.Move, Operands: [_, LocalVariable copied] } copy] && ReferenceEquals(copied, source)
            && !depth.Instructions.Concat(ancestor.Instructions).Any(i => i.Operands.Skip(1).Any(o => Uses(o, result)))
            && DominatingReferenceGuardProof.NonNullEdge(cfg, source, guard, depth, Defs(cfg)))
        { guardCopy = copy; writes--; }
        // (gap-eh round 5) a result local several selects share (one callee-saved register for each `as`, DanceSection
        // .UpdatePlayer): this select's arms and the reads only they reach get their own local
        System.Action? undoSplit = null;
        if (writes != 2 && guardCopy == null
            && SplitSharedResult(method, cfg, depth, fail, duplicate, nullArm, valueArm, join, result) is { } split)
        {
            (result, undoSplit) = split;
            writes = 2;
        }
        if (writes != 2)
        {
            Trace($"writes {writes}: " + string.Join("; ", cfg.Blocks.SelectMany(b => b.Instructions.Where(i => ReferenceEquals(i.Destination, result))
                .Select(i => "b" + b.ID + " " + i)).Take(6)));
            return false;
        }

        // tentatively: the depth failure to the null arm, then the ordinary kernel must match with that arm as its failure
        Retarget(depth, fail, nullArm);
        var defs = Defs(cfg);
        var match = InlineClassCastRecovery.TryMatch(depth, defs, RuntimeMetadataLayout.HierarchyDepthOf(method));
        var ok = match != null && ReferenceEquals(match.Failure, nullArm) && ReferenceEquals(match.Ancestor, ancestor)
                 && ReferenceEquals(match.Success, valueArm)
                 && ReferenceEquals(Resolve(val.value, defs), Resolve(match.Object, defs))
                 && (duplicate ? Retype(cfg, result, match.Target, guardCopy) : Commit(method, cfg, defs, match, depth, ancestor, fail, join, result));
        if (!ok)
        {
            Retarget(depth, nullArm, fail);
            undoSplit?.Invoke();
            Trace(match == null ? "no kernel L" + InlineClassCastRecovery.MissLine : $"match failure b{match.Failure.ID} ancestor b{match.Ancestor.ID} success b{match.Success.ID} object {match.Object}");
        }
        else Trace("ok");
        return ok;
    }

    // The blocks where R holds what the select's arms wrote: from the join on, until a block writes R; every way into them
    // (with the depth failure already sent to the null arm when it is a duplicate tail) comes from the arms or from such a
    // block that does not write R. Their reads of R (up to a block's own write) and the arms' writes move to a new local.
    private static (LocalVariable, System.Action)? SplitSharedResult(MethodAnalysisContext method, ISILControlFlowGraph cfg, Block depth,
        Block fail, bool duplicate, Block nullArm, Block valueArm, Block join, LocalVariable result)
    {
        if (result.Type is not { IsValueType: false } || method.ParameterLocals.Contains(result) || result.IsThis) return null;
        IEnumerable<Block> Next(Block b) => duplicate && ReferenceEquals(b, depth)
            ? b.Successors.Select(x => ReferenceEquals(x, fail) ? nullArm : x) : b.Successors;
        var live = new HashSet<Block>(); var walk = new Queue<Block>(); walk.Enqueue(cfg.EntryBlock);
        while (walk.TryDequeue(out var b)) if (live.Add(b)) foreach (var n in Next(b)) walk.Enqueue(n);
        bool Writes(Block b) => b.Instructions.Any(i => ReferenceEquals(i.Destination, result));
        bool ReadsFirst(Block b)
        {
            foreach (var i in b.Instructions)
            {
                if (i.Operands.Where((o, n) => !(n == 0 && ReferenceEquals(o, i.Destination))).Any(o => Uses(o, result))) return true;
                if (ReferenceEquals(i.Destination, result)) return false;
            }
            return false;
        }
        // where R's value on entry is still read (liveness over the live graph)
        var liveIn = live.Where(ReadsFirst).ToHashSet();
        for (var grown = true; grown;)
        {
            grown = false;
            foreach (var b in live)
                if (!liveIn.Contains(b) && !Writes(b) && Next(b).Any(liveIn.Contains)) { liveIn.Add(b); grown = true; }
        }
        var region = new HashSet<Block>(); walk.Enqueue(join);
        while (walk.TryDequeue(out var b))
        {
            if (!region.Add(b)) continue;
            if (region.Count > 256) return null;
            if (!Writes(b)) foreach (var n in Next(b).Where(liveIn.Contains)) walk.Enqueue(n);
        }
        void T(string why) { if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_CLASSTEST") is { } f && method.FullName.Contains(f)) System.Console.Error.WriteLine($"splitshared b{depth.ID}: {why}"); }
        if (region.Contains(nullArm) || region.Contains(valueArm) || region.Contains(depth)) { T("region holds the kernel"); return null; }
        {
            var into = join.Predecessors.Where(live.Contains).ToList();
            if (into.Count != 2 || !into.Contains(nullArm) || !into.Contains(valueArm)) { T("join preds"); return null; }
        }
        // a block also entered from elsewhere (another select's tail: `if (p is A) .. else if (p is B) ..` joining) holds R from
        // either: it stays outside, and the region's way into it copies the new local back to R
        for (var shrunk = true; shrunk;)
        {
            shrunk = false;
            foreach (var b in region.ToList())
                if (!ReferenceEquals(b, join) && b.Predecessors.Where(live.Contains).Any(p => !region.Contains(p) || Writes(p)))
                { region.Remove(b); shrunk = true; }
        }
        var exits = region.Where(b => !Writes(b)).SelectMany(b => Next(b).Where(n => !region.Contains(n) && liveIn.Contains(n)).Select(n => (b, n)))
            .Select(e => e.b).Distinct().ToList();
        var arms = new[] { nullArm, valueArm }.SelectMany(b => b.Instructions).Where(i => ReferenceEquals(i.Destination, result)).ToList();
        if (arms.Count != 2) return null;
        var own = new LocalVariable("select_" + depth.ID, new(null, "select_" + depth.ID), result.Type);
        method.Locals.Add(own);
        var undo = new List<(Instruction, int, IOperand)>();
        foreach (var write in arms) { undo.Add((write, 0, write.Operands[0])); write.SetOperand(0, own); }
        foreach (var b in region)
            foreach (var instruction in b.Instructions)
            {
                for (var n = 0; n < instruction.Operands.Count; n++)
                {
                    if (n == 0 && ReferenceEquals(instruction.Operands[n], instruction.Destination)) continue;
                    var before = instruction.Operands[n];
                    var after = InlineClassCastRecovery.Replace(before, result, own);
                    if (ReferenceEquals(before, after) || after.Equals(before)) continue;
                    undo.Add((instruction, n, before));
                    instruction.SetOperand(n, after);
                }
                if (ReferenceEquals(instruction.Destination, result)) break;
            }
        var copies = new List<(Block, Instruction)>();
        foreach (var b in exits)
        {
            var copy = new Instruction(b.Instructions.LastOrDefault()?.Index ?? -1, OpCode.Move, result, own);
            var at = b.Instructions.Count > 0 && b.Instructions[^1].OpCode is OpCode.Jump or OpCode.ConditionalJump or OpCode.Return
                ? b.Instructions.Count - 1 : b.Instructions.Count;
            b.Instructions.Insert(at, copy);
            copies.Add((b, copy));
        }
        return (own, () =>
        {
            foreach (var (instruction, n, before) in undo) instruction.SetOperand(n, before);
            foreach (var (b, copy) in copies) b.Instructions.Remove(copy);
            method.Locals.Remove(own);
        });
    }

    // R, and the locals that only ever hold R or null (the join's copy of it, which the duplicated tail sets to 0), are T's
    private static bool Retype(ISILControlFlowGraph cfg, LocalVariable result, TypeAnalysisContext target, Instruction? guardCopy)
    {
        guardCopy?.SetOperand(1, new Immediate(0));
        var typed = new HashSet<LocalVariable> { result };
        var writes = cfg.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!).ToArray();
        for (var grown = true; grown;)
        {
            grown = false;
            foreach (var group in writes)
                if (!typed.Contains(group.Key) && group.Key.Type is { IsValueType: false }
                    && group.Key.Type is not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext or RuntimeClassTypeAnalysisContext)
                    && group.All(i => i is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 }] }
                        || i is { OpCode: OpCode.Move, Operands: [_, LocalVariable from] } && typed.Contains(from))
                    && group.Any(i => i.Operands[1] is LocalVariable))
                { typed.Add(group.Key); grown = true; }
        }
        foreach (var local in typed) local.Type = target;
        return true;
    }

    private static bool Commit(MethodAnalysisContext method, ISILControlFlowGraph cfg, Dictionary<LocalVariable, Instruction> defs,
        InlineClassCastRecovery.Match match, Block depth, Block ancestor, Block fail, Block join, LocalVariable result)
    {
        // the hierarchy slot the ancestor's select compares
        var select = Condition(ancestor.Instructions.Last(), defs)?.compare;
        if (select is not { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var a, var b] }) return false;
        var slot = (Class(a, defs) != null ? b : a) as LocalVariable;
        if (slot == null || !ReferenceEquals(Class(Class(a, defs) != null ? a : b, defs), match.Target)) return false;
        bool SlotTest(Instruction i) => i is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [LocalVariable, var x, var y] }
            && (ReferenceEquals(x, slot) && ReferenceEquals(Class(y, defs), match.Target)
                || ReferenceEquals(y, slot) && ReferenceEquals(Class(x, defs), match.Target));

        // the re-tests: conditional jumps outside the kernel deciding on a slot test (computed there, or earlier - even in the
        // ancestor before the select), each in a block the join dominates, its "not an instance" edge the shared failure
        var kernel = new HashSet<Block> { depth, ancestor };
        var dominance = new DominatorInfo(cfg);
        var retests = new Dictionary<Block, (Instruction jump, bool takenOnMismatch)>();
        foreach (var block in cfg.Blocks)
        {
            if (kernel.Contains(block) || block.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump } jump
                || Condition(jump, defs) is not { } c || !SlotTest(c.compare)) continue;
            if (!dominance.Dominates(join, block)) return false;
            var taken = (Block)jump.Operands[0];
            var takenOnMismatch = (c.compare.OpCode == OpCode.CheckNotEqual) == c.jumpsWhenTrue;
            if (!ReferenceEquals(takenOnMismatch ? taken : Other(block, taken), fail)) return false;
            retests[block] = (jump, takenOnMismatch);
        }
        if (retests.Count == 0) return false;
        // nothing else may read the slot or a re-test's flag: they die with the rewrite (the select's own compare stays in the kernel)
        var feeding = new HashSet<Instruction>(retests.Values.Select(r => r.jump));
        var chain = new HashSet<LocalVariable>();
        foreach (var r in retests.Values)
        {
            IOperand cond = r.jump.Operands[1];
            while (cond is LocalVariable l && chain.Add(l) && defs.TryGetValue(l, out var d)
                   && d.OpCode is OpCode.Move or OpCode.Not && d.Operands is [_, LocalVariable inner]) cond = inner;
        }
        foreach (var i in cfg.Instructions)
        {
            if (feeding.Contains(i) || ReferenceEquals(i, select)) continue;
            var reads = i.Operands.Skip(i.Destination != null ? 1 : 0).ToArray();
            if (reads.Any(o => Uses(o, slot)) && !(SlotTest(i) && i.Destination is LocalVariable f && chain.Contains(f))) return false;
            foreach (var l in chain)
                if (reads.Any(o => Uses(o, l)) && !(i.Destination is LocalVariable d && chain.Contains(d))) return false;
        }
        // the region from the join to the re-tests: effect-free, and nothing leaves it but to the failure or a re-test
        var seen = new HashSet<Block>(); var pending = new Queue<Block>(); pending.Enqueue(join);
        while (pending.TryDequeue(out var block))
        {
            if (ReferenceEquals(block, fail) || !seen.Add(block)) continue;
            if (seen.Count > 16 || kernel.Contains(block) || ReferenceEquals(block, match.Failure) || ReferenceEquals(block, match.Success)
                || ReferenceEquals(block, cfg.ExitBlock)) return false;
            foreach (var i in block.Instructions)
            {
                if (i.OpCode is not (OpCode.Nop or OpCode.Move or OpCode.CheckEqual or OpCode.CheckNotEqual or OpCode.CheckLess
                        or OpCode.CheckGreater or OpCode.CheckLessOrEqual or OpCode.CheckGreaterOrEqual or OpCode.Not
                        or OpCode.ConditionalJump or OpCode.Jump)
                    || i.Destination is not (null or LocalVariable) || i.ImplicitDefinition != null
                    || ReferenceEquals(i.Destination, result)) return false;
            }
            if (retests.ContainsKey(block)) continue;
            foreach (var next in block.Successors) pending.Enqueue(next);
        }
        if (retests.Keys.Any(b => !seen.Contains(b))) return false;

        foreach (var (block, (jump, takenOnMismatch)) in retests)
        {
            // slot != T  <=>  R == null on every path that reaches the re-test: the jump is taken exactly when that holds (or not)
            var flag = new LocalVariable("select_null_" + block.ID, new(null, "select_null_" + block.ID), method.AppContext.SystemTypes.SystemBooleanType);
            method.Locals.Add(flag);
            block.Instructions.Insert(block.Instructions.Count - 1,
                new(jump.Index, takenOnMismatch ? OpCode.CheckEqual : OpCode.CheckNotEqual, flag, result, new Immediate(0)));
            jump.SetOperand(1, flag);
        }
        // R is x when x is a T, else null: it is a T (x's own declared type would hide T's fields)
        result.Type = match.Target;
        return true;
    }

    private static bool Uses(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        MemoryOperand m => m.Base != null && Uses(m.Base, local) || m.Index != null && Uses(m.Index, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Uses(f.Parent, local),
        AddressOf a => Uses(a.Target, local),
        ArrayAccess a => ReferenceEquals(a.Array, local) || Uses(a.Index, local),
        ArrayLength a => ReferenceEquals(a.Array, local),
        _ => false
    };

    // (gap-eh r4, 2026-12-03) x not proven non-null, but its own klass load ([x], in the test's block) is where a null x faults
    // natively, and nothing observable follows it before the select's result is dereferenced: the rest of the block is pure,
    // the arms are `R = x` / `R = 0` joining, and the join reads through R first - `(x as T).f` faults on the null arm the same
    // way (PostEffectDepthOfFieldSet: (pViewSystem as BattleViewSystem).blurry, csel x8, x19, xzr, eq; ldr s11, [x8, #0x1c0])
    private static bool KlassLoadFaultsFirst(ISILControlFlowGraph cfg, Block block, Instruction load, int test, LocalVariable source)
    {
        var at = block.Instructions.IndexOf(load);
        if (at < 0 || at > test || block.Successors.Count != 2 || block.Successors.Distinct().Count() != 2) return false;
        for (var k = at + 1; k < block.Instructions.Count; k++)
        {
            var i = block.Instructions[k];
            if (k == block.Instructions.Count - 1 && i.OpCode == OpCode.ConditionalJump) break;
            if (!UncheckedDepthClassTestRecovery.Pure(i) || ReferenceEquals(i.Destination, source)) return false;
        }
        foreach (var valueArm in block.Successors)
        {
            var nullArm = Other(block, valueArm);
            if (Arm(nullArm, block) is not { value: Immediate { Value: 0 } } nul || Arm(valueArm, block) is not { } val
                || !ReferenceEquals(nul.result, val.result) || !ReferenceEquals(val.value, source)
                || !ReferenceEquals(nullArm.Successors[0], valueArm.Successors[0])) continue;
            var join = valueArm.Successors[0];
            return join.Predecessors.Count == 2 && UncheckedDepthClassTestRecovery.DereferencesFirst(join, val.result);
        }
        return false;
    }

    // a select on the sealed test (R = x on success, R = null on failure, joining): R takes the isinst result and its type
    private static void RetypeSelect(ISILControlFlowGraph cfg, Block block, LocalVariable source, LocalVariable isinst, TypeAnalysisContext target)
    {
        if (block.Successors.Count != 2 || block.Successors.Distinct().Count() != 2) return;
        foreach (var valueArm in block.Successors)
        {
            var nullArm = Other(block, valueArm);
            if (Arm(nullArm, block) is not { value: Immediate { Value: 0 } } nul || Arm(valueArm, block) is not { } val
                || !ReferenceEquals(nul.result, val.result) || !ReferenceEquals(val.value, source)
                || !ReferenceEquals(nullArm.Successors[0], valueArm.Successors[0])
                || cfg.Instructions.Count(i => ReferenceEquals(i.Destination, val.result)) != 2) continue;
            var move = valueArm.Instructions.First(i => i.OpCode == OpCode.Move);
            move.SetOperand(1, isinst);
            val.result.Type = target;
            return;
        }
    }

    private static int Sealed(MethodAnalysisContext method, ISILControlFlowGraph cfg)
    {
        var changes = 0;
        var defs = Defs(cfg);
        foreach (var block in cfg.Blocks.ToArray())
        {
            for (var n = 0; n < block.Instructions.Count; n++)
            {
                var test = block.Instructions[n];
                if (test is not { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [LocalVariable flag, var x, var y] }) continue;
                var klassOperand = Class(y, defs) != null ? x : y;
                var target = Class(ReferenceEquals(klassOperand, x) ? y : x, defs);
                if (target == null || klassOperand is not LocalVariable klass || !defs.TryGetValue(klass, out var load)
                    || load is not { OpCode: OpCode.Move, NativeReadSize: 8,
                        Operands: [_, MemoryOperand { Base: LocalVariable source, Addend: 0, Index: null, Scale: 0 }] }
                    || !target.IsSealed || target.IsValueType || target.IsInterface
                    || target is SzArrayTypeAnalysisContext or PointerTypeAnalysisContext or ByRefTypeAnalysisContext
                        or RuntimeClassTypeAnalysisContext or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext
                        or GenericParameterTypeAnalysisContext
                    || !SealedClassCastRecovery.ClosedTarget(target)
                    || source.Type is not { IsValueType: false }
                    || source.Type is PointerTypeAnalysisContext or ByRefTypeAnalysisContext or RuntimeClassTypeAnalysisContext
                    // (BDSP fork) `this` of an instance method, never reassigned, counts as non-null (callvirt null-checks it;
                    // the native exact compare loads [this] unconditionally) - see InlineClassTestRecovery
                    || !(source.IsThis && !method.IsStatic && !cfg.Instructions.Any(i => ReferenceEquals(i.Destination, source)))
                        && !DominatingReferenceGuardProof.NonNullAt(method, source, block)
                        && !KlassLoadFaultsFirst(cfg, block, load, n, source)) continue;
                var result = new LocalVariable("sealed_isinst_" + block.ID + "_" + n, new(null, "sealed_isinst_" + block.ID + "_" + n), target);
                method.Locals.Add(result);
                block.Instructions.Insert(n, new(test.Index, OpCode.IsInst, result, target, source));
                n++;
                // klass(x) != T  <=>  (x as T) == null, for a non-null x and a sealed T
                test.OpCode = test.OpCode == OpCode.CheckNotEqual ? OpCode.CheckEqual : OpCode.CheckNotEqual;
                test.SetOperands(flag, result, new Immediate(0));
                RetypeSelect(cfg, block, source, result, target);
                changes++;
            }
        }
        return changes;
    }
}
