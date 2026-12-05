using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (BDSP gap-eh round 4) `x as T` feeding one consumer: clang copies the consumer into both outcomes of the class test.
//
//   depth fails:   op_Equality(null, null) ...        <- the consumer, with the "not an instance" result folded to 0
//   select join:   op_Equality(R, null) ...            <- the same consumer reading the selected R (x or null)
//
// Same(): the region entered at `zero` does exactly what the region entered at `value` does when `selected` is null there:
// instruction for instruction the same operations, where `zero` reads the constant 0 (or a local it set to 0 for the
// purpose) at the places `value` reads `selected`; both regions branch on the same conditions (Not chains and pure jump
// trampolines see through) until they reach the same blocks. Locals each side writes under its own name are read only
// inside its own region, so after the regions meet nothing can tell which one ran. The value side may not read what
// `differing` blocks define (they run on one way in only): the caller sends the zero side's entry to the value side's.
internal static class NullSelectTailEquivalence
{
    private const int MaxPairs = 16;
    [System.ThreadStatic] internal static int MissLine;
    private static bool Fail([System.Runtime.CompilerServices.CallerLineNumber] int line = 0) { MissLine = line; return false; }

    // (gap-battleui r4) pure loads the value side runs and the zero side does not (clang hoisted a non-trapping load above the
    // null test into the select's join: BoxNamePlate.Setup's pokemonParam), read nowhere on the matched regions
    [System.ThreadStatic] private static HashSet<LocalVariable>? _skippedLoads;
    // (gap-battleui r4) value-side edges a decided branch never takes on the null path (the non-null arm of `R == null`)
    [System.ThreadStatic] private static HashSet<(Block, Block)>? _decidedAway;
    [System.ThreadStatic] private static bool _tolerant;

    public static bool Same(ISILControlFlowGraph cfg, Block zero, Block value, LocalVariable selected, IReadOnlyCollection<Block> differing)
    {
        if (NullFaultFirst(cfg, zero, value, selected)) return true;
        // the strict comparison first (as before); only when it fails, the tolerant one (skipped loads, decided branches)
        _tolerant = false;
        if (SameCore(cfg, zero, value, selected, differing)) return true;
        var strictMiss = MissLine;
        _skippedLoads = new HashSet<LocalVariable>();
        _decidedAway = new HashSet<(Block, Block)>();
        _tolerant = true;
        try { if (SameCore(cfg, zero, value, selected, differing)) return true; MissLine = strictMiss; return false; }
        finally { _skippedLoads = null; _decidedAway = null; _tolerant = false; }
    }

    private static bool SameCore(ISILControlFlowGraph cfg, Block zero, Block value, LocalVariable selected, IReadOnlyCollection<Block> differing)
    {
        var pairs = new Dictionary<Block, Block>();
        var valueSide = new HashSet<Block>();
        var zeroSide = new HashSet<Block>();
        var map = new Dictionary<LocalVariable, LocalVariable>();
        var zeroLocals = new HashSet<LocalVariable>();
        var pending = new Queue<(Block, Block)>();
        if (!Enqueue(cfg, zero, value, pairs, zeroSide, valueSide, pending, differing)) return Fail();
        while (pending.TryDequeue(out var pair))
        {
            var (a, b) = pair;
            zeroSide.Add(a);
            if (!SameBlock(cfg, a, b, selected, ReferenceEquals(a, Follow(cfg, zero)), map, zeroLocals, zeroSide, valueSide, differing, out var next))
            {
                if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_NULLTAIL") == "1") System.Console.Error.WriteLine($"NULLTAIL b{a.ID} vs b{b.ID}: inner L{MissLine}");
                return Fail();
            }
            foreach (var (x, y) in next)
                if (!Enqueue(cfg, x, y, pairs, zeroSide, valueSide, pending, differing)) return Fail();
        }
        if (zeroSide.Overlaps(valueSide)) return Fail();
        if (_skippedLoads is { Count: > 0 } && zeroSide.Concat(valueSide).SelectMany(b => b.Instructions).Any(i => Reads(i).Any(o => _skippedLoads.Any(l => Uses(o, l))))) return Fail();
        // names each side writes for itself never leave it
        foreach (var (x, y) in map)
            if (!ReferenceEquals(x, y) && (ReadOutside(cfg, x, zeroSide) || ReadOutside(cfg, y, valueSide))) return Fail();
        foreach (var z in zeroLocals)
            if (!ReferenceEquals(z, selected) && ReadOutside(cfg, z, zeroSide)) return Fail();
        // the value side's inputs are the zero side's, except what the differing blocks define
        var changed = differing.SelectMany(b => b.Instructions).Select(i => i.Destination).OfType<LocalVariable>()
            .Where(l => !ReferenceEquals(l, selected)).ToHashSet();
        if (valueSide.SelectMany(b => b.Instructions).Any(i => Reads(i).Any(o => changed.Any(l => Uses(o, l))))) return Fail();
        // the selected value read after the regions meet: the zero side must have set it to 0 itself, on entry
        var after = new HashSet<Block>();
        var walk = new Queue<Block>(zeroSide.Concat(valueSide).SelectMany(b => b.Successors.Where(s => _decidedAway == null || !_decidedAway.Contains((b, s))))
            .Where(b => !zeroSide.Contains(b) && !valueSide.Contains(b)));
        while (walk.TryDequeue(out var reached))
            if (!zeroSide.Contains(reached) && !valueSide.Contains(reached) && after.Add(reached))
                foreach (var next in reached.Successors) walk.Enqueue(next);
        if (after.SelectMany(b => b.Instructions).Any(i => Reads(i).Any(o => Uses(o, selected)))
            && !zero.Instructions.Any(i => i is { OpCode: OpCode.Move, Operands: [LocalVariable d, Immediate { Value: 0 }] }
                && ReferenceEquals(d, selected))) return Fail();
        return true;
    }

    private static bool Enqueue(ISILControlFlowGraph cfg, Block a, Block b, Dictionary<Block, Block> pairs, HashSet<Block> zeroSide, HashSet<Block> valueSide,
        Queue<(Block, Block)> pending, IReadOnlyCollection<Block> differing)
    {
        a = Follow(cfg, a); b = Follow(cfg, b);
        if (ReferenceEquals(a, b)) return true;
        if (ReferenceEquals(a, cfg.ExitBlock) || ReferenceEquals(b, cfg.ExitBlock) || differing.Contains(a) || differing.Contains(b)) return Fail();
        if (pairs.TryGetValue(a, out var known)) return ReferenceEquals(known, b);
        if (pairs.Count >= MaxPairs || valueSide.Contains(b) || zeroSide.Contains(a) || zeroSide.Contains(b) || valueSide.Contains(a)) return Fail();
        pairs[a] = b; valueSide.Add(b);
        pending.Enqueue((a, b));
        return true;
    }

    // a block holding nothing but a jump
    // (gap-battleui r4) both sides fault with NullReferenceException before doing anything else: the zero side throws it (or loads
    // through a local it has just set to 0, read nowhere else) and the value side's first act dereferences the selected value, null
    // there (DebugMenuCell.ChangedControllerParameter: `(cell.value as Item).type` - the depth failure's copy of the consumer reads
    // [0 + 0x10], the join reads [R + 0x10] first)
    private static bool NullFaultFirst(ISILControlFlowGraph cfg, Block zero, Block value, LocalVariable selected)
    {
        var thrower = Follow(cfg, zero);
        if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_NULLTAIL") == "1")
            System.Console.Error.WriteLine($"NULLFAULT b{zero.ID}->b{thrower.ID} [{string.Join("; ", thrower.Instructions.Take(3))}] vs b{value.ID} first {Follow(cfg, value).Instructions.FirstOrDefault(i => i.OpCode != OpCode.Nop)} selected {selected}");
        var first = Follow(cfg, value).Instructions.FirstOrDefault(i => i.OpCode != OpCode.Nop);
        if (!(first is { OpCode: OpCode.Move, Operands: [LocalVariable, var read] } && Dereferences(read, selected))) return false;
        var real = thrower.Instructions.Where(i => i.OpCode is not (OpCode.Nop or OpCode.Jump)).ToList();
        if (real is [{ OpCode: OpCode.Throw, Operands: [TypeAnalysisContext { FullName: "System.NullReferenceException" }] }]) return true;
        // registers set to 0, then (on into a single successor: MenuInstance.Remove's depth failure `x = 0` falls into the
        // consumer's null copy, which reads [x + 0x10]) a load through one of them: the fault, before any effect
        var zeros = new HashSet<LocalVariable>();
        var block = thrower;
        for (var hop = 0; hop < 4; hop++)
        {
            foreach (var i in block.Instructions.Where(i => i.OpCode is not (OpCode.Nop or OpCode.Jump)))
            {
                if (i is { OpCode: OpCode.Move, Operands: [LocalVariable z, Immediate { Value: 0 }] }) { zeros.Add(z); continue; }
                return i is { OpCode: OpCode.Move, Operands: [LocalVariable, var load] } && zeros.Any(z => Dereferences(load, z));
            }
            if (block.Successors is not [var next] || next == cfg.ExitBlock || ReferenceEquals(next, value)) return false;
            block = next;
        }
        return false;
    }

    private static bool Dereferences(IOperand read, LocalVariable local)
        => read is MemoryOperand { Base: LocalVariable b } && ReferenceEquals(b, local)
           || read is FieldReference { Local: var l, Parent: null } && ReferenceEquals(l, local);

    private static Block Follow(ISILControlFlowGraph cfg, Block block)
    {
        for (var n = 0; n < 8 && !ReferenceEquals(block, cfg.ExitBlock) && block.Successors.Count == 1
             && block.Instructions.All(i => i.OpCode is OpCode.Nop or OpCode.Jump); n++)
            block = block.Successors[0];
        return block;
    }

    // the two sides' instruction streams from a and b, in lockstep: a block running out first continues into its only
    // successor (clang splits the copies at different places), until both end together; then how they leave
    private static bool SameBlock(ISILControlFlowGraph cfg, Block a, Block b, LocalVariable selected, bool entry,
        Dictionary<LocalVariable, LocalVariable> map, HashSet<LocalVariable> zeroLocals, HashSet<Block> zeroBlocks, HashSet<Block> valueBlocks,
        IReadOnlyCollection<Block> differing, out List<(Block, Block)> next)
    {
        next = [];
        var (bodyA, condA) = Split(cfg, a);
        var (bodyB, condB) = Split(cfg, b);
        if (a.Instructions.Any(i => i.OpCode == OpCode.Phi) || b.Instructions.Any(i => i.OpCode == OpCode.Phi)) return Fail();
        var qa = new Queue<Instruction>(bodyA); var qb = new Queue<Instruction>(bodyB);
        var valueConstants = new Dictionary<LocalVariable, long>();
        var decidedSteps = 0;
        var zeroConsumed = 0;   // zero-side instructions matched since `a` became the current block
        // the value side reached the zero side's current block itself: the rest is the same code
        bool EndSame() => true;
        // the zero side's own writes of 0: to the selected value (on entry: R is null from there on, as on the value side), or
        // to a private local it reads in R's place
        bool SkipZero(Instruction i)
        {
            if (i is not { OpCode: OpCode.Move, Operands: [LocalVariable d, Immediate { Value: 0 }] }) return Fail();
            if (ReferenceEquals(d, selected)) { if (entry) zeroLocals.Add(selected); return true; }
            if (cfg.Instructions.Count(x => ReferenceEquals(x.Destination, d)) == 1) { zeroLocals.Add(d); return true; }
            return Fail();
        }
        bool Advance(ref Block current, ref (IOperand root, bool whenTrue, Block target)? condition, Queue<Instruction> queue, HashSet<Block> side, Block other)
        {
            if (condition != null || current.Successors.Count != 1
                || current.Instructions.LastOrDefault(i => i.OpCode != OpCode.Nop)?.OpCode is OpCode.Return or OpCode.IndirectJump) return Fail();
            var successor = current.Successors[0];
            if (ReferenceEquals(successor, cfg.ExitBlock) || ReferenceEquals(successor, other) || differing.Contains(successor)
                || zeroBlocks.Contains(successor) || valueBlocks.Contains(successor) || successor.Instructions.Any(i => i.OpCode == OpCode.Phi)) return Fail();
            current = successor; side.Add(successor);
            var (body, cond) = Split(cfg, successor);
            condition = cond;
            foreach (var i in body) queue.Enqueue(i);
            return true;
        }
        for (var steps = 0; ; steps++)
        {
            if (steps > 64) return Fail();
            while (qa.Count > 0 && SkipZero(qa.Peek())) qa.Dequeue();
            // a value-side pure load into a local defined once, unmatched by the zero side's next instruction: skipped (checked unread
            // on both regions at the end)
            while (_tolerant && qb.Count > 0 && qb.Peek() is { OpCode: OpCode.Move, NativeWriteSize: 0, Operands: [LocalVariable loaded, FieldReference or MemoryOperand] } load
                   && !ReferenceEquals(loaded, selected) && cfg.Instructions.Count(x => ReferenceEquals(x.Destination, loaded)) == 1
                   && !(qa.Count > 0 && qa.Peek() is { OpCode: OpCode.Move, Operands: [LocalVariable, var otherSource] } && Equals(otherSource.ToString(), load.Operands[1].ToString())))
            {
                _skippedLoads?.Add(loaded);
                qb.Dequeue();
            }
            // (gap-battleui r4) the value side's tests of the selected value against null (null here) and flags set to constants on
            // this path, read only by branches: known values, the branch they feed decided below
            while (_tolerant && qb.Count > 0 && (qb.Peek() is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [LocalVariable testFlag, LocalVariable tested, Immediate { Value: 0 }] } nullTest
                       && ReferenceEquals(tested, selected) && OnlyBranchRead(cfg, testFlag)
                       ? valueConstants.TryAdd(testFlag, nullTest.OpCode == OpCode.CheckEqual ? 1 : 0) || true
                       : qb.Peek() is { OpCode: OpCode.Move, Operands: [LocalVariable constFlag, Immediate constant] } && constFlag.Type?.FullName == "System.Boolean"
                         && OnlyBranchRead(cfg, constFlag) && (valueConstants[constFlag] = constant.Value) == constant.Value))
                qb.Dequeue();
            if (qa.Count > 0 && qb.Count > 0)
            {
                if (!SameInstruction(qa.Dequeue(), qb.Dequeue(), selected, map, zeroLocals)) return Fail();
                zeroConsumed++;
                continue;
            }
            if (qa.Count == 0 && qb.Count == 0 && !(condB is { root: LocalVariable decidedRoot } && valueConstants.ContainsKey(decidedRoot))) break;
            if (qb.Count == 0 && condB is { root: LocalVariable knownRoot, whenTrue: var knownWhen, target: var knownTarget } && valueConstants.TryGetValue(knownRoot, out var known))
            {
                var decided = (known != 0) == knownWhen ? knownTarget : b.Successors.First(x => !ReferenceEquals(x, knownTarget));
                foreach (var away in b.Successors) if (!ReferenceEquals(away, decided)) _decidedAway?.Add((b, away));
                decided = Follow(cfg, decided);
                if (ReferenceEquals(decided, a) || zeroBlocks.Contains(decided))
                {
                    // the decided path re-enters the zero side's own region: from here both sides run the same blocks
                    if (ReferenceEquals(decided, a) && zeroConsumed == 0) return EndSame();
                    return Fail();
                }
                if (ReferenceEquals(decided, cfg.ExitBlock) || differing.Contains(decided) || valueBlocks.Contains(decided)
                    || decided.Instructions.Any(i => i.OpCode == OpCode.Phi) || ++decidedSteps > 8) return Fail();
                b = decided; valueBlocks.Add(decided);
                var (decidedBody, decidedCond) = Split(cfg, decided);
                condB = decidedCond;
                foreach (var i in decidedBody) qb.Enqueue(i);
                continue;
            }
            if (qa.Count == 0 ? !Advance(ref a, ref condA, qa, zeroBlocks, b) : !Advance(ref b, ref condB, qb, valueBlocks, a)) return Fail();
            if (qa.Count > 0 && zeroConsumed > 0 && ReferenceEquals(qa.Peek(), Split(cfg, a).Item1.FirstOrDefault())) zeroConsumed = 0;
        }
        // how each side leaves
        if (condA == null || condB == null)
        {
            if (condA != null || condB != null || a.Successors.Count != b.Successors.Count) return Fail();
            var lastA = a.Instructions.LastOrDefault(i => i.OpCode != OpCode.Nop);
            var lastB = b.Instructions.LastOrDefault(i => i.OpCode != OpCode.Nop);
            if (lastA?.OpCode is OpCode.IndirectJump || lastB?.OpCode is OpCode.IndirectJump || a.Successors.Count > 1) return Fail();
            for (var n = 0; n < a.Successors.Count; n++) next.Add((a.Successors[n], b.Successors[n]));
            return true;
        }
        var (rootA, takenWhenA, targetA) = condA.Value;
        var (rootB, takenWhenB, targetB) = condB.Value;
        if (!Operand(rootA, rootB, selected, map, zeroLocals)) return Fail();
        var otherA = a.Successors.First(s => !ReferenceEquals(s, targetA));
        var otherB = b.Successors.First(s => !ReferenceEquals(s, targetB));
        if (takenWhenA == takenWhenB) { next.Add((targetA, targetB)); next.Add((otherA, otherB)); }
        else { next.Add((targetA, otherB)); next.Add((otherA, targetB)); }
        return true;
    }

    private static bool SameInstruction(Instruction x, Instruction y, LocalVariable selected, Dictionary<LocalVariable, LocalVariable> map,
        HashSet<LocalVariable> zeroLocals)
    {
        if (x.OpCode != y.OpCode || x.Operands.Count != y.Operands.Count || x.NativeReadSize != y.NativeReadSize
            || x.NativeWriteSize != y.NativeWriteSize || (x.ImplicitDefinition == null) != (y.ImplicitDefinition == null)) return Fail();
        if (ReferenceEquals(y.Destination, selected) || ReferenceEquals(x.Destination, selected)) return Fail();
        var destination = DestinationIndex(x);
        if (destination != DestinationIndex(y)) return Fail();
        for (var k = 0; k < x.Operands.Count; k++)
        {
            if (k == destination)
            {
                if (y.Destination is not LocalVariable dy) return Fail();
                var dx = (LocalVariable)x.Destination!;
                if (zeroLocals.Contains(dx)) return Fail();
                if (map.TryGetValue(dx, out var known) ? !ReferenceEquals(known, dy) : map.Values.Contains(dy) && !ReferenceEquals(dx, dy)) return Fail();
                map[dx] = dy;
                continue;
            }
            if (!Operand(x.Operands[k], y.Operands[k], selected, map, zeroLocals)) return Fail();
        }
        return true;
    }

    // the block's operations, and for a two-way block the flag its jump decides on (through a private Not/copy chain),
    // whether the jump is taken when that flag is true, and the jump's target
    // a flag read only as a branch condition (directly or through Not / copies feeding one)
    private static bool OnlyBranchRead(ISILControlFlowGraph cfg, LocalVariable flag)
    {
        foreach (var i in cfg.Instructions)
        {
            if (!Reads(i).Any(o => Uses(o, flag))) continue;
            if (i.OpCode == OpCode.ConditionalJump) continue;
            if (i is { OpCode: OpCode.Not or OpCode.Move, Destination: LocalVariable chained } && chained.Type?.FullName == "System.Boolean"
                && cfg.Instructions.Where(x => Reads(x).Any(o => Uses(o, chained))).All(x => x.OpCode == OpCode.ConditionalJump)) continue;
            return false;
        }
        return true;
    }

    private static (List<Instruction>, (IOperand root, bool whenTrue, Block target)?) Split(ISILControlFlowGraph cfg, Block block)
    {
        var body = block.Instructions.Where(i => i.OpCode != OpCode.Nop).ToList();
        if (body.Count > 0 && body[^1].OpCode == OpCode.Jump) { body.RemoveAt(body.Count - 1); return (body, null); }
        if (body.Count == 0 || body[^1] is not { OpCode: OpCode.ConditionalJump, Operands: [Block target, var condition] } jump
            || block.Successors.Count != 2 || block.Successors.Distinct().Count() != 2 || !block.Successors.Contains(target))
            return (body, null);
        body.RemoveAt(body.Count - 1);
        var whenTrue = true;
        var consumer = jump;
        while (condition is LocalVariable flag)
        {
            var at = body.FindLastIndex(i => ReferenceEquals(i.Destination, flag));
            if (at < 0) break;
            var definition = body[at];
            var inverts = definition is { OpCode: OpCode.Not, Operands: [_, LocalVariable] } && flag.Type?.FullName == "System.Boolean";
            if (!inverts && definition is not { OpCode: OpCode.Move, Operands: [_, LocalVariable] }) break;
            // the chain's flag: written once, read only by the next link
            if (cfg.Instructions.Count(i => ReferenceEquals(i.Destination, flag)) != 1
                || cfg.Instructions.Any(i => !ReferenceEquals(i, consumer) && Reads(i).Any(o => Uses(o, flag)))) break;
            if (inverts) whenTrue = !whenTrue;
            condition = definition.Operands[1];
            consumer = definition;
            body.RemoveAt(at);
        }
        return (body, (condition, whenTrue, target));
    }

    private static bool Operand(IOperand x, IOperand y, LocalVariable selected, Dictionary<LocalVariable, LocalVariable> map,
        HashSet<LocalVariable> zeroLocals)
    {
        if (y is LocalVariable sy && ReferenceEquals(sy, selected))
            return x is Immediate { Value: 0 } || x is LocalVariable zx && zeroLocals.Contains(zx);
        switch (x)
        {
            case LocalVariable lx:
                if (zeroLocals.Contains(lx)) return y is Immediate { Value: 0 };
                if (map.TryGetValue(lx, out var mapped)) return ReferenceEquals(mapped, y);
                return ReferenceEquals(lx, y) && !map.Values.Contains(lx);
            case Immediate ix: return y is Immediate iy && ix.Value == iy.Value;
            case MemoryOperand mx:
                return y is MemoryOperand my && mx.Addend == my.Addend && mx.Scale == my.Scale
                    && (mx.Base == null ? my.Base == null : my.Base != null && Operand(mx.Base, my.Base, selected, map, zeroLocals))
                    && (mx.Index == null ? my.Index == null : my.Index != null && Operand(mx.Index, my.Index, selected, map, zeroLocals));
            case FieldReference fx:
                return y is FieldReference fy && ReferenceEquals(fx.Field, fy.Field) && fx.Offset == fy.Offset
                    && Operand(fx.Local, fy.Local, selected, map, zeroLocals)
                    && (fx.Parent == null ? fy.Parent == null : fy.Parent != null && Operand(fx.Parent, fy.Parent, selected, map, zeroLocals));
            case Block: return ReferenceEquals(x, y);
            default:
                // types, methods, fields, literals: the same object or an equal value, never anything holding a local
                return x is not (AddressOf or ArrayAccess or ArrayLength or PointerAccess)
                    && (ReferenceEquals(x, y) || x.Equals(y));
        }
    }

    // where an instruction's written local sits (a call's operand 0 is its target, the result operand 1), -1 for none
    private static int DestinationIndex(Instruction instruction)
        => instruction.Destination is not LocalVariable ? -1 : instruction.OpCode is OpCode.Call or OpCode.IndirectCall ? 1 : 0;

    private static IEnumerable<IOperand> Reads(Instruction instruction)
    {
        var destination = DestinationIndex(instruction);
        return instruction.Operands.Where((_, n) => n != destination);
    }

    private static bool ReadOutside(ISILControlFlowGraph cfg, LocalVariable local, HashSet<Block> region)
        => cfg.Blocks.Where(b => !region.Contains(b)).SelectMany(b => b.Instructions).Any(i => Reads(i).Any(o => Uses(o, local)));

    internal static bool Uses(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        MemoryOperand m => m.Base != null && Uses(m.Base, local) || m.Index != null && Uses(m.Index, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Uses(f.Parent, local),
        AddressOf a => Uses(a.Target, local),
        ArrayAccess a => ReferenceEquals(a.Array, local) || Uses(a.Index, local),
        ArrayLength a => ReferenceEquals(a.Array, local),
        PointerAccess p => ReferenceEquals(p.Base, local) || p.Index != null && Uses(p.Index, local),
        _ => false
    };
}
