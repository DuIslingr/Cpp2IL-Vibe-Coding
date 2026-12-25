using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (gap-memory r23) clang schedules unrelated register loads into the blocks of an inlined class test: BoxNamePlate.Setup's
// `userParam as NaviParam` hierarchy-slot block also loads `v49.pokemonParam` between the slot load and the compare, so the class
// test kernels (SelectClassTestRecovery / InlineClassTestRecovery), which want the block to be the kernel alone, leave the raw
// Il2CppClass reads (+0x128 depth, +0xC8 hierarchy) as unmanaged loads. A block that ends in a depth compare (k.depth < T.depth) or
// a hierarchy-slot compare ([k.hierarchy + d*8 - 8] == T), both branch targets entered only from it: every instruction outside the
// compare's backward slice that is a plain register definition (no memory write, no call), whose result the rest of the block does
// not read, moves into both successors. The compare reads only class metadata (no stores, cannot throw), so each path runs the moved
// instruction exactly once, as before, only after the test instead of before it.
public static class ClassTestKernelSinking
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        var count = 0;
        foreach (var block in graph.Blocks.ToArray())
        {
            if (block.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump, Operands: [_, LocalVariable condition] }
                || block.Successors.Count != 2 || block.Successors.Distinct().Count() != 2
                || block.Successors.Any(s => ReferenceEquals(s, block) || s == graph.ExitBlock || s.Instructions.Any(i => i.OpCode == OpCode.Phi))) continue;
            // (gap-battleui r4) a successor entered from elsewhere too: after SelectClassTestRecovery the depth failure and the slot
            // failure share the `R = null` arm; only the select shape below may then move anything (and only on past the null test)
            var shared = block.Successors.Where(s => s.Predecessors.Count != 1).ToList();
            var defs = block.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
                .Where(g => g.Count() == 1).ToDictionary(g => g.Key, g => g.Single());
            // the compare's backward slice in this block (through Not / copies to the compare)
            var kernel = new HashSet<Instruction> { block.Instructions[^1] };
            var work = new Stack<LocalVariable>();
            work.Push(condition);
            while (work.TryPop(out var local))
            {
                if (!defs.TryGetValue(local, out var d) || !kernel.Add(d)) continue;
                foreach (var o in d.Operands.Skip(d.Destination != null ? 1 : 0))
                    foreach (var l in Locals(o)) work.Push(l);
            }
            // (gap-battleui r4) a slot read [x - 8] only next to the class's hierarchy table read [klass + 0xC8] (SimpleCamera
            // .ComputeBoundingSphereFast: a float compare whose slice reads an array element at -8 is no class test)
            if (!kernel.Any(IsDepthRead) && !(kernel.Any(IsSlotRead) && (block.Instructions.Any(IsHierarchyTableRead)
                || block.Predecessors is [var depthBlock] && depthBlock.Instructions.Any(IsHierarchyTableRead)))) continue;
            var moving = new List<Instruction>();
            for (var n = 0; n < block.Instructions.Count - 1; n++)
            {
                var i = block.Instructions[n];
                if (kernel.Contains(i) || i.OpCode == OpCode.Nop) continue;
                if (i is not { OpCode: OpCode.Move, NativeWriteSize: 0, Operands: [LocalVariable to, var from] } || from is MemoryOperand { Base: not LocalVariable }
                    || block.Instructions.Skip(n + 1).Any(later => later.Operands.Skip(later.Destination != null ? 1 : 0).Any(o => Locals(o).Contains(to))
                        || ReferenceEquals(later.Destination, to))
                    || Locals(from).Any(l => moving.Any(m => ReferenceEquals(m.Destination, l))
                        || block.Instructions.Skip(n + 1).Any(later => ReferenceEquals(later.Destination, l)))) { moving.Clear(); break; }
                moving.Add(i);
            }
            if (moving.Count == 0) continue;
            // both arms of a select (`r = x` / `r = null`) meeting in one block: the instructions go there once, so the arms stay the
            // bare select the kernel matches (each arm neither reads nor writes what moves)
            var arms = block.Successors;
            if (arms.All(a => a.Successors.Count == 1) && arms[0].Successors[0] is var meet && ReferenceEquals(arms[1].Successors[0], meet)
                && meet.Predecessors.Count == 2 && meet.Predecessors.All(arms.Contains) && meet != graph.ExitBlock && !meet.Instructions.Any(i => i.OpCode == OpCode.Phi)
                && arms.All(a => a.Instructions.All(i => moving.All(m => !ReferenceEquals(i.Destination, m.Destination)
                    && !i.Operands.Skip(i.Destination != null ? 1 : 0).Any(o => Locals(o).Contains((LocalVariable)m.Destination!))
                    && !Locals(m.Operands[1]).Contains(i.Destination as LocalVariable)))))
            {
                var blockBefore = block.Instructions.ToList();
                foreach (var i in moving) block.Instructions.Remove(i);
                meet.Instructions.InsertRange(0, moving);
                // (gap-battleui r4) and on past the select's null test when only the non-null side reads them (BoxNamePlate.Setup:
                // `naviParam == null || pokemonParam == null` - clang hoisted the second load, which cannot trap, above the first
                // test): the null side then is the depth failure's tail again (NullSelectTailEquivalence). A shared arm must be the
                // `R = null` one and the instructions must end past R's null test, so the other ways into that arm never run them.
                var tested = SinkPastNullTest(graph, meet, moving, r => shared.All(a => NullArmOf(a, r)));
                if (shared.Count > 0 && tested == null)
                {
                    foreach (var i in moving) meet.Instructions.Remove(i);
                    block.Instructions.Clear();
                    block.Instructions.AddRange(blockBefore);
                    continue;
                }
                count++;
                continue;
            }
            if (shared.Count > 0) continue;
            foreach (var i in moving) block.Instructions.Remove(i);
            var first = true;
            foreach (var successor in block.Successors)
            {
                var copies = moving.Select(i => first ? i : i.CloneWithIndex(nextIndex++)).ToList();
                successor.Instructions.InsertRange(0, copies);
                first = false;
            }
            count++;
        }
        return count;

        // a read of the class's hierarchy depth or of a hierarchy slot (the kernel this pass makes room for)
        bool IsDepthRead(Instruction i) => i.OpCode == OpCode.Move && i.Operands.Count == 2 && i.Operands[1] is MemoryOperand { Index: null } m
            && m.Addend == RuntimeMetadataLayout.HierarchyDepthOf(method) && m.Base is LocalVariable { Type: RuntimeClassTypeAnalysisContext };
        bool IsSlotRead(Instruction i) => i.OpCode == OpCode.Move && i.Operands.Count == 2 && i.Operands[1] is MemoryOperand { Index: null, Addend: -8 };
        bool IsHierarchyTableRead(Instruction i) => i.OpCode == OpCode.Move && i.Operands.Count == 2 && i.Operands[1] is MemoryOperand { Index: null, Addend: 0xC8, Base: LocalVariable { Type: RuntimeClassTypeAnalysisContext } };
    }

    // the moved instructions at the head of `meet`, which ends in a test of a select against null: into the non-null successor
    // when it is entered only from `meet` and every read of what they define lies in blocks it dominates
    // `R = null`, then on to the meet
    private static bool NullArmOf(Block arm, LocalVariable result)
    {
        var real = arm.Instructions.Where(i => i.OpCode is not (OpCode.Nop or OpCode.Jump)).ToArray();
        return real is [{ OpCode: OpCode.Move, Destination: LocalVariable r, Operands: [_, Immediate { Value: 0 }] }] && ReferenceEquals(r, result);
    }

    // the null side `n: flag = c` falls into a block `j` that only branches on that flag, which nothing else reads: n goes straight to the
    // successor c decides (BoxNamePlate.Setup: `naviParam == null || pokemonParam == null` as Z = 1 / Z = (p == null), then b.eq).
    // Returns the undo, or null when there is nothing to thread.
    private static System.Action? ThreadDecidedFlag(ISILControlFlowGraph graph, Block n)
    {
        if (n.Successors is not [var j] || j.Predecessors.Count < 2 || j == graph.ExitBlock
            || n.Instructions.LastOrDefault(i => i.OpCode is not (OpCode.Nop or OpCode.Jump)) is not { OpCode: OpCode.Move, Destination: LocalVariable flag, Operands: [_, Immediate value] }
            || j.Instructions.Where(i => i.OpCode != OpCode.Nop).ToArray() is not [{ OpCode: OpCode.ConditionalJump, Operands: [Block taken, LocalVariable read] }]
            || !ReferenceEquals(read, flag) || j.Successors.Count != 2) return null;
        if (graph.Blocks.Any(b => b.Instructions.Any(i => !ReferenceEquals(b, j) && i.Operands.Skip(i.Destination != null ? 1 : 0).SelectMany(Locals).Contains(flag)))) return null;
        var target = value.Value != 0 ? taken : j.Successors.First(b => !ReferenceEquals(b, taken));
        if (target == graph.ExitBlock || target.Instructions.Any(i => i.OpCode == OpCode.Phi) || j.Instructions.Any(i => i.OpCode == OpCode.Phi)) return null;
        Retarget(n, j, target);
        return () => Retarget(n, target, j);
    }

    private static void Retarget(Block from, Block oldTarget, Block newTarget)
    {
        for (var i = 0; i < from.Successors.Count; i++)
            if (ReferenceEquals(from.Successors[i], oldTarget)) from.Successors[i] = newTarget;
        oldTarget.Predecessors.Remove(from);
        newTarget.Predecessors.Add(from);
        foreach (var jump in from.Instructions.Where(i => i.OpCode is OpCode.Jump or OpCode.ConditionalJump))
            if (jump.Operands.Count > 0 && ReferenceEquals(jump.Operands[0], oldTarget)) jump.SetOperand(0, newTarget);
    }

    private static LocalVariable? SinkPastNullTest(ISILControlFlowGraph graph, Block meet, List<Instruction> moved, System.Func<LocalVariable, bool> accept)
    {
        if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_SINK") == "1") System.Console.Error.WriteLine($"SINK meet b{meet.ID} last {meet.Instructions.LastOrDefault()} succ {meet.Successors.Count}");
        if (meet.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump, Operands: [Block taken, LocalVariable condition] }
            || meet.Successors.Count != 2) return null;
        var inverted = false;
        Instruction? test = null;
        var current = condition;
        for (var n = 0; n < 8; n++)
        {
            var d = meet.Instructions.LastOrDefault(i => ReferenceEquals(i.Destination, current));
            if (d is { OpCode: OpCode.Not, Operands: [_, LocalVariable inner] }) { inverted = !inverted; current = inner; continue; }
            test = d; break;
        }
        if (test is not { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, LocalVariable selected, Immediate { Value: 0 }] } || !accept(selected)) return null;
        var nullTaken = (test.OpCode == OpCode.CheckEqual) != inverted;
        var nonNull = nullTaken ? meet.Successors.Single(b => !ReferenceEquals(b, taken)) : taken;
        var nullSide = meet.Successors.Single(b => !ReferenceEquals(b, nonNull));
        if (nonNull.Predecessors.Count != 1 || ReferenceEquals(nonNull, meet) || nonNull == graph.ExitBlock) return null;
        var defined = moved.Select(i => i.Destination).OfType<LocalVariable>().ToHashSet();
        if (Locals(test.Operands[1]).Any(defined.Contains)) return null;
        if (!ReadsDominated() && (nullSide.Predecessors.Count != 1 || ThreadDecidedFlag(graph, nullSide) is not { } undo || !Undo(undo))) return null;
        foreach (var i in moved) meet.Instructions.Remove(i);
        nonNull.Instructions.InsertRange(0, moved);
        return selected;

        // the threaded edge stays only when it makes every read dominated
        bool Undo(System.Action undo)
        {
            if (ReadsDominated()) return true;
            undo();
            return false;
        }

        bool ReadsDominated()
        {
            var dominance = new DominatorInfo(graph);
            foreach (var b in graph.Blocks)
                foreach (var i in b.Instructions)
                {
                    if (moved.Contains(i)) continue;
                    if (!i.Operands.Skip(i.Destination != null ? 1 : 0).SelectMany(Locals).Any(defined.Contains)) continue;
                    if (!dominance.Dominates(nonNull, b)) { if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_SINK") == "1") System.Console.Error.WriteLine($"SINK read outside b{b.ID}: {i}"); return false; }
                }
            return true;
        }
    }

    private static IEnumerable<LocalVariable> Locals(IOperand operand) => operand switch
    {
        LocalVariable l => [l],
        MemoryOperand m => new[] { m.Base, m.Index }.OfType<LocalVariable>(),
        FieldReference f => Locals(f.Local).Concat(f.Parent is { } p ? Locals(p) : []),
        AddressOf a => Locals(a.Target),
        ArrayAccess aa => Locals(aa.Array).Concat(Locals(aa.Index)),
        ArrayLength al => Locals(al.Array),
        _ => [],
    };
}
