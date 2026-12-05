using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// (gap-battlelogic r2) An element access whose byte offset clang keeps in its own register, stepped in lockstep with a
/// counter but never started from a constant: PokeSet.Remove's shift loop `m_bpp[j - 1] = m_bpp[j]` has
/// `x23 = -x10` (x10 = -0x18 - 8*i, decremented beside the search counter) and `x23 += 8` beside `j++`, the store
/// `str x20, [x22 + x23]`. InductionArrayAccessRecovery needs a constant start, so the access stays a raw memory store.
///
/// Proof: a forward data-flow over the method's 64-bit integer locals whose every definition is affine (a constant, a copy,
/// +/- a constant, * or &lt;&lt; a constant, constant - local) in locals of the same kind. The facts are X == K*Y + C
/// (mod 2^64; Y may be absent: X == C), closed under composition and under inversion of K = +/-1; a definition of X
/// rewrites the facts through X (X = X + c keeps every relation, shifted) and drops the rest. At a merge a fact survives
/// when every predecessor implies it: it holds there, both sides are constants satisfying it, or both are expressed
/// through one common local; two constants on every way in give the one line through them (x = -24, i = 0 on entry and
/// x = -32, i = 1 around the loop: x = -8*i - 24). Iterated to a fixpoint (bounded; any overflow of the bounds refuses
/// the whole method).
///
/// An access [arr + O + A] (or [P + A], P = arr + O added in the access's block with the array not written between) of a
/// scalar or reference element, at exactly the element's width, where the facts at the address give O == size*Z + C with
/// (C + A - 0x20) a multiple of size, becomes arr[Z + (C + A - 0x20)/size] - Z as it is at the address (the index is
/// computed there, into a fresh local). Mod 2^64 the address is exactly the one the native code forms, so the element is
/// the one it reads or writes. A Z whose offset term is zero is preferred (an existing j - 1 local), then the smallest.
/// </summary>
public static class RelationalOffsetAccessRecovery
{
    private const int MaxFacts = 1500;
    private const int MaxRounds = 40;
    private const long MaxFactor = 1 << 16;

    private readonly record struct Fact(LocalVariable X, LocalVariable? Y, long K, long C);

    // one definition's affine form: D = M*S + N (S null: D = N)
    private readonly record struct Affine(LocalVariable? S, long M, long N);

    [System.ThreadStatic] private static bool _overflow;

    public static int Run(MethodAnalysisContext method, ref int nextIndex)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        if (graph.Instructions.Any(i => i.OpCode == OpCode.Phi)) return 0;
        var tracked = Tracked(graph);
        if (tracked.Count == 0) return 0;
        var candidates = Candidates(graph, tracked);
        if (candidates.Count == 0) return 0;
        _overflow = false;
        var (stateIn, ok) = Solve(graph, tracked);
        if (!ok) return 0;
        var system = method.AppContext.SystemTypes;
        var count = 0;
        foreach (var (block, access, slot, array, offset, addend, addressAdd) in candidates)
        {
            if (!stateIn.TryGetValue(block, out var inState)) continue;
            // the facts where the address is formed: at the add for [P + A], at the access for [arr + O + A]
            var at = addressAdd ?? access;
            var facts = new HashSet<Fact>(inState);
            foreach (var instruction in block.Instructions)
            {
                if (ReferenceEquals(instruction, at)) break;
                Transfer(facts, instruction, tracked);
            }
            if (_overflow) return count;
            var arrayType = (SzArrayTypeAnalysisContext)array.Type!;
            var element = arrayType.ElementType;
            var scalar = element.IsEnumType ? element.EnumUnderlyingType : element;
            if (scalar == null || element.IsValueType && !TypeSizes.IsScalarValueType(scalar)) continue;
            long size = element.IsValueType ? TypeSizes.UnboxedSize(scalar, 8) : 8;
            var width = slot == 0 ? access.NativeWriteSize : access.NativeReadSize;
            if (size <= 0 || width != size) continue;
            Fact? best = null; long bestBias = 0;
            foreach (var fact in facts.Where(f => ReferenceEquals(f.X, offset) && f.Y != null && f.K == size
                         && f.Y.Type?.FullName is "System.Int32" or "System.Int64" or "System.UInt64")
                         .OrderBy(f => method.Locals.IndexOf(f.Y!)))
            {
                var rel = unchecked(fact.C + addend - 0x20);
                if (rel % size != 0) continue;
                var bias = rel / size;
                if (System.Math.Abs(bias) > 1 << 20) continue;
                if (best == null || System.Math.Abs(bias) < System.Math.Abs(bestBias)) { best = fact; bestBias = bias; }
            }
            // (gap-battlelogic r4) O a constant at the address: a constant element
            if (best == null && facts.FirstOrDefault(f => ReferenceEquals(f.X, offset) && f.Y == null) is { X: not null } constantFact
                && unchecked(constantFact.C + addend - 0x20) is var constantRel and >= 0 and < 1 << 24 && constantRel % size == 0)
            {
                access.SetOperand(slot, new ArrayAccess(array, new Immediate(constantRel / size)));
                if (slot == 0) access.NativeWriteSize = 0; else access.NativeReadSize = 0;
                if (slot == 1 && access.Operands[0] is LocalVariable { Type: null } constLoaded && !method.ParameterLocals.Contains(constLoaded)
                    && graph.Instructions.Count(d => ReferenceEquals(d.Destination, constLoaded)) == 1)
                { constLoaded.Type = element; InductionArrayAccessRecovery.LateTyped(method, constLoaded); }
                count++;
                continue;
            }
            if (best is not { Y: { } root }) continue;
            var stem = "relational_" + nextIndex + "_"; var temps = 0;
            LocalVariable Temp(TypeAnalysisContext type) { var n = stem + temps++; var l = new LocalVariable(n, new Register(null, n), type); method.Locals.Add(l); return l; }
            var prefix = new List<Instruction>();
            IOperand index;
            if (root.Type!.FullName == "System.Int32")
            {
                if (bestBias == 0) index = root;
                else { var t = Temp(system.SystemInt32Type); prefix.Add(new Instruction(nextIndex++, OpCode.Add, t, root, new Immediate(bestBias))); index = t; }
            }
            else
            {
                IOperand wide = root;
                if (bestBias != 0) { var w = Temp(system.SystemInt64Type); prefix.Add(new Instruction(nextIndex++, OpCode.Add, w, root, new Immediate(bestBias))); wide = w; }
                var t = Temp(system.SystemInt32Type);
                prefix.Add(new Instruction(nextIndex++, OpCode.NumericConvert, t, system.SystemInt32Type, system.SystemInt64Type, wide));
                index = t;
            }
            // [P + A]: the array is taken where the address was formed too (it is not written between, checked below - a snapshot
            // keeps the IL honest should a later pass move things)
            var position = block.Instructions.IndexOf(at);
            block.Instructions.InsertRange(position, prefix);
            if (prefix.Count > 0)
                foreach (var branch in graph.Instructions)
                for (var s = 0; s < branch.Operands.Count; s++)
                    if (ReferenceEquals(branch.Operands[s], at)) branch.SetOperand(s, prefix[0]);
            access.SetOperand(slot, new ArrayAccess(array, index));
            if (slot == 0) access.NativeWriteSize = 0; else access.NativeReadSize = 0;
            if (slot == 1 && access.Operands[0] is LocalVariable { Type: null } loaded && !method.ParameterLocals.Contains(loaded)
                && graph.Instructions.Count(d => ReferenceEquals(d.Destination, loaded)) == 1)
            { loaded.Type = element; InductionArrayAccessRecovery.LateTyped(method, loaded); }
            count++;
        }
        return count;
    }

    // 64-bit integer locals (or untyped ones) whose every definition is affine in constants and locals of the set, never
    // address-taken
    private static HashSet<LocalVariable> Tracked(ISILControlFlowGraph graph)
    {
        var defs = new Dictionary<LocalVariable, List<Instruction>>(ReferenceEqualityComparer.Instance);
        var addressTaken = new HashSet<LocalVariable>(ReferenceEqualityComparer.Instance);
        foreach (var instruction in graph.Instructions)
        {
            if (instruction.Destination is LocalVariable d)
            {
                if (!defs.TryGetValue(d, out var list)) defs[d] = list = [];
                list.Add(instruction);
            }
            foreach (var operand in instruction.Operands)
                if (operand is AddressOf { Target: LocalVariable taken }) addressTaken.Add(taken);
        }
        var set = new HashSet<LocalVariable>(ReferenceEqualityComparer.Instance);
        foreach (var (local, list) in defs)
            if (Wide(local) && !addressTaken.Contains(local) && list.All(d => Form(d) != null)) set.Add(local);
        bool changed;
        do
        {
            changed = false;
            foreach (var local in set.ToList())
                if (defs[local].Any(d => Form(d) is { S: { } s } && !set.Contains(s))) { set.Remove(local); changed = true; }
        } while (changed);
        return set;
    }

    private static bool Wide(LocalVariable local) => local.Type == null || local.Type.FullName is "System.Int64" or "System.UInt64";

    // the affine form of a definition, or null
    private static Affine? Form(Instruction d)
    {
        if (d.Destination is not LocalVariable) return null;
        switch (d)
        {
            case { OpCode: OpCode.Move, Operands: [_, Immediate i] }: return new Affine(null, 0, i.Value);
            case { OpCode: OpCode.Move, Operands: [_, LocalVariable s] } when Wide(s): return new Affine(s, 1, 0);
            case { OpCode: OpCode.Add, Operands: [_, LocalVariable s, Immediate i] } when Wide(s): return new Affine(s, 1, i.Value);
            case { OpCode: OpCode.Add, Operands: [_, Immediate i, LocalVariable s] } when Wide(s): return new Affine(s, 1, i.Value);
            case { OpCode: OpCode.Subtract, Operands: [_, LocalVariable s, Immediate i] } when Wide(s): return new Affine(s, 1, unchecked(-i.Value));
            case { OpCode: OpCode.Subtract, Operands: [_, Immediate i, LocalVariable s] } when Wide(s): return new Affine(s, -1, i.Value);
            case { OpCode: OpCode.Multiply, Operands: [_, LocalVariable s, Immediate { Value: >= -MaxFactor and <= MaxFactor } i] } when Wide(s): return new Affine(s, i.Value, 0);
            case { OpCode: OpCode.Multiply, Operands: [_, Immediate { Value: >= -MaxFactor and <= MaxFactor } i, LocalVariable s] } when Wide(s): return new Affine(s, i.Value, 0);
            case { OpCode: OpCode.ShiftLeft, Operands: [_, LocalVariable s, Immediate { Value: >= 0 and <= 16 } i] } when Wide(s): return new Affine(s, 1L << (int)i.Value, 0);
            default: return null;
        }
    }

    private readonly record struct Candidate(Block Block, Instruction Access, int Slot, LocalVariable Array, LocalVariable Offset, long Addend, Instruction? AddressAdd);

    private static List<Candidate> Candidates(ISILControlFlowGraph graph, HashSet<LocalVariable> tracked)
    {
        var result = new List<Candidate>();
        Dictionary<LocalVariable, int>? defCount = null;
        foreach (var block in graph.Blocks)
        foreach (var access in block.Instructions)
        {
            if (access is not { OpCode: OpCode.Move, Operands.Count: 2 }) continue;
            for (var slot = 0; slot < 2; slot++)
            {
                if (access.Operands[slot] is not MemoryOperand memory) continue;
                if (memory is { Base: LocalVariable { Type: SzArrayTypeAnalysisContext } array, Index: LocalVariable offset, Scale: 0 or 1 }
                    && tracked.Contains(offset))
                {
                    result.Add(new Candidate(block, access, slot, array, offset, memory.Addend, null));
                    continue;
                }
                // (gap-battlelogic r4) [Q + O] with Q = arr + c hoisted (one definition of Q, the array defined once): [arr + O + c + A]
                // (Net.Client.isServerVersionReady's peeled first iteration reads [stations + 0x20 + 0])
                if (memory is { Base: LocalVariable { Type: null } hoisted, Index: LocalVariable hoistedOffset, Scale: 0 or 1 } && tracked.Contains(hoistedOffset))
                {
                    defCount ??= graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
                        .ToDictionary(g => g.Key, g => g.Count(), (IEqualityComparer<LocalVariable>)ReferenceEqualityComparer.Instance);
                    if (defCount.GetValueOrDefault(hoisted) == 1
                        && graph.Instructions.First(i => ReferenceEquals(i.Destination, hoisted)) is { OpCode: OpCode.Add, Operands: [_, LocalVariable { Type: SzArrayTypeAnalysisContext } hoistedArray, Immediate { Value: >= 0 and < 0x10000 } hoistedBy] }
                        && defCount.GetValueOrDefault(hoistedArray) <= 1)
                        result.Add(new Candidate(block, access, slot, hoistedArray, hoistedOffset, memory.Addend + hoistedBy.Value, null));
                    continue;
                }
                if (memory is not { Base: LocalVariable { Type: null } p, Index: null, Scale: 0 } || tracked.Contains(p)) continue;
                var position = block.Instructions.IndexOf(access);
                Instruction? add = null;
                for (var k = position - 1; k >= 0; k--)
                    if (ReferenceEquals(block.Instructions[k].Destination, p)) { add = block.Instructions[k]; break; }
                if (add is not { OpCode: OpCode.Add, Operands: [_, LocalVariable left, LocalVariable right] }) continue;
                var (arr, off) = left.Type is SzArrayTypeAnalysisContext && tracked.Contains(right) ? (left, right)
                    : right.Type is SzArrayTypeAnalysisContext && tracked.Contains(left) ? (right, left) : (null, null);
                if (arr == null || off == null) continue;
                // P defined only here, the array not written between the add and the access
                defCount ??= graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
                    .ToDictionary(g => g.Key, g => g.Count(), (IEqualityComparer<LocalVariable>)ReferenceEqualityComparer.Instance);
                if (defCount.GetValueOrDefault(p) != 1) continue;
                var addAt = block.Instructions.IndexOf(add);
                var rewritten = false;
                for (var k = addAt + 1; k < position; k++)
                    if (ReferenceEquals(block.Instructions[k].Destination, arr)) rewritten = true;
                if (rewritten) continue;
                result.Add(new Candidate(block, access, slot, arr, off, memory.Addend, add));
            }
        }
        return result;
    }

    private static (Dictionary<Block, HashSet<Fact>> In, bool Ok) Solve(ISILControlFlowGraph graph, HashSet<LocalVariable> tracked)
    {
        var stateIn = new Dictionary<Block, HashSet<Fact>>();
        var stateOut = new Dictionary<Block, HashSet<Fact>>();
        var order = ReversePostOrder(graph);
        for (var round = 0; round < MaxRounds; round++)
        {
            var changed = false;
            foreach (var block in order)
            {
                HashSet<Fact>? merged = null;
                if (ReferenceEquals(block, graph.EntryBlock)) merged = [];
                else
                    foreach (var pred in block.Predecessors)
                    {
                        if (!stateOut.TryGetValue(pred, out var o)) continue;
                        merged = merged == null ? new HashSet<Fact>(o) : Meet(merged, o);
                    }
                if (merged == null) continue;
                if (_overflow) return (stateIn, false);
                if (stateIn.TryGetValue(block, out var old) && old.SetEquals(merged) && stateOut.ContainsKey(block)) continue;
                stateIn[block] = merged;
                var output = new HashSet<Fact>(merged);
                foreach (var instruction in block.Instructions) Transfer(output, instruction, tracked);
                if (_overflow) return (stateIn, false);
                if (!stateOut.TryGetValue(block, out var oldOut) || !oldOut.SetEquals(output)) { stateOut[block] = output; changed = true; }
            }
            if (!changed) return (stateIn, true);
        }
        return (stateIn, false);
    }

    private static List<Block> ReversePostOrder(ISILControlFlowGraph graph)
    {
        var seen = new HashSet<Block>();
        var post = new List<Block>();
        var stack = new Stack<(Block Block, int Next)>();
        stack.Push((graph.EntryBlock, 0)); seen.Add(graph.EntryBlock);
        while (stack.Count > 0)
        {
            var (block, next) = stack.Pop();
            if (next < block.Successors.Count)
            {
                stack.Push((block, next + 1));
                var succ = block.Successors[next];
                if (seen.Add(succ)) stack.Push((succ, 0));
            }
            else post.Add(block);
        }
        post.Reverse();
        return post;
    }

    // the facts both sides imply, plus the line through two constants pairs
    private static HashSet<Fact> Meet(HashSet<Fact> a, HashSet<Fact> b)
    {
        var result = new HashSet<Fact>();
        foreach (var f in a) if (Implies(b, f)) result.Add(f);
        foreach (var f in b) if (Implies(a, f)) result.Add(f);
        var ca = Constants(a); var cb = Constants(b);
        var both = ca.Keys.Where(cb.ContainsKey).ToList();
        foreach (var x in both)
        foreach (var y in both)
        {
            if (ReferenceEquals(x, y)) continue;
            long x1 = ca[x], x2 = cb[x], y1 = ca[y], y2 = cb[y];
            if (y1 == y2) continue;
            var dx = unchecked(x1 - x2); var dy = unchecked(y1 - y2);
            if (dy == long.MinValue || dx == long.MinValue || dx % dy != 0) continue;
            var k = dx / dy;
            if (k == 0 || System.Math.Abs(k) > MaxFactor) continue;
            var c = unchecked(x1 - k * y1);
            if (unchecked(k * y2 + c) != x2) continue;
            result.Add(new Fact(x, y, k, c));
        }
        Close(result);
        return result;
    }

    private static Dictionary<LocalVariable, long> Constants(HashSet<Fact> facts)
    {
        var d = new Dictionary<LocalVariable, long>(ReferenceEqualityComparer.Instance);
        foreach (var f in facts) if (f.Y == null) d[f.X] = f.C;
        return d;
    }

    private static bool Implies(HashSet<Fact> state, Fact f)
    {
        if (state.Contains(f)) return true;
        if (f.Y == null) return false;
        long? cx = null, cy = null;
        foreach (var g in state)
        {
            if (g.Y != null) continue;
            if (ReferenceEquals(g.X, f.X)) cx = g.C;
            else if (ReferenceEquals(g.X, f.Y)) cy = g.C;
        }
        if (cx != null && cy != null) return unchecked(f.K * cy.Value + f.C) == cx.Value;
        // both through one common local Z: X = K1*Z + C1, Y = K2*Z + C2 with K1 = K*K2, C1 = K*C2 + C
        foreach (var gx in state)
        {
            if (!ReferenceEquals(gx.X, f.X) || gx.Y == null) continue;
            foreach (var gy in state)
                if (ReferenceEquals(gy.X, f.Y) && ReferenceEquals(gy.Y, gx.Y)
                    && unchecked(f.K * gy.K) == gx.K && unchecked(f.K * gy.C + f.C) == gx.C) return true;
        }
        return false;
    }

    private static void Transfer(HashSet<Fact> facts, Instruction instruction, HashSet<LocalVariable> tracked)
    {
        if (instruction.Destination is not LocalVariable d) return;
        var form = tracked.Contains(d) ? Form(instruction) : null;
        if (form is { S: { } s0 } && !tracked.Contains(s0)) form = null;
        var fresh = new List<Fact>();
        if (form is { } f)
        {
            if (f.S == null) fresh.Add(new Fact(d, null, 0, f.N));
            else
            {
                var s = f.S;
                if (!ReferenceEquals(s, d)) fresh.Add(new Fact(d, s, f.M, f.N));
                foreach (var g in facts)
                {
                    if (!ReferenceEquals(g.X, s)) continue;
                    // d = M*(K*Y + C) + N
                    if (g.Y == null) fresh.Add(new Fact(d, null, 0, unchecked(f.M * g.C + f.N)));
                    else if (!ReferenceEquals(g.Y, d) && System.Math.Abs(unchecked(f.M * g.K)) <= MaxFactor)
                        fresh.Add(new Fact(d, g.Y, unchecked(f.M * g.K), unchecked(f.M * g.C + f.N)));
                }
                // d = d*M + N with M = +/-1: old d = M*(new d - N); every Z = K*old d + C stays, rewritten through new d
                if (ReferenceEquals(s, d) && f.M is 1 or -1)
                    foreach (var g in facts)
                        if (ReferenceEquals(g.Y, d) && !ReferenceEquals(g.X, d))
                            fresh.Add(new Fact(g.X, d, unchecked(g.K * f.M), unchecked(g.C - g.K * f.M * f.N)));
            }
        }
        facts.RemoveWhere(g => ReferenceEquals(g.X, d) || ReferenceEquals(g.Y, d));
        foreach (var g in fresh) facts.Add(g);
        if (fresh.Count > 0) Close(facts);
    }

    private static void Close(HashSet<Fact> facts)
    {
        bool changed;
        do
        {
            changed = false;
            var add = new List<Fact>();
            foreach (var g in facts)
            {
                if (g.Y == null) continue;
                if (g.K is 1 or -1)
                {
                    var inverse = new Fact(g.Y, g.X, g.K, unchecked(-g.K * g.C));
                    if (!facts.Contains(inverse)) add.Add(inverse);
                }
                foreach (var h in facts)
                {
                    if (!ReferenceEquals(h.X, g.Y)) continue;
                    // g: X = K1*Y + C1, h: Y = K2*Z + C2 -> X = K1*K2*Z + K1*C2 + C1
                    Fact composed;
                    if (h.Y == null) composed = new Fact(g.X, null, 0, unchecked(g.K * h.C + g.C));
                    else
                    {
                        if (ReferenceEquals(h.Y, g.X)) continue;
                        var k = unchecked(g.K * h.K);
                        if (k == 0 || System.Math.Abs(k) > MaxFactor) continue;
                        composed = new Fact(g.X, h.Y, k, unchecked(g.K * h.C + g.C));
                    }
                    if (!facts.Contains(composed)) add.Add(composed);
                }
            }
            foreach (var g in add) changed |= facts.Add(g);
            if (facts.Count > MaxFacts) { _overflow = true; return; }
        } while (changed);
    }
}
