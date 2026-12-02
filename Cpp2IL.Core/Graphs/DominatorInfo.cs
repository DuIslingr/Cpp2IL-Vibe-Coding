using System.Collections.Generic;
using System.Linq;

namespace Cpp2IL.Core.Graphs;

public class DominatorInfo
{
    public Dictionary<Block, List<Block>> DominanceTree = new();
    // (BDSP 2026-12-02) built on first use: on a graph where a thousand bounds checks share one throw block it costs
    // blocks x depth, and most DominatorInfo users only ask Dominates()
    private Dictionary<Block, HashSet<Block>>? _dominanceFrontier;
    public Dictionary<Block, HashSet<Block>> DominanceFrontier
    {
        get
        {
            if (_dominanceFrontier == null) { _dominanceFrontier = new(); CalculateDominanceFrontiers(_graph); }
            return _dominanceFrontier;
        }
    }
    public Dictionary<Block, Block?> ImmediateDominators = new();
    public Dictionary<Block, Block?> ImmediatePostDominators = new();
    public Dictionary<Block, HashSet<Block>> PostDominators = new();

    // (BDSP 2026-12-02) Full dominator sets cost O(blocks^2) time and memory: a 100 KB static constructor (a thousand bounds
    // checks, ~2,000 blocks) spent seconds here, and 40 passes build a DominatorInfo. The immediate dominators now come from the
    // Cooper-Harvey-Kennedy iteration over reverse postorder, and Dominates() from pre/post numbers of the dominator tree. The
    // result is the same maximal fixpoint the set iteration computed: the entry and every other block without predecessors are
    // roots (their set is themselves). A graph with blocks no root reaches (an unreachable cycle: its sets stay "every block")
    // falls back to the set iteration. The sets are built only when asked for.
    private Dictionary<Block, HashSet<Block>>? _dominators;
    public Dictionary<Block, HashSet<Block>> Dominators => _dominators ??= MaterializeDominators();

    private readonly ISILControlFlowGraph _graph;
    private Dictionary<Block, int>? _pre, _post;
    private bool _slow;

    /// <summary>The set iteration alone (the reference the fast path is tested against).</summary>
    internal static DominatorInfo SetIteration(ISILControlFlowGraph graph) => new(graph, true);

    public DominatorInfo(ISILControlFlowGraph graph) : this(graph, false) { }

    private DominatorInfo(ISILControlFlowGraph graph, bool setIteration)
    {
        // The post dominators are not actually used by anything.
        _graph = graph;
        if (setIteration || !CalculateImmediateDominatorsFast(graph))
        {
            _slow = true;
            _dominators = new();
            CalculateDominators(graph);
            CalculateImmediateDominators(graph);
        }

        BuildDominanceTree();
        if (!_slow) NumberDominanceTree(graph);
    }

    public bool Dominates(Block a, Block b)
    {
        if (a == b)
            return true;

        if (_slow)
            return Dominators.TryGetValue(b, out var bDominators) && Dominators.ContainsKey(a) && bDominators.Contains(a);

        // blocks added to the graph after this was built are unknown to it (the set version answered false too)
        if (!_pre!.TryGetValue(a, out var preA) || !_pre.TryGetValue(b, out var preB)) return false;
        return preA <= preB && _post![b] <= _post[a];
    }

    private bool CalculateImmediateDominatorsFast(ISILControlFlowGraph graph)
    {
        // roots: the entry, then every other block without predecessors, in graph order
        var roots = new List<Block> { graph.EntryBlock };
        foreach (var block in graph.Blocks)
            if (block != graph.EntryBlock && block.Predecessors.Count == 0) roots.Add(block);

        // postorder of a depth-first walk from the roots (iterative: the graphs can be thousands of blocks deep)
        var order = new Dictionary<Block, int>(graph.Blocks.Count);
        var postorder = new List<Block>(graph.Blocks.Count);
        var visited = new HashSet<Block>();
        var stack = new Stack<(Block block, int next)>();
        foreach (var root in roots)
        {
            if (!visited.Add(root)) continue;
            stack.Push((root, 0));
            while (stack.Count > 0)
            {
                var (block, next) = stack.Pop();
                if (next < block.Successors.Count)
                {
                    stack.Push((block, next + 1));
                    var successor = block.Successors[next];
                    if (successor != graph.EntryBlock && visited.Add(successor)) stack.Push((successor, 0));
                }
                else
                {
                    order[block] = postorder.Count;
                    postorder.Add(block);
                }
            }
        }

        foreach (var block in graph.Blocks)
            if (!visited.Contains(block)) return false;   // a block no root reaches: keep the set iteration's answer

        // idom by postorder index; -1 = a root (idom null). The virtual super-root has index postorder.Count.
        var superRoot = postorder.Count;
        var idom = new int[postorder.Count + 1];
        for (var i = 0; i < idom.Length; i++) idom[i] = -2;   // undefined
        idom[superRoot] = superRoot;
        var isRoot = new HashSet<Block>(roots);
        foreach (var root in roots) idom[order[root]] = superRoot;

        int Intersect(int x, int y)
        {
            while (x != y)
            {
                while (x < y) x = idom[x];
                while (y < x) y = idom[y];
            }
            return x;
        }

        var changed = true;
        while (changed)
        {
            changed = false;
            for (var i = postorder.Count - 1; i >= 0; i--)   // reverse postorder
            {
                var block = postorder[i];
                if (isRoot.Contains(block)) continue;
                var newIdom = -2;
                foreach (var predecessor in block.Predecessors)
                {
                    // a predecessor not walked (only the entry's own predecessors could be) or not yet processed adds nothing
                    if (!order.TryGetValue(predecessor, out var p) || idom[p] == -2) continue;
                    newIdom = newIdom == -2 ? p : Intersect(p, newIdom);
                }
                if (newIdom != -2 && idom[i] != newIdom)
                {
                    idom[i] = newIdom;
                    changed = true;
                }
            }
        }

        foreach (var block in graph.Blocks)
        {
            var i = order[block];
            ImmediateDominators[block] = idom[i] == superRoot || idom[i] < 0 ? null : postorder[idom[i]];
        }

        return true;
    }

    private void NumberDominanceTree(ISILControlFlowGraph graph)
    {
        _pre = new Dictionary<Block, int>(graph.Blocks.Count);
        _post = new Dictionary<Block, int>(graph.Blocks.Count);
        var counter = 0;
        var stack = new Stack<(Block block, int next)>();
        foreach (var block in graph.Blocks)
        {
            if (ImmediateDominators[block] != null || _pre.ContainsKey(block)) continue;
            _pre[block] = counter++;
            stack.Push((block, 0));
            while (stack.Count > 0)
            {
                var (current, next) = stack.Pop();
                if (DominanceTree.TryGetValue(current, out var children) && next < children.Count)
                {
                    stack.Push((current, next + 1));
                    var child = children[next];
                    _pre[child] = counter++;
                    stack.Push((child, 0));
                }
                else
                    _post[current] = counter++;
            }
        }
    }

    private Dictionary<Block, HashSet<Block>> MaterializeDominators()
    {
        var result = new Dictionary<Block, HashSet<Block>>();
        foreach (var block in _graph.Blocks)
        {
            var set = new HashSet<Block>();
            for (Block? runner = block; runner != null; runner = ImmediateDominators.GetValueOrDefault(runner))
                set.Add(runner);
            result[block] = set;
        }
        return result;
    }

    private void BuildDominanceTree()
    {
        foreach (var block in ImmediateDominators.Keys)
        {
            var immediateDominator = ImmediateDominators[block];
            if (immediateDominator == null) continue;

            if (!DominanceTree.ContainsKey(immediateDominator))
                DominanceTree[immediateDominator] = [];

            DominanceTree[immediateDominator].Add(block);
        }
    }

    private void CalculateDominators(ISILControlFlowGraph graph)
    {
        var Dominators = _dominators!;
        Dominators.Clear();

        // Entry block dominates itself, all others are initialized with all blocks
        foreach (var block in graph.Blocks)
        {
            var dominators = new HashSet<Block>();

#if NET5_0_OR_GREATER
            dominators.EnsureCapacity(graph.Blocks.Count);
#endif

            if (block == graph.EntryBlock)
            {
                dominators.Add(block);
            }
            else
            {
                foreach (var graphBlock in graph.Blocks)
                    dominators.Add(graphBlock);
            }

            Dominators[block] = dominators;
        }

        // Keep the same monotone intersection fixpoint. A changed predecessor
        // need not enqueue a block that is already scheduled; large joins used
        // to accumulate duplicate stack entries and repeat identical set work.
        var remaining = new Queue<Block>(graph.Blocks);
        var scheduled = new HashSet<Block>(graph.Blocks);
        var tempDoms = new HashSet<Block>();

#if NET5_0_OR_GREATER
        tempDoms.EnsureCapacity(graph.Blocks.Count);
#endif

        // Get dominators
        while (remaining.Count > 0)
        {
            var block = remaining.Dequeue();
            scheduled.Remove(block);

            if (block == graph.EntryBlock)
                continue;

            tempDoms.Clear();

            if (block.Predecessors.Count != 0)
            {
                foreach (var predecessor in Dominators[block.Predecessors[0]])
                    tempDoms.Add(predecessor);

                for (var i = 1; i < block.Predecessors.Count; i++)
                    tempDoms.IntersectWith(Dominators[block.Predecessors[i]]);
            }

            tempDoms.Add(block);

            // Given that all dominators can be at most the intersection of their predecessor dominators,
            // there is no case in which an entirely new dominator gets added to a dominator set.
            // this means that we do not have to compare all dominators by value; rather,
            // we can just compare if the amount of dominators is the same, as the only way for that
            // to be possible is for the same dominators to be in both sets.

            if (tempDoms.Count != Dominators[block].Count)
            {
                (Dominators[block], tempDoms) = (tempDoms, Dominators[block]);

                foreach (var successor in block.Successors)
                {
                    if(scheduled.Add(successor))remaining.Enqueue(successor);
                }
            }
        }
    }

    private void CalculatePostDominators(ISILControlFlowGraph graph)
    {
        PostDominators.Clear();

        foreach (var block in graph.Blocks)
        {
            if (block == graph.ExitBlock)
                PostDominators[block] = [block];
            else
                PostDominators[block] = new HashSet<Block>(graph.Blocks);
        }

        var remaining = new Stack<Block>(((IEnumerable<Block>)graph.Blocks).Reverse());

        while (remaining.Count > 0)
        {
            var block = remaining.Pop();

            if (block.Successors.Count == 0 && block != graph.ExitBlock)
                continue;

            var tempPostDoms = block.Successors.Count == 0
                ? new HashSet<Block>()
                : new HashSet<Block>(PostDominators[block.Successors[0]]);

            for (var i = 1; i < block.Successors.Count; i++)
                tempPostDoms.IntersectWith(PostDominators[block.Successors[i]]);

            tempPostDoms.Add(block);

            if (!tempPostDoms.SetEquals(PostDominators[block]))
            {
                PostDominators[block] = tempPostDoms;
                foreach (var predecessor in block.Predecessors)
                    remaining.Push(predecessor);
            }
        }
    }

    private void CalculateDominanceFrontiers(ISILControlFlowGraph graph)
    {
        var DominanceFrontier = _dominanceFrontier!;
        DominanceFrontier.Clear();

        foreach (var block in graph.Blocks)
            DominanceFrontier[block] = [];

        foreach (var block in graph.Blocks)
        {
            if (block.Predecessors.Count < 2) continue;

            foreach (var predecessor in block.Predecessors)
            {
                var runner = predecessor;

                while (runner != ImmediateDominators[block] && runner != null)
                {
                    // (BDSP 2026-12-02) already there: an earlier walk for this block passed here and went on up to its idom,
                    // so the rest of this walk adds nothing (a throw block shared by thousands of bounds checks made this
                    // blocks x depth)
                    if (!DominanceFrontier[runner].Add(block)) break;
                    runner = ImmediateDominators[runner];
                }
            }
        }
    }

    private void CalculateImmediatePostDominators(ISILControlFlowGraph graph)
    {
        foreach (var block in graph.Blocks)
            ImmediatePostDominators[block] = ClosestStrictDominator(block, PostDominators);
    }

    private void CalculateImmediateDominators(ISILControlFlowGraph graph)
    {
        foreach (var block in graph.Blocks)
            ImmediateDominators[block] = ClosestStrictDominator(block, _dominators!);
    }

    /// <summary>
    /// Returns the (post-)dominator of <paramref name="block"/> closest to it, i.e. its immediate
    /// (post-)dominator. The strict (post-)dominators of a block form a chain under the domination
    /// relation, so the closest one is simply the one with the largest (post-)dominator set.
    /// Returns null for the root (entry/exit) or any block with no strict (post-)dominators.
    /// </summary>
    private static Block? ClosestStrictDominator(Block block, Dictionary<Block, HashSet<Block>> dominators)
    {
        if (!dominators.TryGetValue(block, out var doms))
            return null;

        Block? closest = null;
        var closestCount = -1;

        foreach (var candidate in doms)
        {
            if (candidate == block)
                continue;

            var count = dominators[candidate].Count;
            if (count > closestCount)
            {
                closestCount = count;
                closest = candidate;
            }
        }

        return closest;
    }
}
