using System.Collections.Generic;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// (BDSP 2026-12-02) Indexes of one unchanged graph for passes that prove many candidates against the same graph: every
/// definition of each local (in <see cref="ISILControlFlowGraph.Instructions"/> order), the block and position of each
/// instruction, and the dominator tree. The queries answer exactly what the whole-graph scans they replace answered; build a
/// new snapshot after changing the graph. Without it a pass scanning the graph per candidate is quadratic on huge methods.
/// </summary>
internal sealed class GraphSnapshot
{
    private readonly ISILControlFlowGraph _graph;
    private readonly Dictionary<LocalVariable, List<Instruction>> _definitions = new(ReferenceEqualityComparer.Instance);
    private Dictionary<Instruction, (Block Block, int Index, int Homes)>? _homes;
    private DominatorInfo? _dominance;

    public GraphSnapshot(ISILControlFlowGraph graph)
    {
        _graph = graph;
        foreach (var instruction in graph.Instructions)
            if (instruction.Destination is LocalVariable local)
            {
                if (!_definitions.TryGetValue(local, out var list)) _definitions[local] = list = [];
                list.Add(instruction);
            }
    }

    private static readonly List<Instruction> None = [];

    /// <summary>graph.Instructions.Where(i => ReferenceEquals(i.Destination, local))</summary>
    public List<Instruction> DefinitionsOf(LocalVariable local) => _definitions.TryGetValue(local, out var list) ? list : None;

    public DominatorInfo Dominance => _dominance ??= new DominatorInfo(_graph);

    private Dictionary<Instruction, (Block Block, int Index, int Homes)> Homes()
    {
        if (_homes != null) return _homes;
        _homes = new Dictionary<Instruction, (Block, int, int)>(ReferenceEqualityComparer.Instance);
        foreach (var block in _graph.Blocks)
        {
            var counted = new HashSet<Instruction>(ReferenceEqualityComparer.Instance);
            for (var i = 0; i < block.Instructions.Count; i++)
            {
                var instruction = block.Instructions[i];
                if (!counted.Add(instruction)) continue;   // IndexOf: the first position in the block
                _homes[instruction] = _homes.TryGetValue(instruction, out var home) ? (home.Block, home.Index, home.Homes + 1) : (block, i, 1);
            }
        }
        return _homes;
    }

    /// <summary>The single block holding the instruction (false when none or several do) and its first position there.</summary>
    public bool SingleHome(Instruction instruction, out Block block, out int index)
    {
        block = null!; index = -1;
        if (!Homes().TryGetValue(instruction, out var home) || home.Homes != 1) return false;
        block = home.Block; index = home.Index;
        return true;
    }

    /// <summary>ForwardNullCheckRecovery.DefinitionDominates without its per-call scans and dominator rebuild.</summary>
    public bool DefinitionDominates(Instruction definition, Instruction use)
    {
        var homes = Homes();
        if (!homes.TryGetValue(definition, out var d) || !homes.TryGetValue(use, out var u) || d.Homes != 1 || u.Homes != 1) return false;
        return ReferenceEquals(d.Block, u.Block) ? d.Index < u.Index : Dominance.Dominates(d.Block, u.Block);
    }
}
