using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (gap-battleui r4) the same class test twice in a row: two inlined getters each cast the same object (ReturnState.StateUpdate:
// `model.fureaiModel` = ((AIFureaiModel)base.model) then castclass again inside), so the second kernel's depth block is entered
// only from the first's match and tests the same unchanged object against the same class. It cannot fail there: the first match
// goes straight to the second's match and the second kernel (pure metadata reads, read nowhere else) goes. The first test then
// has the second's success as its own, which the select / inline recoveries see whole (its null bypass included).
public static class RepeatedClassTestFold
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } cfg || method.AppContext.Binary.PointerSizeBytes != 8
            || !RuntimeMetadataLayout.IsVerifiedProfile(method.AppContext.UnityVersion)) return 0;
        var count = 0;
        var changed = true;
        while (changed)
        {
            changed = false;
            var defs = cfg.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
                .Where(g => g.Count() == 1).ToDictionary(g => g.Key, g => g.Single());
            foreach (var depth in cfg.Blocks.ToArray())
            {
                if (depth.Successors.Count != 2 || depth.Instructions.LastOrDefault()?.OpCode != OpCode.ConditionalJump) continue;
                if (InlineClassCastRecovery.TryMatch(depth, defs, RuntimeMetadataLayout.HierarchyDepthOf(method)) is not { Object: LocalVariable source } first) continue;
                var second = first.Success;
                if (second.Predecessors is not [var only] || !ReferenceEquals(only, first.Ancestor) || second == cfg.ExitBlock
                    || second.Successors.Count != 2 || second.Instructions.LastOrDefault()?.OpCode != OpCode.ConditionalJump) continue;
                if (InlineClassCastRecovery.TryMatch(second, defs, RuntimeMetadataLayout.HierarchyDepthOf(method)) is not { Object: LocalVariable again } repeat
                    || !ReferenceEquals(again, source) || !ReferenceEquals(repeat.Depth, second)
                    || repeat.Target.FullName != first.Target.FullName
                    || repeat.Ancestor.Predecessors is not [var from] || !ReferenceEquals(from, second)) continue;
                var kernel = second.Instructions.Concat(repeat.Ancestor.Instructions).ToArray();
                if (kernel.Any(i => ReferenceEquals(i.Destination, source)) || !InlineClassTestRecovery.PureKernelOf(kernel, RuntimeMetadataLayout.HierarchyDepthOf(method), shared: true)) continue;
                var defined = kernel.Select(i => i.Destination).OfType<LocalVariable>().ToHashSet();
                if (cfg.Blocks.Where(b => !ReferenceEquals(b, second) && !ReferenceEquals(b, repeat.Ancestor)).SelectMany(b => b.Instructions)
                    .Any(i => i.Operands.Where((o, n) => !(n == 0 && ReferenceEquals(o, i.Destination))).Any(o => defined.Any(l => Mentions(o, l))))) continue;
                Retarget(first.Ancestor, second, repeat.Success);
                cfg.RemoveUnreachableBlocks();
                count++;
                changed = true;
                break;
            }
        }
        return count;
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

    private static bool Mentions(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        MemoryOperand m => m.Base is LocalVariable b && ReferenceEquals(b, local) || m.Index is LocalVariable x && ReferenceEquals(x, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent is { } p && Mentions(p, local),
        AddressOf a => Mentions(a.Target, local),
        ArrayAccess aa => ReferenceEquals(aa.Array, local) || Mentions(aa.Index, local),
        _ => false,
    };
}
