using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// (BDSP gap-classmeta) A read of IL2CPP class metadata (the hidden MethodInfo of an inlined virtual call, `ldp x9, x1,
/// [klass, #0x170]`) whose value nothing reads: once the call is resolved its MethodInfo argument is trimmed, and in SSA the load
/// is dead - but when SSA removal coalesced its destination with another value of the same register (X1 = Buttons.ButtonA for an
/// earlier call), the coalesced local is "used" and the dead load survived as an unmanaged read (BoxWindow.UpdateTray). Removed
/// here when, on every path from it, the local is written again (or the method returns) before anything reads it. A load from
/// metadata has no side effect.
/// </summary>
public static class DeadClassMetadataReadRemoval
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var count = 0;
        foreach (var block in graph.Blocks)
            for (var n = 0; n < block.Instructions.Count; n++)
            {
                var load = block.Instructions[n];
                if (load is not { OpCode: OpCode.Move, Operands: [LocalVariable destination, MemoryOperand { Base: LocalVariable { Type: RuntimeClassTypeAnalysisContext } }] }
                    || ReadBeforeWrite(graph, block, n + 1, destination)) continue;
                // the coalesced local keeps the metadata type the removed load gave it: take the type its other writes agree on
                var others = graph.Instructions.Where(i => !ReferenceEquals(i, load) && i.Destination is LocalVariable d && ReferenceEquals(d, destination)).ToArray();
                TypeAnalysisContext? retype = null;
                if (others.Length > 0 && destination.Type is null or RuntimeClassTypeAnalysisContext or RuntimeMethodInfoAnalysisContext
                    || others.Length > 0 && destination.Type?.FullName is "System.IntPtr")
                {
                    var types = others.Select(i => i is { OpCode: OpCode.Move, Operands: [_, LocalVariable { Type: { } t }] } ? t
                        : i is { OpCode: OpCode.Move, Operands: [_, FieldReference f] } ? f.Field.FieldType : null).ToArray();
                    if (types.Any(t => t == null) || types.Any(t => !TrivialConstructorRecovery.SameType(t!, types[0]!))) continue;
                    retype = types[0];
                }
                load.OpCode = OpCode.Nop;
                load.SetOperands();
                load.NativeReadSize = 0;
                if (retype != null) destination.Type = retype;
                count++;
            }
        if (count > 0) DeadCodeEliminator.Run(method);
        return count;
    }

    private static bool Reads(Instruction instruction, LocalVariable local)
    {
        for (var i = 0; i < instruction.Operands.Count; i++)
        {
            if (i == 0 && instruction.Destination is LocalVariable d && ReferenceEquals(d, local) && instruction.OpCode != OpCode.Phi) continue;
            if (Mentions(instruction.Operands[i], local)) return true;
        }
        return false;
    }

    private static bool Mentions(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        MemoryOperand m => Mentions(m.Base, local) || m.Index is { } index && Mentions(index, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent is { } p && Mentions(p, local),
        AddressOf a => Mentions(a.Target, local),
        ArrayAccess a => ReferenceEquals(a.Array, local) || Mentions(a.Index, local),
        _ => false,
    };

    // conservative: any operand shape not understood above counts as no read, so only plain operands are trusted -
    // an unknown operand kind holding the local makes the walk answer "read"
    private static bool Opaque(Instruction instruction, LocalVariable local)
        => instruction.Operands.Any(o => o is not (LocalVariable or MemoryOperand or FieldReference or AddressOf or ArrayAccess
            or Immediate or TypeAnalysisContext or MethodAnalysisContext or Block or FieldAnalysisContext or StringLiteral)
            && o.ToString()?.Contains(local.Name) == true);

    private static bool ReadBeforeWrite(ISILControlFlowGraph graph, Block start, int from, LocalVariable local)
    {
        var pending = new Stack<(Block Block, int From)>();
        var seen = new HashSet<Block>();
        pending.Push((start, from));
        while (pending.TryPop(out var item))
        {
            var written = false;
            for (var i = item.From; i < item.Block.Instructions.Count; i++)
            {
                var instruction = item.Block.Instructions[i];
                if (Reads(instruction, local) || Opaque(instruction, local)) return true;
                if (instruction.Destination is LocalVariable d && ReferenceEquals(d, local)) { written = true; break; }
            }
            if (written) continue;
            foreach (var successor in item.Block.Successors)
                if (seen.Add(successor)) pending.Push((successor, 0));
            if (seen.Count > 4096) return true;
        }
        return false;
    }
}
