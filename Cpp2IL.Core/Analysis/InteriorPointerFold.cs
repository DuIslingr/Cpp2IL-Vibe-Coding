using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (gap-eh round 6) A pre-indexed store `str x, [x20, #0x18]!` writes x20 back as the field's address (the il2cpp write barrier
// takes it in x0), and the next access to the same object goes through that interior pointer: `stur w8, [x20, #-8]` is the
// field at 0x10 (an iterator's <>1__state after its <>2__current; PoffinData[] element fields). In SSA the interior pointer
// is p = b + c (one definition), so [p + d] is [b + c + d]: the access is rewritten onto b, where field / element recovery
// sees it. Only a single-definition p made by an Add of a local and a constant; b's value is the same at the access (SSA).
public static class InteriorPointerFold
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || System.Environment.GetEnvironmentVariable("CPP2IL_NO_INTERIOR_FOLD") != null) return 0;
        var definitions = new Dictionary<LocalVariable, Instruction?>();
        foreach (var instruction in graph.Instructions)
            if (instruction.Destination is LocalVariable local)
                definitions[local] = definitions.ContainsKey(local) ? null : instruction;
        var count = 0;
        var phiBases = new Dictionary<Instruction, (LocalVariable, long)?>();
        foreach (var instruction in graph.Instructions.ToArray())
        {
            if (instruction.OpCode != OpCode.Move) continue;
            for (var slot = 0; slot < instruction.Operands.Count; slot++)
            {
                if (instruction.Operands[slot] is not MemoryOperand { Base: LocalVariable interior, Index: null } memory) continue;
                // [p] itself, p = b + c, is the field address other recoveries already read (a byref / write-barrier store):
                // only an access at another offset from p, or through a phi of such pointers, is the writeback's
                if (memory.Addend == 0 && definitions.GetValueOrDefault(interior) is not { OpCode: OpCode.Phi }) continue;
                if (Resolve(interior, definitions, new HashSet<LocalVariable>(), 0) is not { } resolved) continue;
                var (root, offset) = resolved;
                // (gap-typetail) phis whose inputs agree on the constant but not on the base (the class pointer reloaded on each
                // class-init path before `ldr x9, [x8, #0xb8]!`): a parallel phi of the bases carries b, and [p + d] is [q + c + d]
                if (ReferenceEquals(root, interior) && definitions.GetValueOrDefault(interior) is { OpCode: OpCode.Phi } p0
                    && (phiBases.TryGetValue(p0, out var known) ? known
                        : phiBases[p0] = Bases(method, graph, p0, definitions, new Dictionary<Instruction, LocalVariable>(), 0)) is { } based)
                    (root, offset) = based;
                var addend = memory.Addend + offset;
                if (ReferenceEquals(root, interior) || addend is < 0 or > 0x100000) continue;
                if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_FOLD") != null) System.Console.Error.WriteLine($"fold {method.FullName}: {instruction}");
                instruction.SetOperand(slot, new MemoryOperand(root, memory.Index, addend, memory.Scale));
                count++;
            }
        }
        return count;
    }

    // p = phi(b1 + c, b2 + c, ...) (inputs through constant adds and nested phis, every non-loop input the same total c != 0)
    // -> (q, c) with q = phi(b1, b2, ...) inserted beside p's phi; loop-back inputs carry q itself. Null when any input differs.
    private static (LocalVariable, long)? Bases(MethodAnalysisContext method, Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, Instruction phi,
        Dictionary<LocalVariable, Instruction?> definitions, Dictionary<Instruction, LocalVariable> building, int depth)
    {
        if (depth > 4) return null;
        var block = graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(phi));
        if (block == null || phi.Operands.Count != 1 + block.Predecessors.Count) return null;
        var name = "interior_base_" + method.Locals.Count + "_" + building.Count;
        var q = new LocalVariable(name, new Register(null, name), null);
        method.Locals.Add(q);   // now, so nested phis get other names; removed again on failure
        building[phi] = q;
        var sources = new List<IOperand> { q };
        long? constant = null;
        
        foreach (var input in phi.Operands.Skip(1))
        {
            if (input is not LocalVariable l) { method.Locals.Remove(q); return null; }
            if (definitions.GetValueOrDefault(l) is { OpCode: OpCode.Phi } inner && building.TryGetValue(inner, out var loop))
            { sources.Add(loop); continue; }   // a loop back: carries the same base
            LocalVariable baseValue; long c;
            if (Resolve(l, definitions, new HashSet<LocalVariable>(), 0) is { } r && !ReferenceEquals(r.Item1, l)) (baseValue, c) = r;
            else if (definitions.GetValueOrDefault(l) is { OpCode: OpCode.Phi } nested
                     && Bases(method, graph, nested, definitions, building, depth + 1) is { } nb) (baseValue, c) = nb;
            else { method.Locals.Remove(q); return null; }
            // a base that is one of the phis being rebuilt is a pointer stepping through itself (an induction): not a fold
            if (building.Keys.Any(k => ReferenceEquals(k.Operands[0], baseValue))
                || c == 0 || constant != null && constant != c) { method.Locals.Remove(q); return null; }
            constant = c; sources.Add(baseValue);
        }
        if (constant == null) { method.Locals.Remove(q); return null; }
        // first in the block: out of SSA its edge copy then runs before the other phis' copies, so a base that is another
        // phi of this block is read before that phi's own copy overwrites it (phis are parallel copies)
        block.Instructions.Insert(0, new Instruction(-1, OpCode.Phi, sources));
        return (q, constant.Value);
    }

    // p as (b, c): p = b + c through constant adds and phis whose every input is the same (b, c) (the same pre-index store
    // on several paths); b is the first value that is neither
    private static (LocalVariable, long)? Resolve(LocalVariable local, Dictionary<LocalVariable, Instruction?> definitions,
        HashSet<LocalVariable> active, int depth)
    {
        if (depth > 8 || !active.Add(local)) return null;
        try
        {
            if (!definitions.TryGetValue(local, out var definition) || definition == null) return (local, 0);
            if (definition is { OpCode: OpCode.Add, Operands: [_, LocalVariable from, Immediate { Value: var c }] } && c is > -0x10000 and < 0x10000)
                return Resolve(from, definitions, active, depth + 1) is { } inner ? (inner.Item1, inner.Item2 + c) : null;
            if (definition.OpCode == OpCode.Phi)
            {
                (LocalVariable, long)? agreed = null;
                foreach (var input in definition.Operands.Skip(1))
                {
                    if (input is not LocalVariable l) return (local, 0);
                    if (active.Contains(l)) continue; // a loop back: carries the same value
                    if (Resolve(l, definitions, active, depth + 1) is not { } r) return (local, 0);
                    if (agreed == null) agreed = r;
                    else if (!ReferenceEquals(agreed.Value.Item1, r.Item1) || agreed.Value.Item2 != r.Item2) return (local, 0);
                }
                return agreed ?? (local, 0);
            }
            return (local, 0);
        }
        finally { active.Remove(local); }
    }
}
