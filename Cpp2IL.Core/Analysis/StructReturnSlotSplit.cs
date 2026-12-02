using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (BDSP 2026-12-02) clang reuses one frame slot as the hidden return buffer (x8) of several calls returning different structs:
// `foreach (var g in groups) foreach (var c in g.commands)` - List<Group>.GetEnumerator and List<Command>.GetEnumerator both
// write [x29, #-0xb0], each copy then taken into its own enumerator slot. The slot's address is taken by the calls, so it
// stays one local through SSA, and that local cannot have both struct types (verify: stores V:List<Command>.Enumerator into a
// V:List<Group>.Enumerator local). Split such a local into its webs: definitions reaching a common use stay together (reaching
// definitions over the CFG), every web gets its own local - exactly the slot's values, one type each.
public static class StructReturnSlotSplit
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var all = graph.Instructions.ToList();
        static int DestinationIndex(Instruction i) => i.OpCode is OpCode.Call or OpCode.IndirectCall ? 1 : 0;
        // the type of the value a definition writes, where it is plain: a call's return, a copy of a typed local or field
        static TypeAnalysisContext? CallReturn(Instruction i) => i switch
        {
            { OpCode: OpCode.Call, Operands: [MethodAnalysisContext target, ..] } => target.ReturnType,
            { OpCode: OpCode.Move, Operands: [_, LocalVariable { Type: { } t }] } => t,
            { OpCode: OpCode.Move, Operands: [_, FieldReference f] } => f.Field.FieldType,
            _ => null,
        };
        static bool Struct(TypeAnalysisContext t) => t.IsValueType && !t.IsEnumType && !Utils.TypeSizes.IsScalarValueType(t);
        // locals written with a struct of one type and something of another (the frame slot reused across lifetimes)
        var candidates = all.Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!)
            .Where(g => g.Select(CallReturn).Where(t => t != null).Select(t => t!.FullName).Distinct().Count() > 1
                        && g.Any(i => CallReturn(i) is { } t && Struct(t)))
            .Select(g => g.Key).ToList();
        var split = 0;
        foreach (var local in candidates)
        {
            if (all.Any(i => i.Operands.Any(o => o is AddressOf a && Contains(a, local)))) continue;
            var defs = all.Where(i => i.Destination is LocalVariable d && ReferenceEquals(d, local)).ToList();
            var defId = defs.Select((d, k) => (d, k)).ToDictionary(p => p.d, p => p.k);
            // reaching definitions of this one local
            var blocks = graph.Blocks;
            var outSets = blocks.ToDictionary(b => b, _ => new HashSet<int>());
            var inSets = blocks.ToDictionary(b => b, _ => new HashSet<int>());
            for (var changed = true; changed;)
            {
                changed = false;
                foreach (var block in blocks)
                {
                    var incoming = new HashSet<int>(block.Predecessors.SelectMany(p => outSets[p]));
                    inSets[block] = incoming;
                    var current = new HashSet<int>(incoming);
                    foreach (var i in block.Instructions)
                        if (defId.TryGetValue(i, out var id)) { current.Clear(); current.Add(id); }
                    if (!current.SetEquals(outSets[block])) { outSets[block] = current; changed = true; }
                }
            }
            // webs: definitions reaching one use together
            var parent = Enumerable.Range(0, defs.Count).ToArray();
            int Find(int x) => parent[x] == x ? x : parent[x] = Find(parent[x]);
            var uses = new List<(Instruction Instruction, HashSet<int> Reaching)>();
            var ok = true;
            foreach (var block in blocks)
            {
                var current = new HashSet<int>(inSets[block]);
                foreach (var i in block.Instructions)
                {
                    var destination = i.IsAssignment ? DestinationIndex(i) : -1;
                    if (i.Operands.Where((o, k) => k != destination || o is not LocalVariable).Any(o => Contains(o, local)))
                    {
                        if (current.Count == 0) { ok = false; break; }
                        uses.Add((i, new HashSet<int>(current)));
                        var first = current.First();
                        foreach (var other in current) parent[Find(other)] = Find(first);
                    }
                    if (defId.TryGetValue(i, out var id)) { current.Clear(); current.Add(id); }
                }
                if (!ok) break;
            }
            if (!ok) continue;
            var webs = defs.Select((d, k) => (d, k)).GroupBy(p => Find(p.k)).ToList();
            if (webs.Count < 2) continue;
            // one struct type per web
            if (webs.Any(w => w.Select(p => CallReturn(p.d)?.FullName).Where(t => t != null).Distinct().Count() > 1)) continue;
            var replacement = new Dictionary<int, LocalVariable>();
            var n = 0;
            foreach (var web in webs)
            {
                var type = web.Select(p => CallReturn(p.d)).FirstOrDefault(t => t != null) ?? local.Type;
                var target = n++ == 0 ? local : new LocalVariable(local.Name + "_w" + n, local.Register, type);
                if (ReferenceEquals(target, local)) local.Type = type;
                foreach (var (_, k) in web) replacement[Find(k)] = target;
            }
            foreach (var def in defs)
                if (replacement[Find(defId[def])] is var target && !ReferenceEquals(target, local))
                    def.SetOperand(DestinationIndex(def), target);
            foreach (var (use, reaching) in uses)
            {
                var target = replacement[Find(reaching.First())];
                if (ReferenceEquals(target, local)) continue;
                var destination = use.IsAssignment ? DestinationIndex(use) : -1;
                for (var k = 0; k < use.Operands.Count; k++)
                    if (!(k == destination && use.Operands[k] is LocalVariable) && Contains(use.Operands[k], local))
                        use.SetOperand(k, InlineClassCastRecovery.Replace(use.Operands[k], local, target));
            }
            if (!method.Locals.Contains(local)) { }
            foreach (var target in replacement.Values.Distinct())
                if (!method.Locals.Contains(target)) method.Locals.Add(target);
            split++;
        }
        return split;
    }

    private static bool Contains(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable candidate => ReferenceEquals(candidate, local),
        MemoryOperand memory => (memory.Base != null && Contains(memory.Base, local)) || (memory.Index != null && Contains(memory.Index, local)),
        FieldReference field => ReferenceEquals(field.Local, local) || (field.Parent != null && Contains(field.Parent, local)),
        AddressOf address => Contains(address.Target, local),
        ArrayAccess access => ReferenceEquals(access.Array, local) || Contains(access.Index, local),
        ArrayLength length => ReferenceEquals(length.Array, local),
        _ => false,
    };
}
