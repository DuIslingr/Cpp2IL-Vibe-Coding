using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) `return c ? new Vector3(..) : new Vector3(..)` - clang keeps one scratch struct per arm and selects its address
// (csel x19, sp, sp+0x10), then builds the value through x19 (zero it, call the constructor, read it back). Lifted, the select
// becomes two arms assigning x19 = &A or &B and the struct local holds an address ("stores M into V", Mathe.CoordinateAdjust).
// When the two scratch slots are reached ONLY through this select (no other mention of either slot or anything inside it), the
// choice cannot be observed: both arms take the first slot's address, and the join holds one address.
public static class SelectedStackAddressMerge
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var count = 0;
        foreach (var join in graph.Blocks)
        {
            if (join.Predecessors.Count != 2) continue;
            var (left, right) = (join.Predecessors[0], join.Predecessors[1]);
            foreach (var register in LastCopies(left).Keys.Intersect(LastCopies(right).Keys).ToList())
            {
                var a = AddressReaching(left, LastCopies(left)[register]);
                var b = AddressReaching(right, LastCopies(right)[register]);
                if (a is not { } first || b is not { } second || first.Slot.Name == second.Slot.Name
                    || !Offset(first.Slot, out var oa) || !Offset(second.Slot, out var ob)) continue;
                var d = Math.Abs(oa - ob);
                bool InRange(int o) => o >= oa && o < oa + d || o >= ob && o < ob + d;
                var others = graph.Instructions.Where(i => !ReferenceEquals(i, first.At) && !ReferenceEquals(i, second.At))
                    .SelectMany(i => i.Operands).SelectMany(Slots).Any(s => Offset(s, out var o) && InRange(o));
                if (others) continue;
                second.At.SetOperand(1, new AddressOf(first.Slot));
                count++;
            }
        }
        return count;
    }

    // registers whose last write in the block is a copy of another register: register -> (source, index)
    private static Dictionary<string, (string Source, int Index)> LastCopies(Block block)
    {
        var result = new Dictionary<string, (string, int)>();
        var seen = new HashSet<string>();
        for (var k = block.Instructions.Count - 1; k >= 0; k--)
        {
            var i = block.Instructions[k];
            if (i.IsCall) break;
            if (i.Destination is not Register { Name: var name } || !seen.Add(name)) continue;
            if (i is { OpCode: OpCode.Move, Operands: [_, Register { Name: var source }] } && !source.StartsWith("stack_", StringComparison.Ordinal)
                && !name.StartsWith("stack_", StringComparison.Ordinal))
                result[name] = (source, k);
        }
        return result;
    }

    // the stack address a register holds at (block, index): its last write, here or on every path back (all paths must reach
    // the same `r = &slot`; a call clobbering it, any other write or the entry: none)
    private static (Register Slot, Instruction At)? AddressReaching(Block block, (string Register, int Index) from)
    {
        Instruction? found = null; var failed = false;
        var visited = new HashSet<(Block, string)>();
        void Walk(Block current, int end, string name, int depth)
        {
            if (failed) return;
            if (depth > 16 || !visited.Add((current, name)) && end == current.Instructions.Count) return;
            for (var k = end - 1; k >= 0; k--)
            {
                var i = current.Instructions[k];
                if (i.IsCall && name.Length > 1 && name[0] == 'X' && int.TryParse(name.Substring(1), out var n) && n <= 18) { failed = true; return; }
                if (i.Destination is not Register { Name: var w } || w != name) continue;
                if (i is { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: Register slot }] } && Offset(slot, out _)
                    && (found == null || ReferenceEquals(found, i))) found = i;
                else failed = true;
                return;
            }
            if (current.Predecessors.Count == 0) { failed = true; return; }
            foreach (var predecessor in current.Predecessors) Walk(predecessor, predecessor.Instructions.Count, name, depth + 1);
        }
        Walk(block, from.Index, from.Register, 0);
        return failed || found == null ? null : (((AddressOf)found.Operands[1]).Target is Register r ? r : default, found);
    }

    private static IEnumerable<Register> Slots(IOperand operand)
    {
        switch (operand)
        {
            case Register r: yield return r; break;
            case AddressOf { Target: var t }: foreach (var s in Slots(t)) yield return s; break;
            case MemoryOperand m:
                if (m.Base != null) foreach (var s in Slots(m.Base)) yield return s;
                if (m.Index != null) foreach (var s in Slots(m.Index)) yield return s;
                break;
        }
    }

    private static bool Offset(Register register, out int offset)
    {
        offset = 0;
        if (!register.Name.StartsWith("stack_", StringComparison.Ordinal)) return false;
        var text = register.Name.Substring(6); var negative = text.StartsWith("-", StringComparison.Ordinal);
        if (negative) text = text.Substring(1);
        if (!int.TryParse(text, NumberStyles.AllowHexSpecifier, CultureInfo.InvariantCulture, out var value) || value < 0) return false;
        offset = negative ? -value : value; return true;
    }
}
