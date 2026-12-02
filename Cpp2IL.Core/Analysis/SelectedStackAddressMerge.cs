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
            foreach (var register in LastCopies(left).Keys.Concat(LastAddresses(left).Keys).Intersect(LastCopies(right).Keys.Concat(LastAddresses(right).Keys)).Distinct().ToList())
            {
                var a = LastAddresses(left).TryGetValue(register, out var directA) ? directA : LastCopies(left).TryGetValue(register, out var copyA) ? AddressReaching(left, copyA) : null;
                var b = LastAddresses(right).TryGetValue(register, out var directB) ? directB : LastCopies(right).TryGetValue(register, out var copyB) ? AddressReaching(right, copyB) : null;
                if (a is not { } first || b is not { } second || first.Slot.Name == second.Slot.Name
                    || !Offset(first.Slot, out var oa) || !Offset(second.Slot, out var ob)) continue;
                var d = Math.Abs(oa - ob);
                bool InRange(int o) => o >= oa && o < oa + d || o >= ob && o < ob + d;
                var others = graph.Instructions.Where(i => !ReferenceEquals(i, first.At) && !ReferenceEquals(i, second.At))
                    .SelectMany(i => i.Operands).SelectMany(Slots).Any(s => Offset(s, out var o) && InRange(o));
                if (others)
                {
                    // (BDSP fork) each arm fills its own slot and nothing else touches either (EvDataManager.BoardReq: both arms copy
                    // this._msgOpenParam into sp+0x30 / sp, then x1 = that slot for OpenTalk): the arms are exclusive, so the
                    // second arm uses the first one's slot - every mention of its range is renamed by the distance
                    var mentions = graph.Blocks.SelectMany(blk => blk.Instructions.Select(i => (Block: blk, Instruction: i)))
                        .Where(p => p.Instruction.Operands.SelectMany(Slots).Any(r => Offset(r, out var o) && InRange(o))).ToList();
                    bool InA(Register r) => Offset(r, out var o) && o >= oa && o < oa + d;
                    bool InB(Register r) => Offset(r, out var o) && o >= ob && o < ob + d;
                    if (mentions.Any(p => p.Instruction.Operands.SelectMany(Slots).Any(InA) && !ReferenceEquals(p.Block, left)
                            || p.Instruction.Operands.SelectMany(Slots).Any(InB) && !ReferenceEquals(p.Block, right))) continue;
                    var shift = oa - ob;
                    foreach (var (_, instruction) in mentions.Where(p => ReferenceEquals(p.Block, right)))
                        for (var n = 0; n < instruction.Operands.Count; n++)
                            instruction.SetOperand(n, Shift(instruction.Operands[n], InB, shift));
                    ForwardAddress(join, register, first.Slot);
                    count++;
                    continue;
                }
                second.At.SetOperand(1, new AddressOf(first.Slot));
                // the join's register is now that one address: its uses down the straight line from the join read the slot
                // directly (a base [x19 + 4] is the slot's field, a copy x0 = x19 is &slot), so typing never sees an address
                // held in a register named after the struct
                ForwardAddress(join, register, first.Slot);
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

    private static void ForwardAddress(Block join, string register, Register slot)
    {
        var current = join;
        for (var hop = 0; hop < 8 && current != null; hop++)
        {
            foreach (var instruction in current.Instructions)
            {
                for (var n = 0; n < instruction.Operands.Count; n++)
                {
                    if (n == 0 && instruction.Destination is Register) continue;
                    switch (instruction.Operands[n])
                    {
                        case Register r when r.Name == register:
                            instruction.SetOperand(n, new AddressOf(slot)); break;
                        case MemoryOperand { Base: Register b, Index: null } m when b.Name == register:
                            instruction.SetOperand(n, new MemoryOperand(slot, addend: m.Addend)); break;
                    }
                }
                if (instruction.Destination is Register { Name: var w } && w == register) return;
                if (instruction.IsCall && register.Length > 1 && register[0] == 'X' && int.TryParse(register.Substring(1), out var x) && x <= 18) return;
            }
            current = current.Successors.Count == 1 && current.Successors[0].Predecessors.Count == 1 ? current.Successors[0] : null;
        }
    }

    private static Dictionary<string, (Register Slot, Instruction At)> LastAddresses(Block block)
    {
        var result = new Dictionary<string, (Register, Instruction)>();
        var seen = new HashSet<string>();
        for (var k = block.Instructions.Count - 1; k >= 0; k--)
        {
            var i = block.Instructions[k];
            if (i.IsCall) break;
            if (i.Destination is not Register { Name: var name } || !seen.Add(name) || name.StartsWith("stack_", StringComparison.Ordinal)) continue;
            if (i is { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: Register slot }] } && Offset(slot, out _)) result[name] = (slot, i);
        }
        return result;
    }

    private static IOperand Shift(IOperand operand, Func<Register, bool> inRange, int shift)
    {
        Register Moved(Register r) => Offset(r, out var o) && inRange(r) ? new Register(null, o + shift < 0 ? "stack_-" + (-(o + shift)).ToString("X") : "stack_" + (o + shift).ToString("X")) : r;
        return operand switch
        {
            Register r => Moved(r),
            AddressOf { Target: Register t } => new AddressOf(Moved(t)),
            MemoryOperand { Base: Register b } m => new MemoryOperand(Moved(b), m.Index, m.Addend, m.Scale),
            _ => operand
        };
    }
}
