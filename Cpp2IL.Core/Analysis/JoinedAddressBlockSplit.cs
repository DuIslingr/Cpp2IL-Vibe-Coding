using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (gap-memory r23) clang merges the identical tails of two arms that each write (or read) ONE array element whose address the
// arm computed its own way: BoxWork.ChangeTeam's `teamPos[team * 6 + pos] = (ushort)((tray << 8) + boxPos)` in both arms of
// `if (boxTray == tray1) .. else if (boxTray == tray2) ..` - one arm `x8 = arr + ((pos + team*6) << 1) + 0x20`, the other
// `x8 = arr2 + byteOffset` (a byte-offset induction), then one shared `strh w9, [x8]`. Out of SSA the address local has one
// definition per arm and no recognizer sees an element through it. The shared block J is copied per predecessor (the first keeps
// the original), each copy reading its own renamed address local (and its own copies of J's block-local temporaries), so each
// arm's access is a single-definition element access the array passes resolve. Only when every predecessor of J has J as its
// only successor and defines the address exactly once, the address is untyped (or an integer) and read only in J, and J is small
// (no phi, no computed jump). Straight copies of code each path already runs change no behaviour.
public static class JoinedAddressBlockSplit
{
    private const int MaxInstructions = 24;

    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var count = 0;
        foreach (var join in graph.Blocks.ToArray())
            if (graph.Blocks.Contains(join) && Split(method, graph, join)) count++;
        return count;
    }

    private static bool Split(MethodAnalysisContext method, ISILControlFlowGraph graph, Block join)
    {
        if (join == graph.EntryBlock || join == graph.ExitBlock || join.Instructions.Count == 0 || join.Instructions.Count > MaxInstructions
            || join.Instructions.Any(i => i.OpCode is OpCode.Phi or OpCode.IndirectJump)) return false;
        var predecessors = join.Predecessors.Distinct().ToList();
        if (predecessors.Count < 2 || predecessors.Count != join.Predecessors.Count || predecessors.Contains(join)
            || predecessors.Any(p => p.Successors.Count != 1 || !ReferenceEquals(p.Successors[0], join)
                || p.Instructions.LastOrDefault() is { OpCode: OpCode.ConditionalJump or OpCode.IndirectJump or OpCode.Return })) return false;
        // the address: a raw memory operand's base, defined once in each predecessor, nowhere else, read only in J
        var all = graph.Instructions.ToList();
        LocalVariable? address = null;
        foreach (var i in join.Instructions)
            foreach (var o in i.Operands)
                if (o is MemoryOperand { Base: LocalVariable b } && (b.Type == null || b.Type.FullName is "System.Int64" or "System.UInt64")
                    && !method.ParameterLocals.Contains(b) && !join.Instructions.Any(x => ReferenceEquals(x.Destination, b)))
                { address ??= b; }
        if (address == null) return false;
        var defs = all.Where(i => ReferenceEquals(i.Destination, address)).ToList();
        if (defs.Count != predecessors.Count || predecessors.Any(p => p.Instructions.Count(i => ReferenceEquals(i.Destination, address)) != 1)) return false;
        // every arm's address is computed from an array (an element address: arr + (i << k) [+ 0x20] / arr + byte offset) -
        // selected field addresses are FieldAddressValueRecovery's (it types the merged ref itself)
        var single = all.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!).Where(g => g.Count() == 1)
            .ToDictionary(g => g.Key, g => g.Single());
        // (arrays of scalar elements only: a struct element's field address belongs to the element-address / field-select passes)
        bool FromArray(IOperand o, int depth) => o is LocalVariable { Type: SzArrayTypeAnalysisContext { ElementType: var element } }
                && (element.IsEnumType || Utils.TypeSizes.IsScalarValueType(element))
            || depth < 4 && o is LocalVariable l && single.TryGetValue(l, out var d) && d.OpCode is OpCode.Add or OpCode.Move
                && d.Operands.Skip(1).Any(x => FromArray(x, depth + 1));
        if (!defs.All(d => d.OpCode == OpCode.Add && d.Operands.Skip(1).Any(x => FromArray(x, 0)))) return false;
        bool Reads(Instruction i, LocalVariable l) => i.Operands.Where((o, k) => !(k == 0 && ReferenceEquals(i.Destination, o))).Any(o => Mentions(o, l));
        if (all.Any(i => !join.Instructions.Contains(i) && Reads(i, address))) return false;
        // J's temporaries used only in J get their own copies too
        var temporaries = join.Instructions.Select(i => i.Destination).OfType<LocalVariable>().Distinct()
            .Where(l => !ReferenceEquals(l, address) && all.Where(i => !join.Instructions.Contains(i)).All(i => !ReferenceEquals(i.Destination, l) && !Reads(i, l)))
            .ToList();
        var nextId = graph.Blocks.Max(b => b.ID) + 1;
        var nextIndex = all.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        var serial = 0;
        LocalVariable Fresh(LocalVariable original)
        {
            var name = original.Name + "_split" + nextId + "_" + serial++;
            var fresh = new LocalVariable(name, new Register(null, name), original.Type);
            method.Locals.Add(fresh);
            return fresh;
        }
        foreach (var predecessor in predecessors.Skip(1))
        {
            var renames = new Dictionary<LocalVariable, LocalVariable> { [address] = Fresh(address) };
            foreach (var t in temporaries) renames[t] = Fresh(t);
            var copy = new Block { ID = nextId++, BlockType = join.BlockType };
            foreach (var i in join.Instructions)
            {
                var c = i.CloneWithIndex(nextIndex++);
                for (var k = 0; k < c.Operands.Count; k++)
                    if (Rename(c.Operands[k], renames) is { } renamed) c.SetOperand(k, renamed);
                copy.Instructions.Add(c);
            }
            copy.Successors = join.Successors.ToList();
            copy.Predecessors = [predecessor];
            foreach (var successor in join.Successors) successor.Predecessors.Add(copy);
            join.Predecessors.Remove(predecessor);
            predecessor.Successors[0] = copy;
            // the predecessor's own definition of the address, and its jump into J, go to the copy
            var definition = predecessor.Instructions.Single(i => ReferenceEquals(i.Destination, address));
            definition.SetOperand(0, renames[address]);
            if (predecessor.Instructions.LastOrDefault() is { OpCode: OpCode.Jump } jump)
            {
                if (jump.Operands is [Block target] && ReferenceEquals(target, join)) jump.SetOperand(0, copy);
                else if (jump.Operands is [Instruction targetInstruction] && ReferenceEquals(targetInstruction, join.Instructions[0])) jump.SetOperand(0, copy.Instructions[0]);
            }
            graph.Blocks.Add(copy);
        }
        // each arm's `address = base + c` (an element's data address: arr + (i << k) + 0x20) folds into its accesses, [base + c + k],
        // the shape the array passes read as an element; the add stays only if something else still reads it
        foreach (var predecessor in predecessors)
        {
            var definition = predecessor.Instructions.Single(i => i.Destination is LocalVariable d && (ReferenceEquals(d, address) || d.Name.StartsWith(address.Name + "_split")));
            if (definition is not { OpCode: OpCode.Add, NativeArithmeticSize: 8 or 0, Operands: [LocalVariable armAddress, LocalVariable baseLocal, Immediate { Value: >= 0 and <= 0x1000 } offset] }) continue;
            var block = predecessor.Successors[0];
            if (block.Instructions.Any(i => ReferenceEquals(i.Destination, baseLocal)) || predecessor.Instructions.SkipWhile(i => !ReferenceEquals(i, definition)).Skip(1).Any(i => ReferenceEquals(i.Destination, baseLocal))) continue;
            var folded = 0;
            foreach (var i in block.Instructions)
                for (var k = 0; k < i.Operands.Count; k++)
                    if (i.Operands[k] is MemoryOperand { Base: LocalVariable mb, Index: null } m && ReferenceEquals(mb, armAddress))
                    { i.SetOperand(k, new MemoryOperand(baseLocal, null, m.Addend + offset.Value, m.Scale)); folded++; }
            if (folded > 0 && !block.Instructions.Any(i => Reads(i, armAddress)))
            { definition.OpCode = OpCode.Nop; definition.SetOperands(); }
        }
        return true;
    }

    private static bool Mentions(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        MemoryOperand m => m.Base is { } b && Mentions(b, local) || m.Index is { } x && Mentions(x, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent is { } p && Mentions(p, local),
        AddressOf a => Mentions(a.Target, local),
        ArrayAccess aa => Mentions(aa.Array, local) || Mentions(aa.Index, local),
        ArrayLength al => Mentions(al.Array, local),
        _ => false,
    };

    // the operand with the renamed locals (new operand objects), or null when it mentions none
    private static IOperand? Rename(IOperand operand, Dictionary<LocalVariable, LocalVariable> renames)
    {
        switch (operand)
        {
            case LocalVariable l: return renames.TryGetValue(l, out var r) ? r : null;
            case MemoryOperand m:
            {
                var b = m.Base is { } mb ? Rename(mb, renames) : null;
                var x = m.Index is { } mi ? Rename(mi, renames) : null;
                return b == null && x == null ? null : new MemoryOperand(b ?? m.Base, x ?? m.Index, m.Addend, m.Scale);
            }
            case FieldReference f:
            {
                var parent = f.Parent is { } p ? Rename(p, renames) as FieldReference : null;
                var local = renames.TryGetValue(f.Local, out var fr) ? fr : null;
                return local == null && parent == null ? null : new FieldReference(f.Field, local ?? f.Local, f.Offset) { Parent = parent ?? f.Parent };
            }
            case AddressOf a: return Rename(a.Target, renames) is { } t ? new AddressOf(t) : null;
            case ArrayAccess aa:
            {
                var array = Rename(aa.Array, renames);
                var index = Rename(aa.Index, renames);
                return array == null && index == null ? null : new ArrayAccess((LocalVariable)(array ?? aa.Array), index ?? aa.Index);
            }
            case ArrayLength al: return Rename(al.Array, renames) is LocalVariable arr ? new ArrayLength(arr) : null;
            default: return null;
        }
    }
}
