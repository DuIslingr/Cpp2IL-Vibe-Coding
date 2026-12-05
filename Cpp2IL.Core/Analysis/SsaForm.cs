using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Converts the control flow graph into and out of minimal SSA form, following the standard
/// Cytron et al. algorithm: phi functions are inserted at the iterated dominance frontiers of
/// each variable's definition sites, and the registers are then renamed (versioned) via a
/// pre-order walk of the dominator tree.
///
/// Variables are <see cref="Register"/>s, identified by <see cref="Register.Number"/>. Version
/// -1 represents the value on entry to the method (parameters / live-in values); real
/// definitions are numbered from 1 upwards.
/// </summary>
public class SsaForm
{
    // Per-register version stack (top = current version in the current dominator-tree path).
    private readonly Dictionary<int, Stack<Register>> _stacks = new();
    // Per-register last-assigned version number.
    private readonly Dictionary<int, int> _counter = new();
    // An unversioned representative register per number, used to build phi nodes and the entry value.
    private readonly Dictionary<int, Register> _repr = new();

    public static void Build(MethodAnalysisContext method)
        => Build(method.ControlFlowGraph!, method.DominatorInfo!);

    public static void Build(ISILControlFlowGraph graph, DominatorInfo dominatorInfo)
    {
        var ssa = new SsaForm();
        // (BDSP 2026-12-02) the frontier is lazy now: take it from the graph as it is on entry, as before
        _ = dominatorInfo.DominanceFrontier;
        ssa.FindAddressedStackStorage(graph);
        ssa.FindClobberingAddressTakes(graph);

        graph.BuildUseDefLists(ssa._clobbering);

        ssa.CollectRegisters(graph);
        ssa.InsertPhiFunctions(graph, dominatorInfo);
        ssa.Rename(graph.EntryBlock, dominatorInfo);
    }

    // The address-takes whose slot is read again afterwards, and so have to be treated as definitions.
    private readonly HashSet<Instruction> _clobbering = [];
    private readonly HashSet<int> _addressedStackStorage = [];

    private void FindAddressedStackStorage(ISILControlFlowGraph graph)
    {
        foreach(var instruction in graph.Instructions)
            foreach(var operand in instruction.Operands)
                if(operand is AddressOf {Target:Register slot}
                    && slot.Name.StartsWith("stack_",System.StringComparison.Ordinal))
                    _addressedStackStorage.Add(slot.Number);
    }

    private void FindClobberingAddressTakes(ISILControlFlowGraph graph)
    {
        foreach (var block in graph.Blocks)
        {
            for (var i = 0; i < block.Instructions.Count; i++)
            {
                var instruction = block.Instructions[i];

                foreach (var operand in instruction.Operands)
                {
                    if (operand is AddressOf { Target: Register addressed } && !_addressedStackStorage.Contains(addressed.Number)
                        && IsReadAfter(block, i, addressed))
                        _clobbering.Add(instruction);
                }
            }
        }
    }

    private static bool IsReadAfter(Block block, int index, Register register)
    {
        if (ScanForRead(block, index + 1, register, out var continuePastBlock))
            return true;

        if (!continuePastBlock)
            return false;

        var visited = new HashSet<Block>();
        var queue = new Queue<Block>(block.Successors);

        while (queue.Count > 0)
        {
            var reachable = queue.Dequeue();

            if (!visited.Add(reachable))
                continue;

            if (ScanForRead(reachable, 0, register, out var keepGoing))
                return true;

            if (!keepGoing)
                continue;

            foreach (var successor in reachable.Successors)
                queue.Enqueue(successor);
        }

        return false;
    }

    // Scans a block from an index. Reports whether the register is read, and whether the paths beyond
    // this block are still worth following (they aren't once something has reassigned it).
    private static bool ScanForRead(Block block, int from, Register register, out bool continuePastBlock)
    {
        continuePastBlock = true;

        for (var i = from; i < block.Instructions.Count; i++)
        {
            var instruction = block.Instructions[i];

            if (Reads(instruction, register))
                return true;

            if (instruction.Destination is Register defined && defined.Number == register.Number)
            {
                continuePastBlock = false;
                return false;
            }
        }

        return false;
    }

    // A plain read of the register's value. The address-takes themselves don't count.
    private static bool Reads(Instruction instruction, Register register)
    {
        for (var i = 0; i < instruction.Operands.Count; i++)
        {
            if (i == 0 && instruction.Destination is Register)
                continue;

            var reads = instruction.Operands[i] switch
            {
                Register other => other.Number == register.Number,
                MemoryOperand memory => (memory.Base as Register?)?.Number == register.Number
                    || (memory.Index as Register?)?.Number == register.Number,
                _ => false
            };

            if (reads)
                return true;
        }

        return false;
    }

    private void CollectRegisters(ISILControlFlowGraph graph)
    {
        foreach (var instruction in graph.Instructions)
            foreach (var register in EnumerateRegisters(instruction))
                if (!_repr.ContainsKey(register.Number))
                    _repr[register.Number] = register.Copy();
    }

    private static IEnumerable<Register> EnumerateRegisters(Instruction instruction)
    {
        if (instruction.ImplicitDefinition is { } clobbered)
            yield return clobbered;

        foreach (var operand in instruction.Operands)
        {
            if (operand is Register register)
                yield return register;
            else if (operand is AddressOf { Target: Register addressed })
                yield return addressed;
            else if (operand is MemoryOperand memory)
            {
                if (memory.Base is Register baseRegister)
                    yield return baseRegister;
                if (memory.Index is Register indexRegister)
                    yield return indexRegister;
            }
        }
    }

    private void InsertPhiFunctions(ISILControlFlowGraph graph, DominatorInfo dominance)
    {
        var defSites = GetDefinitionSites(graph);

        foreach (var entry in defSites)
        {
            var regNumber = entry.Key;
            if(_addressedStackStorage.Contains(regNumber))continue;
            var sites = entry.Value;

            var workList = new Queue<Block>(sites);
            var onWorkList = new HashSet<Block>(sites);
            var hasPhi = new HashSet<Block>();

            while (workList.Count > 0)
            {
                var block = workList.Dequeue();

                if (!dominance.DominanceFrontier.TryGetValue(block, out var frontier))
                    continue;

                foreach (var frontierBlock in frontier)
                {
                    // Only one phi per (block, register).
                    if (!hasPhi.Add(frontierBlock))
                        continue;

                    InsertPhiSkeleton(frontierBlock, regNumber);

                    // Inserting a phi is itself a definition, so propagate to its frontier too.
                    if (onWorkList.Add(frontierBlock))
                        workList.Enqueue(frontierBlock);
                }
            }
        }
    }

    private static Dictionary<int, HashSet<Block>> GetDefinitionSites(ISILControlFlowGraph graph)
    {
        var defSites = new Dictionary<int, HashSet<Block>>();

        foreach (var block in graph.Blocks)
        {
            foreach (var operand in block.Def)
            {
                if (operand is not Register register)
                    continue;

                if (!defSites.TryGetValue(register.Number, out var sites))
                    defSites[register.Number] = sites = [];

                sites.Add(block);
            }
        }

        return defSites;
    }

    /// <summary>
    /// Inserts an unresolved phi node at the top of <paramref name="block"/> with one source slot
    /// per predecessor (positionally aligned to <see cref="Block.Predecessors"/>). The destination
    /// and source placeholders are versioned later during renaming.
    /// </summary>
    private void InsertPhiSkeleton(Block block, int regNumber)
    {
        var register = _repr[regNumber];

        var operands = new List<IOperand>(1 + block.Predecessors.Count) { register }; // destination first
        for (var i = 0; i < block.Predecessors.Count; i++)
            operands.Add(register); // one source per predecessor, filled in during renaming

        block.Instructions.Insert(0, new Instruction(-1, OpCode.Phi, operands));
    }

    private void Rename(Block initialBlock, DominatorInfo dominance)
    {
        var remaining = new Stack<(Stack<Block>, List<int>)>();
        remaining.Push((new Stack<Block>([initialBlock]), []));

        while (remaining.Count > 0)
        {
            var (blocks, parentDefinedRegisters) = remaining.Pop();
            if (blocks.Count == 0)
            {
                // Leaving the block: pop the versions it defined.
                foreach (var regNumber in parentDefinedRegisters)
                    _stacks[regNumber].Pop();

                continue;
            }

            var block = blocks.Pop();
            remaining.Push((blocks, parentDefinedRegisters));

            // Register numbers newly defined in this block, so we can pop their versions on the way out.
            var definedHere = new List<int>();

            foreach (var instruction in block.Instructions)
            {
                // A phi's operands belong to the incoming edges, so they are filled by predecessors;
                // only its destination is renamed here.
                if (instruction.OpCode != OpCode.Phi)
                    RewriteUses(instruction);

                if (instruction.Destination is Register definition)
                    instruction.Destination = NewName(definition, definedHere);

                // Nothing to write the new version back into, but taking it off the stack is the point: reads
                // after this one can't reach back past the call
                if (instruction.ImplicitDefinition is { } clobbered)
                    instruction.ImplicitDefinition = NewName(clobbered, definedHere);

                for (var i = 0; i < instruction.Operands.Count; i++)
                {
                    // Taking a slot's address lets the callee assign it, so the slot stops holding anything that reached this point, UNLESS
                    // nothing reads it afterwards, in which case any write is unobservable and the callee is only reading the value it has now
                    if (instruction.Operands[i] is AddressOf { Target: Register addressed })
                        instruction.SetOperand(i, new AddressOf(_clobbering.Contains(instruction)
                            ? NewName(addressed, definedHere)
                            : CurrentVersion(addressed.Number)));
                }
            }

            // Resolve the phi operands of successors that correspond to this block's outgoing edge.
            // (BDSP fork) a block can reach the same successor over two edges (a conditional jump whose both targets
            // coincide), so it appears in the successor's predecessor list more than once: fill EVERY slot it owns. Only the
            // first (IndexOf) used to be, leaving the other with the unversioned register - an undefined value - which phi
            // removal then copied in last (CalcTool.CalcMezamerupawaaType's loop started from 0: dual run)
            foreach (var successor in block.Successors.Distinct())
            {
                for (var predIndex = 0; predIndex < successor.Predecessors.Count; predIndex++)
                {
                    if (!ReferenceEquals(successor.Predecessors[predIndex], block))
                        continue;

                    foreach (var phi in successor.Instructions)
                    {
                        if (phi.OpCode != OpCode.Phi)
                            continue;

                        var regNumber = ((Register)phi.Operands[0]).Number;
                        phi.SetOperand(1 + predIndex, CurrentVersion(regNumber));
                    }
                }
            }

            // Recurse over the dominator tree.
            dominance.DominanceTree.TryGetValue(block, out var children);
            remaining.Push((new Stack<Block>(children ?? []), definedHere));
        }
    }

    private void RewriteUses(Instruction instruction)
    {
        for (var i = 0; i < instruction.Operands.Count; i++)
        {
            var operand = instruction.Operands[i];

            if (operand is Register register)
            {
                instruction.SetOperand(i, CurrentVersion(register.Number));
            }
            else if (operand is MemoryOperand memory)
            {
                if (memory.Base is Register baseRegister)
                    memory.Base = CurrentVersion(baseRegister.Number);
                if (memory.Index is Register indexRegister)
                    memory.Index = CurrentVersion(indexRegister.Number);

                instruction.SetOperand(i, memory); // MemoryOperand is a struct, write the copy back
            }
        }
    }

    /// <summary>
    /// The version of <paramref name="regNumber"/> currently in scope, or the entry value
    /// (version -1) if it has not been defined on the current path.
    /// </summary>
    private Register CurrentVersion(int regNumber)
    {
        if (_stacks.TryGetValue(regNumber, out var stack) && stack.Count > 0)
            return stack.Peek();

        return _repr.TryGetValue(regNumber, out var register) ? register : new Register(regNumber, null);
    }

    private Register NewName(Register register, List<int> definedHere)
    {
        var regNumber = register.Number;
        // Taking an address does not write a slot. The pointer can be captured
        // BEFORE initialization and used by an out/ref call afterwards. Keep
        // that physical stack location mutable and stable across all stores,
        // calls and branches; only its pointer registers remain SSA values.
        // General machine registers are deliberately NOT made mutable here.
        if(_addressedStackStorage.Contains(regNumber))return _repr[regNumber];

        var version = _counter.TryGetValue(regNumber, out var current) ? current + 1 : 1;
        _counter[regNumber] = version;

        var versioned = register.Copy(version);

        if (!_stacks.TryGetValue(regNumber, out var stack))
            _stacks[regNumber] = stack = new Stack<Register>();

        stack.Push(versioned);
        definedHere.Add(regNumber);

        return versioned;
    }

    /// <summary>
    /// Destroys SSA form by replacing each phi with copies on the incoming edges. For a phi
    /// <c>dest = phi(s0, s1, ...)</c> a <c>Move dest, s[i]</c> is appended (before the terminator)
    /// to the i-th predecessor. Phi operands are positionally aligned to the predecessor list, so
    /// the i-th source belongs to the i-th predecessor.
    /// (gap-ssa) After SSA copy propagation the phi copies of one edge are a PARALLEL copy (a phi may read another phi's
    /// destination of the same block: `i = next; next = i + 1` becomes i' = phi(.., next'), next' = phi(.., next'')), so they are
    /// sequentialised in dependency order, with a temporary to break a cycle (Briggs' swap problem). And a predecessor with
    /// another successor runs its copies on every outgoing edge: when a copied-to local is live on another edge of that
    /// predecessor (or read by its branch) the edge is split and the copies get their own block (the lost-copy problem:
    /// Section_SortByAgility.Execute's `j = i + 1` loop overwrote i on the back edge before the exit edge's `k = i` read it).
    /// </summary>
    public static void Remove(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        EdgeLiveness? liveness = null;
        var nextId = cfg.Blocks.Count == 0 ? 0 : cfg.Blocks.Max(b => b.ID) + 1;
        var temps = 0;
        var added = new List<Block>();

        foreach (var block in cfg.Blocks)
        {
            var phiInstructions = block.Instructions
                .Where(i => i.OpCode == OpCode.Phi)
                .ToList();

            if (phiInstructions.Count == 0)
                continue;

            for (var predIndex = 0; predIndex < block.Predecessors.Count; predIndex++)
            {
                var predecessor = block.Predecessors[predIndex];
                // (BDSP fork) a predecessor listed twice (two edges from one block) gets its copies once: both slots carry
                // the same version, and a second set appended after the first adds nothing but risk
                if (block.Predecessors.IndexOf(predecessor) != predIndex)
                    continue;
                var copies = new List<(LocalVariable Destination, IOperand Source)>();

                foreach (var phi in phiInstructions)
                {
                    if (1 + predIndex >= phi.Operands.Count)
                        continue;

                    var destination = phi.Operands[0];
                    var source = phi.Operands[1 + predIndex];

                    // Skip redundant self-copies.
                    if (Equals(destination, source))
                        continue;

                    if (destination is not LocalVariable local)
                    {
                        // not a local (never seen): the old plain copy, it takes part in no ordering
                        InsertBeforeTerminator(predecessor, [new Instruction(-1, OpCode.Move, destination, source)]);
                        continue;
                    }

                    copies.Add((local, source));
                }

                if (copies.Count == 0)
                    continue;

                var moves = Sequentialize(method, copies, ref temps);

                // the copies sit in the predecessor only when every edge out of it sees them harmlessly
                var otherEdges = predecessor.Successors.Any(s => !ReferenceEquals(s, block));
                var terminator = predecessor.Instructions.Count > 0 && !predecessor.Instructions[^1].IsFallThrough
                    ? predecessor.Instructions[^1] : null;
                var unsafeHere = false;
                if (otherEdges || terminator != null)
                {
                    liveness ??= new EdgeLiveness(cfg);
                    var clobbered = new HashSet<LocalVariable>(copies.Select(c => c.Destination), ReferenceEqualityComparer.Instance);
                    if (terminator != null && Reads(terminator).Any(clobbered.Contains))
                        unsafeHere = true;
                    else if (otherEdges)
                        foreach (var other in predecessor.Successors.Distinct())
                            if (!ReferenceEquals(other, block) && liveness.LiveOnEdge(predecessor, other).Overlaps(clobbered))
                            {
                                unsafeHere = true;
                                break;
                            }
                }

                if (!unsafeHere)
                {
                    InsertBeforeTerminator(predecessor, moves);
                    continue;
                }

                if (SplitEdge(cfg, predecessor, block, predIndex, moves, ref nextId) is { } edge)
                {
                    added.Add(edge);
                    continue;
                }

                // an edge that cannot be split here (a switch, or both edges of a branch into this block with the branch
                // reading a copied-to local): refused rather than a copy that changes what another path sees
                InsertBeforeTerminator(predecessor, [new Instruction(-1, OpCode.NotImplemented,
                    new StringLiteral("Phi copies on an edge that cannot be split would change a value another edge reads"))]);
            }

            foreach (var phi in phiInstructions)
            {
                phi.OpCode = OpCode.Nop;
                phi.SetOperands();
            }
        }

        cfg.Blocks.AddRange(added);
        cfg.RemoveNops();
        cfg.RemoveEmptyBlocks();
    }

    // (gap-ssa) the parallel copy {d_k <- s_k} as a sequence of moves: a copy goes once no other pending copy still reads its
    // destination (the original order kept where it already is one); a cycle (a swap) saves one destination in a temporary first
    private static List<Instruction> Sequentialize(MethodAnalysisContext method, List<(LocalVariable Destination, IOperand Source)> copies,
        ref int temps)
    {
        var pending = copies.ToList();
        var moves = new List<Instruction>();
        while (pending.Count > 0)
        {
            var ready = pending.FindIndex(c => !pending.Any(o => !ReferenceEquals(o.Destination, c.Destination) && ReadsLocal(o.Source, c.Destination)));
            if (ready >= 0)
            {
                var (d, s) = pending[ready];
                moves.Add(new Instruction(-1, OpCode.Move, d, s));
                pending.RemoveAt(ready);
                continue;
            }

            // every pending copy's destination is still read by another: keep the first one's old value aside
            var saved = pending[0].Destination;
            var name = "phi_copy_" + temps++;
            var temp = new LocalVariable(name, new Register(null, name), saved.Type);
            method.Locals.Add(temp);
            moves.Add(new Instruction(-1, OpCode.Move, temp, saved));
            for (var k = 0; k < pending.Count; k++)
                if (ReferenceEquals(pending[k].Source, saved))
                    pending[k] = (pending[k].Destination, temp);
                else if (ReadsLocal(pending[k].Source, saved))
                    throw new System.InvalidOperationException("Phi copy cycle through a compound operand");
        }
        return moves;
    }

    // (gap-ssa) a new block on the edge predecessor -> target holding the copies, then a jump to the target; the predecessor's
    // branch (or fall-through successor) goes to it instead. Null when the edge is not one branch of a jump / conditional jump.
    private static Block? SplitEdge(ISILControlFlowGraph cfg, Block predecessor, Block target, int predIndex, List<Instruction> moves, ref int nextId)
    {
        if (predecessor.Successors.Count(s => ReferenceEquals(s, target)) != 1
            || target.Predecessors.Count(p => ReferenceEquals(p, predecessor)) != 1)
            return null;
        var last = predecessor.Instructions.Count > 0 ? predecessor.Instructions[^1] : null;
        bool JumpsToTarget(Instruction jump) => jump.Operands.Count > 0 && (jump.Operands[0] is Block b ? ReferenceEquals(b, target)
            : jump.Operands[0] is Instruction i && target.Instructions.Any(x => ReferenceEquals(x, i)));
        Instruction? retarget = null;
        if (last is { OpCode: OpCode.ConditionalJump or OpCode.Jump } && JumpsToTarget(last))
            retarget = last;
        else if (last is { OpCode: OpCode.ConditionalJump })
        {
            // the fall-through edge: the target must be the one successor the branch does not name
            if (predecessor.Successors.Count != 2) return null;
        }
        else if (last is { OpCode: OpCode.Jump or OpCode.IndirectJump or OpCode.Return or OpCode.Throw })
            return null;
        else if (predecessor.Successors.Count != 1)
            return null;

        var edge = new Block { ID = nextId++ };
        edge.Instructions.AddRange(moves);
        edge.Instructions.Add(new Instruction(-1, OpCode.Jump, target));
        edge.Predecessors.Add(predecessor);
        edge.Successors.Add(target);
        edge.CalculateBlockType();
        for (var s = 0; s < predecessor.Successors.Count; s++)
            if (ReferenceEquals(predecessor.Successors[s], target))
                predecessor.Successors[s] = edge;
        target.Predecessors[predIndex] = edge;
        retarget?.SetOperand(0, edge);
        return edge;
    }

    // every local an instruction reads: its operands, the locals inside memory / field / array operands (also in the destination
    // position, where they are an address being read), but not a plain destination local
    internal static IEnumerable<LocalVariable> Reads(Instruction instruction)
    {
        var destination = instruction.Destination as LocalVariable;
        var destinationIndex = destination == null ? -1 : instruction.OpCode == OpCode.Call ? 1 : 0;
        for (var n = 0; n < instruction.Operands.Count; n++)
        {
            if (n == destinationIndex && ReferenceEquals(instruction.Operands[n], destination))
                continue;
            foreach (var local in LocalsIn(instruction.Operands[n]))
                yield return local;
        }
    }

    private static bool ReadsLocal(IOperand operand, LocalVariable local) => LocalsIn(operand).Any(l => ReferenceEquals(l, local));

    private static IEnumerable<LocalVariable> LocalsIn(IOperand? operand)
    {
        switch (operand)
        {
            case LocalVariable local:
                yield return local;
                break;
            case MemoryOperand memory:
                foreach (var l in LocalsIn(memory.Base)) yield return l;
                foreach (var l in LocalsIn(memory.Index)) yield return l;
                break;
            case FieldReference field:
                yield return field.Local;
                break;
            case ArrayAccess array:
                yield return array.Array;
                foreach (var l in LocalsIn(array.Index)) yield return l;
                break;
            case ArrayLength length:
                yield return length.Array;
                break;
            case AddressOf address:
                foreach (var l in LocalsIn(address.Target)) yield return l;
                break;
            case ConstantTable table:
                foreach (var l in LocalsIn(table.Index)) yield return l;
                break;
            case PinnedArrayAddress pinnedArray:
                yield return pinnedArray.Array;
                break;
            case PinnedStringAddress pinnedString:
                yield return pinnedString.Text;
                break;
            case PointerAccess pointer:
                yield return pointer.Base;
                foreach (var l in LocalsIn(pointer.Index)) yield return l;
                break;
        }
    }

    // (gap-ssa) liveness on the SSA graph, per edge: what the target reads before writing it (its phis write their destinations
    // first) plus the phi operands that come from this predecessor
    private sealed class EdgeLiveness
    {
        private readonly Dictionary<Block, HashSet<LocalVariable>> _liveIn = new(ReferenceEqualityComparer.Instance);

        public EdgeLiveness(ISILControlFlowGraph cfg)
        {
            var uses = new Dictionary<Block, HashSet<LocalVariable>>(ReferenceEqualityComparer.Instance);
            var defs = new Dictionary<Block, HashSet<LocalVariable>>(ReferenceEqualityComparer.Instance);
            foreach (var block in cfg.Blocks)
            {
                var use = new HashSet<LocalVariable>(ReferenceEqualityComparer.Instance);
                var def = new HashSet<LocalVariable>(ReferenceEqualityComparer.Instance);
                foreach (var instruction in block.Instructions)
                {
                    if (instruction.OpCode == OpCode.Phi)
                    {
                        if (instruction.Operands.Count > 0 && instruction.Operands[0] is LocalVariable phiDestination) def.Add(phiDestination);
                        continue;
                    }
                    foreach (var read in Reads(instruction))
                        if (!def.Contains(read)) use.Add(read);
                    if (instruction.Destination is LocalVariable written) def.Add(written);
                }
                uses[block] = use;
                defs[block] = def;
                _liveIn[block] = new HashSet<LocalVariable>(use, ReferenceEqualityComparer.Instance);
            }

            var work = new Stack<Block>(cfg.Blocks);
            var queued = new HashSet<Block>(cfg.Blocks, ReferenceEqualityComparer.Instance);
            while (work.Count > 0)
            {
                var block = work.Pop();
                queued.Remove(block);
                var live = _liveIn[block];
                var grew = false;
                foreach (var successor in block.Successors.Distinct())
                    foreach (var local in LiveOnEdge(block, successor))
                        if (!defs[block].Contains(local) && live.Add(local))
                            grew = true;
                if (!grew) continue;
                foreach (var predecessor in block.Predecessors)
                    if (queued.Add(predecessor))
                        work.Push(predecessor);
            }
        }

        public HashSet<LocalVariable> LiveOnEdge(Block from, Block to)
        {
            var live = new HashSet<LocalVariable>(_liveIn.TryGetValue(to, out var into) ? into : [], ReferenceEqualityComparer.Instance);
            for (var p = 0; p < to.Predecessors.Count; p++)
            {
                if (!ReferenceEquals(to.Predecessors[p], from)) continue;
                foreach (var phi in to.Instructions)
                    if (phi.OpCode == OpCode.Phi && 1 + p < phi.Operands.Count)
                        foreach (var local in LocalsIn(phi.Operands[1 + p]))
                            live.Add(local);
            }
            return live;
        }
    }

    /// <summary>
    /// Inserts <paramref name="moves"/> at the end of <paramref name="block"/>, but before any
    /// trailing control-flow instruction, so the copies execute on the outgoing edge.
    /// </summary>
    private static void InsertBeforeTerminator(Block block, List<Instruction> moves)
    {
        if (moves.Count == 0)
            return;

        var insertAt = block.Instructions.Count;

        if (insertAt > 0 && !block.Instructions[insertAt - 1].IsFallThrough)
            insertAt--;

        block.Instructions.InsertRange(insertAt, moves);
    }
}
