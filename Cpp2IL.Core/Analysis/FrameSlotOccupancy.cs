using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-typetail r8) A frame slot's struct type comes from what is stored there as a whole at that point, never from an earlier or
// later occupant. clang reuses one slot for structs of different types (a Vector2Int, later a Vector3 built by its constructor;
// a Vector3, later a Quaternion whose four lanes are stored right before get_eulerAngles(&slot)), and boxes a frame struct built
// lane by lane (stp s11, s10 / stp s9, s8 [sp, #0x10]; box(Color, &sp[0x10])). Before SSA (WholeStructInitializationRecovery):
// - a box of a frame struct, and a consumer that reads a slot of several struct types, take the lanes stored into the slot's
//   bytes right before them (same block or straight-line predecessors, no call in between) as their fields: `slot = default(T)`
//   and [slot + k] stores - only when those stores cover every scalar leaf of T exactly and no lane is read again before it is
//   rewritten (else the independent lane slots would lose a definition);
// - a zero run in such a slot takes the type of the consumers it reaches first (all of one type), not of every occupant;
// - a frame address left in a call's argument register by every predecessor alike (tail-merged calls) is that address.
// In SSA (RunEarly, before the type fixpoint) a slot local whose definitions/consumers have several struct types is split
// into its webs (StructReturnSlotSplit's reaching definitions), each typed by its own occupant, so fields resolve against it.
public static class FrameSlotOccupancy
{
    // the struct type each box call proved before SSA (the same instruction objects live on through SSA)
    private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<Instruction, TypeAnalysisContext> BoxTypes = new();

    internal static HashSet<ulong> BoxHelpers(MethodAnalysisContext method)
    {
        var keys = method.AppContext.GetOrCreateKeyFunctionAddresses();
        var helpers = new HashSet<ulong> { keys.il2cpp_value_box, keys.il2cpp_vm_object_box };
        helpers.Remove(0);
        return helpers;
    }

    // box(klass, &slot) of a frame struct (pre-SSA raw call: target, result, X0 = klass, X1 = value pointer): the slot and the
    // boxed struct type, when klass is loaded from a type usage's GOT entry on every path
    internal static (Register Storage, TypeAnalysisContext Type)? Box(MethodAnalysisContext method, ISILControlFlowGraph graph, Block block,
        Instruction call, HashSet<ulong> helpers)
    {
        if (call is not { OpCode: OpCode.Call } || call.Operands.Count < 4 || call.Operands[0] is not Immediate target
            || !helpers.Contains(target.UnsignedValue) || call.Operands[2] is not Register klass || call.Operands[3] is not Register pointer)
            return null;
        var at = block.Instructions.IndexOf(call);
        if (HiddenStructReturnRecovery.ResolveStackAddress(block, at, pointer) is not { } slot || !Offset(slot, out _)) return null;
        var (defBlock, defIndex) = LastWrite(block, at, klass.Name);
        if (defBlock == null) return null;
        if (defBlock.Instructions[defIndex] is not { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: Register cell, Index: null, Addend: 0 }] })
            return null;
        if (MetadataSelectTailDuplication.SameLastWrite(graph, defBlock, cell.Name, defIndex, new HashSet<Block>()) is not { } got) return null;
        var binary = method.AppContext.Binary;
        if (!binary.TryMapVirtualAddressToRaw(got, out _)) return null;
        var usage = binary.ReadPointerAtVirtualAddress(got);
        if (usage == 0 || method.AppContext.LibCpp2IlContext.GetTypeGlobalByAddress(usage) is not { } global) return null;
        var type = method.AppContext.ResolveIl2CppType(global);
        if (type is not { IsValueType: true } || type.IsEnumType || TypeSizes.IsScalarValueType(type) || type.HasAnyGenericParameters()
            || type is GenericInstanceTypeAnalysisContext || TypeSizes.UnboxedSize(type, 8) <= 0) return null;
        BoxTypes.AddOrUpdate(call, type);
        return (slot, type);
    }

    // the last write of `name` before `before` in `block`, back through single predecessors (a call ends the search for the
    // caller-saved registers)
    private static (Block? Block, int Index) LastWrite(Block block, int before, string name)
    {
        for (var depth = 0; depth < 64; depth++)
        {
            for (var k = before - 1; k >= 0; k--)
            {
                var instruction = block.Instructions[k];
                if (instruction.Destination is Register written && written.Name == name) return (block, k);
                if ((instruction.IsCall || instruction.OpCode == OpCode.IndirectCall) && Volatile(name)) return (null, -1);
            }
            if (block.Predecessors is not [var single]) return (null, -1);
            block = single;
            before = block.Instructions.Count;
        }
        return (null, -1);
    }

    private static bool Volatile(string name)
        => name.StartsWith("V", System.StringComparison.Ordinal)
           || name.StartsWith("X", System.StringComparison.Ordinal) && int.TryParse(name.Substring(1), out var number) && number <= 18;

    // the frame slot every predecessor leaves in `pointer` when the call's block writes neither it nor anything else before the call
    internal static Register? SameSlotAtJoin(Block block, Instruction call, Register pointer)
    {
        if (block.Predecessors.Count < 2) return null;
        var at = block.Instructions.IndexOf(call);
        for (var i = 0; i < at; i++)
        {
            var instruction = block.Instructions[i];
            if (instruction.IsCall || instruction.OpCode is OpCode.IndirectCall or OpCode.NotImplemented or OpCode.Invalid or OpCode.Interrupt
                || instruction.Destination is Register { Name: var written } && written == pointer.Name) return null;
        }
        Register? found = null;
        foreach (var predecessor in block.Predecessors)
        {
            if (HiddenStructReturnRecovery.ResolveStackAddress(predecessor, predecessor.Instructions.Count, pointer) is not { } slot
                || !Offset(slot, out _) || found is { } other && other.Name != slot.Name) return null;
            found = slot;
        }
        return found;
    }

    // zero runs in a slot written with several struct types: each run is a default value of the type of the consumers it reaches
    // first on every path (a run reaching consumers of two types, or none, stays as it is)
    internal static int RecoverZeroRuns(MethodAnalysisContext method, ISILControlFlowGraph graph,
        List<(TypeAnalysisContext Type, Block Block, Instruction Call)> consumers, Register storage,
        List<(int Offset, int Order, Block Block, int Start)> positions, List<(int Order, Block Block, int Start)> wild)
    {
        if (!Offset(storage, out var basis)) return 0;
        var sizes = consumers.Select(c => TypeSizes.UnboxedSize(c.Type, 8)).ToList();
        if (sizes.Any(s => s <= 0 || s > 4096)) return 0;
        var end = basis + sizes.Max();
        var types = new Dictionary<Instruction, List<TypeAnalysisContext>>();
        foreach (var (type, _, call) in consumers)
        {
            if (!types.TryGetValue(call, out var list)) types[call] = list = [];
            if (!list.Any(t => TrivialConstructorRecovery.SameType(t, type))) list.Add(type);
        }
        var candidates = positions.Where(p => p.Offset >= basis && p.Offset < end).Select(p => (p.Order, p.Block, p.Start))
            .Concat(wild).OrderBy(c => c.Item1).ToList();
        var count = 0;
        foreach (var (_, block, start) in candidates)
        {
            if (block.Instructions[start].NativeWriteSize == 0) continue;
            if (FirstReached(graph, block, start, types.Keys.ToHashSet(), storage.Name) is not { Count: > 0 } reached) continue;
            var reachedTypes = reached.SelectMany(c => types[c]).ToList();
            if (reachedTypes.Any(t => !TrivialConstructorRecovery.SameType(t, reachedTypes[0]))) continue;
            // structs only: a zero run of a scalar a `ref` argument reads stays a plain zero
            if (reachedTypes[0].IsEnumType || TypeSizes.IsScalarValueType(reachedTypes[0])) continue;
            var size = TypeSizes.UnboxedSize(reachedTypes[0], 8);
            if (WholeStructInitializationRecovery.RecoverGroup(block, start, storage, reachedTypes[0], (int)size)) count++;
        }
        return count;
    }

    // the consumer calls reached first from after (block, start) on every path; a path ends at a consumer or at a write of the
    // slot register itself (null: too many blocks)
    private static HashSet<Instruction>? FirstReached(ISILControlFlowGraph graph, Block block, int start, HashSet<Instruction> consumers, string slot)
    {
        var reached = new HashSet<Instruction>();
        var queue = new Queue<(Block Block, int From)>();
        var seen = new HashSet<Block>();
        queue.Enqueue((block, start + 1));
        var budget = 1024;
        while (queue.Count > 0)
        {
            if (--budget < 0) return null;
            var (current, from) = queue.Dequeue();
            var stopped = false;
            for (var i = from; i < current.Instructions.Count; i++)
            {
                var instruction = current.Instructions[i];
                if (consumers.Contains(instruction)) { reached.Add(instruction); stopped = true; break; }
                // a later store of the run itself is not a new occupant
                if (instruction.Destination is Register { Name: var written } && written == slot
                    && !(ReferenceEquals(current, block) && i < start + 8 && instruction.OpCode == OpCode.Move && instruction.Operands[1] is Immediate { Value: 0 }))
                { stopped = true; break; }
            }
            if (stopped) continue;
            foreach (var successor in current.Successors)
                if (seen.Add(successor)) queue.Enqueue((successor, 0));
        }
        return reached;
    }

    // the struct `type` consumed whole at `call` through &storage, assembled from the lanes stored into its bytes right before
    internal static bool Assemble(MethodAnalysisContext method, Block block, Instruction call, Register storage, TypeAnalysisContext type)
    {
        if (!Offset(storage, out var basis) || type.HasAnyGenericParameters() || type is GenericInstanceTypeAnalysisContext) return false;
        var size = (int)TypeSizes.UnboxedSize(type, 8);
        if (size is <= 0 or > 4096) return false;
        var proof = new LocalVariable("layout-proof", storage, type);
        if (NativeStructCopyRecovery.Leaves(type, proof, 0, size, method) is not { Length: > 0 } leaves) return false;
        var covered = new bool[size];
        bool Complete() => leaves.All(l => Enumerable.Range((int)l.Offset, l.Width).All(k => covered[k]));
        bool Overlaps(Register r, int width) => Offset(r, out var o) && o < basis + size && o + System.Math.Max(width, 1) > basis;
        var convert = new List<(Block Block, Instruction Store)>();
        var typed = false;
        var current = block;
        var at = block.Instructions.IndexOf(call);
        if (at < 0) return false;
        var stop = false;
        for (var hop = 0; hop < 8 && !stop; hop++)
        {
            for (var i = (hop == 0 ? at : current.Instructions.Count) - 1; i >= 0 && !Complete(); i--)
            {
                var instruction = current.Instructions[i];
                if (instruction.OpCode is OpCode.Nop or OpCode.Jump or OpCode.ConditionalJump) continue;
                if (instruction.IsCall || instruction.OpCode is OpCode.IndirectCall or OpCode.NotImplemented or OpCode.Invalid or OpCode.Interrupt)
                { stop = true; break; }
                if (instruction.Destination is MemoryOperand { Base: Register b, Index: null } memory && b.Name == storage.Name)
                {
                    var w = instruction.NativeWriteSize;
                    if (w <= 0 || memory.Addend < 0 || memory.Addend + w > size) return false;
                    for (var k = 0; k < w; k++) covered[memory.Addend + k] = true;
                    continue;
                }
                if (instruction.Destination is Register written && Overlaps(written, instruction.NativeWriteSize))
                {
                    if (written.Name == storage.Name && instruction is { OpCode: OpCode.Move, Operands: [_, DefaultStructValue zero] })
                    {
                        if (!TrivialConstructorRecovery.SameType(zero.Type, type)) return false;
                        for (var k = 0; k < size; k++) covered[k] = true;
                        typed = true;
                        continue;
                    }
                    Offset(written, out var start);
                    var w = instruction.NativeWriteSize;
                    if (w <= 0 || start < basis || start - basis + w > size) return false;
                    var o = start - basis;
                    if (Enumerable.Range(o, w).All(k => covered[k])) continue;   // rewritten before the consumer
                    // the whole value in one store (a one-field struct copied in a register): already a value of its own type
                    if (o == 0 && w == size && !covered.Any(c => c)) return false;
                    if (Enumerable.Range(o, w).Any(k => covered[k])) return false;
                    if (AddressedStackFieldStoreRecovery.Pieces(current, i, storage, type) is not { } pieces)
                    {
                        // a store into padding only
                        if (!leaves.Any(l => l.Offset < o + w && o < l.Offset + l.Width)) continue;
                        return false;
                    }
                    if (pieces.Sum(p => p.Width) != w) return false;
                    for (var k = 0; k < w; k++) covered[o + k] = true;
                    convert.Add((current, instruction));
                    continue;
                }
                // the slot's bytes reached by any other address than the consumer's own
                if (instruction.Operands.Any(op => op is AddressOf { Target: Register a } && a.Name != storage.Name && Overlaps(a, 1))) return false;
            }
            if (stop || Complete() || current.Predecessors.Count != 1 || current.Predecessors[0].Successors.Count != 1) break;
            current = current.Predecessors[0];
        }
        if (!Complete() || convert.Count == 0) return false;
        var graph = method.ControlFlowGraph!;
        foreach (var (storeBlock, store) in convert)
            if (store.Destination is Register lane && lane.Name != storage.Name && ReadLater(graph, storeBlock, storeBlock.Instructions.IndexOf(store), lane.Name))
                return false;
        foreach (var (storeBlock, store) in convert)
        {
            var index = storeBlock.Instructions.IndexOf(store);
            var pieces = AddressedStackFieldStoreRecovery.Pieces(storeBlock, index, storage, type)!;
            var first = pieces[0];
            store.SetOperands(new MemoryOperand(storage, addend: first.Offset), first.Value);
            store.NativeWriteSize = first.Width; store.NativeZeroSize = 0;
            storeBlock.Instructions.InsertRange(index + 1, pieces.Skip(1).Select(piece =>
                new Instruction(-1, OpCode.Move, new MemoryOperand(storage, addend: piece.Offset), piece.Value) { NativeWriteSize = piece.Width }));
        }
        if (!typed)
        {
            var (earliestBlock, earliest) = convert[^1];
            earliestBlock.Instructions.Insert(earliestBlock.Instructions.IndexOf(earliest), new Instruction(-1, OpCode.Move, storage, new DefaultStructValue(type)));
        }
        return true;
    }

    // whether the value stored into `name` at (block, index) can be read before `name` is written again
    private static bool ReadLater(ISILControlFlowGraph graph, Block block, int index, string name)
    {
        var queue = new Queue<(Block Block, int From)>();
        var seen = new HashSet<Block>();
        queue.Enqueue((block, index + 1));
        var budget = 4096;
        while (queue.Count > 0)
        {
            if (--budget < 0) return true;
            var (current, from) = queue.Dequeue();
            var killed = false;
            for (var i = from; i < current.Instructions.Count; i++)
            {
                var instruction = current.Instructions[i];
                var destination = instruction.Destination as Register?;
                for (var k = 0; k < instruction.Operands.Count; k++)
                {
                    var operand = instruction.Operands[k];
                    if (operand is Register r && destination is { } d && r == d && k == (instruction.OpCode is OpCode.Call or OpCode.IndirectCall ? 1 : 0)) continue;
                    if (Mentions(operand, name)) return true;
                }
                if (destination is { Name: var written } && written == name) { killed = true; break; }
            }
            if (killed) continue;
            foreach (var successor in current.Successors)
                if (seen.Add(successor)) queue.Enqueue((successor, 0));
        }
        return false;
    }

    private static bool Mentions(IOperand operand, string name) => operand switch
    {
        Register r => r.Name == name,
        MemoryOperand m => m.Base is Register b && b.Name == name || m.Index is Register x && x.Name == name,
        AddressOf a => Mentions(a.Target, name),
        _ => false,
    };

    // (SSA, before the type fixpoint) a frame-slot local (address taken, so one local through SSA) whose occupants have different
    // struct types: one local per web of reaching definitions, typed by its occupant. Definitions: writes of the local (a
    // default(T) of WholeStructInitializationRecovery / Assemble types the web) and value constructors on its address; typed uses:
    // its address as a struct method's receiver or as a box's value. Any other use of its address refuses the split (left to
    // StructReturnSlotSplit, after copy propagation).
    public static int SplitEarly(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var all = graph.Instructions.ToList();
        var takes = new Dictionary<LocalVariable, List<Instruction>>();
        var stray = new HashSet<LocalVariable>();
        foreach (var instruction in all)
            for (var k = 0; k < instruction.Operands.Count; k++)
            {
                if (instruction.Operands[k] is not AddressOf { Target: LocalVariable slot } || !slot.Register.Name.StartsWith("stack_", System.StringComparison.Ordinal)) continue;
                if (k == 1 && instruction is { OpCode: OpCode.Move, Operands: [LocalVariable, _] })
                {
                    if (!takes.TryGetValue(slot, out var list)) takes[slot] = list = [];
                    list.Add(instruction);
                }
                else stray.Add(slot);
            }
        if (takes.Count == 0) return 0;
        // uses of every local by real (non-phi) instructions, and phis whose value reaches one
        var uses = new Dictionary<LocalVariable, List<Instruction>>();
        foreach (var instruction in all)
            foreach (var operand in instruction.Operands)
                if (operand is LocalVariable used && !ReferenceEquals(used, instruction.Destination))
                {
                    if (!uses.TryGetValue(used, out var list)) uses[used] = list = [];
                    list.Add(instruction);
                }
        var livePhis = new HashSet<Instruction>();
        var liveLocals = new HashSet<LocalVariable>(all.Where(i => i.OpCode != OpCode.Phi)
            .SelectMany(i => i.Operands.Where(o => !ReferenceEquals(o, i.Destination))).OfType<LocalVariable>());
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var phi in all.Where(i => i.OpCode == OpCode.Phi && i.Destination is LocalVariable d && liveLocals.Contains(d)))
                if (livePhis.Add(phi))
                {
                    foreach (var input in phi.Operands.Skip(1).OfType<LocalVariable>()) liveLocals.Add(input);
                    changed = true;
                }
        }
        var app = method.AppContext;
        MethodAnalysisContext? Callee(Instruction call) => call.Operands.Count > 0 ? call.Operands[0] switch
        {
            MethodAnalysisContext m => m,
            Immediate a when app.MethodsByAddress.TryGetValue(a.UnsignedValue, out var list) && list.Count == 1 => list[0],
            _ => null,
        } : null;
        var helpers = BoxHelpers(method);
        var split = 0;
        foreach (var (local, addressTakes) in takes)
        {
            if (stray.Contains(local) || local.IsThis || local.IsReturnBuffer || method.ParameterLocals.Contains(local)) continue;
            // the consumer of each address: (call, whole definition?, type); null: an address that goes anywhere else
            var consumers = new Dictionary<Instruction, (Instruction Call, bool Defines, TypeAnalysisContext Type)>();
            var dead = new HashSet<Instruction>();
            var ok = true;
            foreach (var take in addressTakes)
            {
                var register = (LocalVariable)take.Operands[0];
                var real = uses.TryGetValue(register, out var list) ? list.Where(u => u.OpCode != OpCode.Phi || livePhis.Contains(u)).Distinct().ToList() : [];
                if (real.Count == 0) { dead.Add(take); continue; }
                if (real is not [var call] || !call.IsCall || call.Operands.Count(o => ReferenceEquals(o, register)) != 1) { ok = false; break; }
                var position = -1;
                for (var k = 0; k < call.Operands.Count; k++) if (ReferenceEquals(call.Operands[k], register)) position = k;
                var first = call.OpCode == OpCode.CallVoid ? 1 : 2;
                if (call.OpCode == OpCode.Call && call.Operands[0] is Immediate boxAt && helpers.Contains(boxAt.UnsignedValue))
                {
                    if (position != 3 || register.Register.Name != "X1" || !BoxTypes.TryGetValue(call, out var boxed)) { ok = false; break; }
                    consumers[take] = (call, false, boxed);
                    continue;
                }
                if (Callee(call) is not { IsStatic: false, DeclaringType: { IsValueType: true } owner } callee || owner.IsEnumType
                    || TypeSizes.IsScalarValueType(owner) || owner.HasAnyGenericParameters() || position != first || register.Register.Name != "X0")
                {
                    // (gap-verify r8) or a `ref T` / `T*` argument of a direct call (BTL_SERVER.seq_TIMEUP_COMMAND: one slot is the
                    // void* sendData of GenerateSendData(&data, ..) in one switch arm and the POKECON passed as `ref` to
                    // CheckBattleResult in another): the callee reads / writes T there, the web around it holds a T
                    if (Callee(call) is { } byRefCallee && position - first - (byRefCallee.IsStatic ? 0 : 1) is var p
                        && p >= 0 && p < byRefCallee.Parameters.Count && byRefCallee.Parameters[p].ParameterType switch
                        {
                            ByRefTypeAnalysisContext { ElementType: { } e } => e,
                            PointerTypeAnalysisContext { ElementType: { } e } => e,
                            _ => null
                        } is { } pointee && !pointee.HasAnyGenericParameters() && pointee is not GenericParameterTypeAnalysisContext)
                    { consumers[take] = (call, false, pointee); continue; }
                    ok = false; break;
                }
                consumers[take] = (call, callee.Name == ".ctor", owner);
            }
            if (!ok) continue;
            var defs = all.Where(i => ReferenceEquals(i.Destination, local)).ToList();
            // the struct a definition writes whole: a default(T), or a call's struct result (the hidden return buffer)
            TypeAnalysisContext? WholeType(Instruction d) => d switch
            {
                { OpCode: OpCode.Move, Operands: [_, DefaultStructValue zero] } => zero.Type,
                { OpCode: OpCode.Call } when Callee(d) is { ReturnType: { IsValueType: true } returned } && !returned.IsEnumType
                    && !TypeSizes.IsScalarValueType(returned) && !returned.HasAnyGenericParameters() => returned,
                _ => null,
            };
            var typedDefs = defs.Select(WholeType).OfType<TypeAnalysisContext>().Concat(consumers.Values.Select(c => c.Type)).ToList();
            if (typedDefs.Count < 2 || typedDefs.All(t => TrivialConstructorRecovery.SameType(t, typedDefs[0]))) continue;
            var defining = consumers.Values.Where(c => c.Defines).Select(c => c.Call).ToHashSet();
            var reading = consumers.Values.Where(c => !c.Defines).GroupBy(c => c.Call).ToDictionary(g => g.Key, g => g.First().Type);
            if (defining.Overlaps(reading.Keys)) continue;
            var allDefs = defs.Concat(defining).ToList();
            var defId = allDefs.Select((d, k) => (d, k)).ToDictionary(p => p.d, p => p.k);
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
            var parent = Enumerable.Range(0, allDefs.Count).ToArray();
            int Find(int x) => parent[x] == x ? x : parent[x] = Find(parent[x]);
            var webUses = new List<(Instruction Instruction, int Def)>();
            var takeSet = addressTakes.ToHashSet();
            // a store into the slot's bytes ([slot + k] = v) that no read sees before the slot is written whole again (the zeroing
            // clang emits before a value constructor) belongs to no occupant: it is dropped, not taken as a read of the occupant
            // before it
            bool PartialWrite(Instruction i) => i.Destination is MemoryOperand { Base: LocalVariable b } && ReferenceEquals(b, local)
                && i.Operands.Skip(1).All(o => !Contains(o, local));
            bool Reads(Instruction i) => !takeSet.Contains(i) && !PartialWrite(i) && (reading.ContainsKey(i)
                || i.Operands.Where(o => !ReferenceEquals(o, i.Destination) || o is not LocalVariable).Any(o => Contains(o, local)));
            bool SeenLater(Block block, int index)
            {
                var pending = new Stack<(Block Block, int Start)>();
                var visited = new HashSet<Block>();
                pending.Push((block, index + 1));
                while (pending.Count > 0)
                {
                    var (current, start) = pending.Pop();
                    var stopped = false;
                    for (var k = start; k < current.Instructions.Count; k++)
                    {
                        var i = current.Instructions[k];
                        if (Reads(i)) return true;
                        if (defId.ContainsKey(i)) { stopped = true; break; }
                    }
                    if (stopped) continue;
                    if (visited.Count > 2048) return true;
                    foreach (var successor in current.Successors)
                        if (visited.Add(successor)) pending.Push((successor, 0));
                }
                return false;
            }
            var deadWrites = new HashSet<Instruction>();
            foreach (var block in blocks)
                for (var k = 0; k < block.Instructions.Count; k++)
                    if (PartialWrite(block.Instructions[k]) && !SeenLater(block, k)) deadWrites.Add(block.Instructions[k]);
            foreach (var block in blocks)
            {
                var current = new HashSet<int>(inSets[block]);
                foreach (var i in block.Instructions)
                {
                    if (!takeSet.Contains(i) && !deadWrites.Contains(i) && (reading.ContainsKey(i)
                        || i.Operands.Where(o => !ReferenceEquals(o, i.Destination) || o is not LocalVariable).Any(o => Contains(o, local))))
                    {
                        if (current.Count == 0) { ok = false; break; }
                        webUses.Add((i, current.First()));
                        foreach (var other in current) parent[Find(other)] = Find(current.First());
                    }
                    if (defId.TryGetValue(i, out var id)) { current.Clear(); current.Add(id); }
                }
                if (!ok) break;
            }
            if (!ok) continue;
            // the type of each web: its default(T) definitions, constructors and typed readers, all one type
            var webTypes = new Dictionary<int, TypeAnalysisContext>();
            bool Type(int web, TypeAnalysisContext type)
            {
                if (webTypes.TryGetValue(web, out var known)) return TrivialConstructorRecovery.SameType(known, type);
                webTypes[web] = type; return true;
            }
            foreach (var d in allDefs)
            {
                var type = defining.Contains(d) ? consumers.Values.First(c => ReferenceEquals(c.Call, d)).Type : WholeType(d);
                if (type != null && !Type(Find(defId[d]), type)) { ok = false; break; }
            }
            if (!ok) continue;
            foreach (var (use, def) in webUses)
                if (reading.TryGetValue(use, out var readType) && !Type(Find(def), readType)) { ok = false; break; }
            if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_OCCUPANCY") is { Length: > 0 } traced && method.FullName.Contains(traced))
            {
                foreach (var d in allDefs) System.Console.Error.WriteLine($"occupancy {local.Name} web {Find(defId[d])} def {d}");
                foreach (var (u, d) in webUses) System.Console.Error.WriteLine($"occupancy {local.Name} web {Find(d)} use {u}");
            }
            if (!ok || webTypes.Values.All(t => TrivialConstructorRecovery.SameType(t, webTypes.Values.First())) || webTypes.Count < 2) continue;
            foreach (var write in deadWrites) { write.OpCode = OpCode.Nop; write.SetOperands(); }
            // one local per web (the first keeps the slot's local), typed by its occupant
            var replacement = new Dictionary<int, LocalVariable>();
            var n = 0;
            foreach (var web in allDefs.Select((d, k) => Find(k)).Distinct())
            {
                webTypes.TryGetValue(web, out var type);
                var target = n++ == 0 ? local : new LocalVariable(local.Name + "_o" + n, local.Register, type);
                if (ReferenceEquals(target, local)) local.Type = type;
                else method.Locals.Add(target);
                replacement[web] = target;
            }
            foreach (var d in defs)
                if (replacement[Find(defId[d])] is var target && !ReferenceEquals(target, local)) d.Destination = target;
            foreach (var (use, def) in webUses)
            {
                var target = replacement[Find(def)];
                if (ReferenceEquals(target, local)) continue;
                for (var k = 0; k < use.Operands.Count; k++)
                    if (!(ReferenceEquals(use.Operands[k], use.Destination) && use.Operands[k] is LocalVariable) && Contains(use.Operands[k], local))
                        use.SetOperand(k, InlineClassCastRecovery.Replace(use.Operands[k], local, target));
            }
            // a narrower read of a typed web's first bytes (`ldr s8, [sp, #m]` of a Matrix4x4 slot) is its first leaf of exactly that
            // width, now that the web has its type (else copy propagation would carry the whole struct into the float arithmetic)
            foreach (var (use, def) in webUses)
                if (use is { OpCode: OpCode.Move, NativeReadSize: > 0, Operands: [LocalVariable, LocalVariable read] } && replacement[Find(def)] is { Type: { } webType } web
                    && ReferenceEquals(read, web) && use.NativeReadSize < TypeSizes.UnboxedSize(webType, 8)
                    && NestedFieldAccess.Find(webType, web, 0, use.NativeReadSize, method) is { } leaf && TypeSizes.UnboxedSize(leaf.Field.FieldType, 8) == use.NativeReadSize
                    && (TypeSizes.IsScalarValueType(leaf.Field.FieldType) || leaf.Field.FieldType.IsEnumType))
                    use.SetOperand(1, leaf);
            // each address names the local of the web its consumer sees (a constructor: the web it starts)
            foreach (var (take, consumer) in consumers)
            {
                int web;
                if (consumer.Defines) web = Find(defId[consumer.Call]);
                else web = Find(webUses.First(u => ReferenceEquals(u.Instruction, consumer.Call)).Def);
                if (!ReferenceEquals(replacement[web], local)) take.SetOperand(1, new AddressOf(replacement[web]));
            }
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

    internal static bool Offset(Register register, out int offset)
    {
        offset = 0; var name = register.Name;
        if (!name.StartsWith("stack_", System.StringComparison.Ordinal)) return false;
        var text = name.Substring(6); var negative = text.StartsWith("-", System.StringComparison.Ordinal);
        if (negative) text = text.Substring(1);
        if (!int.TryParse(text, NumberStyles.AllowHexSpecifier, CultureInfo.InvariantCulture, out var value) || value < 0) return false;
        offset = negative ? -value : value; return true;
    }
}
