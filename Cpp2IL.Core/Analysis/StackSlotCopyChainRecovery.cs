using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-e2e) A large struct passed by value is passed as a pointer to a frame copy, and clang builds that copy slot by slot from
// another frame copy, itself copied slot by slot from the local the method built field by field (EncountDataWork.Create:
// `ENC_SV_DATA data = default; data.X = ...; PlayerWork.Enc_SV_Data = data;` - data at stack_-70, a temp at stack_-C0, the
// argument at stack_-110, each 0x50 bytes moved as `Move X9, stack_S+k; Move stack_D+k, X9`). The slot model saw ten
// unrelated 8-byte locals per copy, and the argument's slots, never read as such, died: the setter got a zero struct.
// Before SSA: for a call whose by-value parameter T (more than 16 bytes) is passed as &stack_A, the stores covering [A, A+n)
// in the call's block (each the copy of the slot at the same offset of ONE other region S, loaded in that block and not
// written in between) become one whole move `stack_A = stack_S`, and S is a region of T in turn - its own covering copy is
// found the same way, back through single-predecessor blocks. The region where the chain ends (built in place) gets every slot
// access inside it as [stack_R + k]: the struct's bytes. Any piece of another shape, a slot of the range read or written
// between, an address taken inside a region: nothing changes.
public static class StackSlotCopyChainRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.AppContext.InstructionSet is not NewArmV8InstructionSet || method.ControlFlowGraph is not { } graph
            || method.AppContext.InstructionSet.CallingConventionResolver is not Arm64CallingConventionResolver resolver) return 0;
        _barrier = method.AppContext.GetOrCreateKeyFunctionAddresses().il2cpp_codegen_write_barrier;
        var count = 0;
        foreach (var block in graph.Blocks.ToList())
        foreach (var call in block.Instructions.ToList())
        {
            if (call is not { OpCode: OpCode.Call or OpCode.CallVoid, Operands: [Immediate target, ..] }
                || !method.AppContext.MethodsByAddress.TryGetValue(target.UnsignedValue, out var callees) || callees.Count == 0) continue;
            var callee = NewArmV8InstructionSet.RepresentativeCallee(callees);
            var operands = resolver.ResolveForManaged(callee);
            for (var p = 0; p < callee.Parameters.Count; p++)
            {
                var ordinal = p + (callee.IsStatic ? 0 : 1);
                if (ordinal >= operands.Length || operands[ordinal] is not Register { Name: var argumentRegister } || !argumentRegister.StartsWith("X")
                    || callee.Parameters[p].ParameterType is not { IsValueType: true, IsEnumType: false } type || TypeSizes.IsScalarValueType(type)
                    || type.HasAnyGenericParameters() || type is GenericInstanceTypeAnalysisContext) continue;
                var size = TypeSizes.UnboxedSize(type, 8);
                if (size is <= 16 or > 1024) continue;
                var index = block.Instructions.IndexOf(call);
                if (Environment.GetEnvironmentVariable("CPP2IL_TRACE_COPYCHAIN") == "1")
                    Console.Error.WriteLine($"copychain {call} param {p} {type.Name} reg {argumentRegister} last {Last(block, index, argumentRegister)}");
                if (Last(block, index, argumentRegister) is not { Operands: [_, AddressOf { Target: Register argument }] } || !Offset(argument, out var a)) continue;
                count += Chain(graph, block, index, a, size, type);
            }
        }
        return count;
    }

    // the chain of whole copies ending in region `destination` (written before `before` in `block`); returns how many it made
    private static int Chain(ISILControlFlowGraph graph, Block block, int before, int destination, long size, TypeAnalysisContext type)
    {
        // packed pieces (several leaves in one store) whose value is a known constant: stored as that immediate
        var constants = new Dictionary<Instruction, long>();
        // the chain first, nothing changed yet
        var hops = new List<(int Destination, int Source, List<Instruction> Pieces, Instruction Last, Block Block)>();
        for (var depth = 0; depth < 4; depth++)
        {
            if (FindCopy(graph, ref block, ref before, destination, size) is not var (source, pieces, lastPiece) || pieces == null) break;
            hops.Add((destination, source, pieces, lastPiece!, block));
            destination = source;
            before = block.Instructions.IndexOf(lastPiece!);
        }
        // frame structs whose address a call receives (filled by ref, `SetupSealTemplate(ref data)`): the register an AddressOf wrote,
        // passed straight on to a call (GC write barriers aside, which take field addresses of structs built in place)
        var addressTaken = new HashSet<int>();
        foreach (var b in graph.Blocks)
        for (var n = 0; n < b.Instructions.Count; n++)
        {
            var call = b.Instructions[n];
            if (!call.IsCall || call.Operands.Count < 2 || call.Operands[0] is not Immediate) continue;
            foreach (var argument in call.Operands.Skip(1).OfType<Register>())
                if (Last(b, n, argument.Name) is { Operands: [_, AddressOf { Target: Register ar }] } && Offset(ar, out var ak)
                    && !(n + 1 <= b.Instructions.Count && IsBarrierLike(call)))
                    addressTaken.Add(ak);
        }
        // hidden return buffers of calls (`Call f, stack_B, ..`): a value read from one is a copy of the returned struct, which the
        // whole-copy passes model (MysteryGiftWork: data = PlayerWork.MysteryGiftData; data.f = ..)
        var returnBuffers = new List<(int Start, long Size)>();
        foreach (var c in graph.Instructions)
            if (c is { OpCode: OpCode.Call, Operands: [Immediate, Register storage, ..] } && Offset(storage, out var bs))
                returnBuffers.Add((bs, 4096));
        // the region it ends at must be built in ONE block by plain slot stores covering all of it, and be touched nowhere else
        // but by the chain's own loads (then it is exactly that struct); else one hop shorter
        while (hops.Count > 0)
        {
            var root = hops[^1].Source;
            var loads = hops[^1].Pieces.Select(p => LoadOf(hops[^1].Block, hops[^1].Block.Instructions.IndexOf(p), ((Register)p.Operands[1]).Name)).ToHashSet();
            Block? home = null; var bytes = new bool[size]; var ok = true; Instruction? first = null;
            constants.Clear();
            foreach (var b in graph.Blocks)
            foreach (var i in b.Instructions)
            {
                if (!i.Operands.Any(o => Touches(o, root, size))) continue;
                if (loads.Contains(i)) continue;
                if (i is { OpCode: OpCode.Move, Operands: [Register { Name: var n } r, _] } && Offset(r, out var k) && i.NativeWriteSize is 1 or 2 or 4 or 8
                    && k >= root && k + i.NativeWriteSize <= root + size && !i.Operands.Skip(1).Any(o => Touches(o, root, size)) && (home == null || ReferenceEquals(home, b))
                    // each store exactly one leaf field (a packed pair would stay an unresolvable [slot + k]) - or whole leaves and
                    // padding when its value is a known constant (the lane passes split it later): a copy of a slot written once,
                    // with a constant
                    && (SlotLeaf.Exact(type, k - root, i.NativeWriteSize)
                        || SlotLeaf.WholeLeaves(type, k - root, i.NativeWriteSize) && ConstantPiece(graph, b, i) is { } constantValue
                           && constants.TryAdd(i, constantValue)))
                {
                    // a value loaded from heap memory makes this a heap-to-frame copy (HeapFieldStackCopy's): not ours
                    if (i.Operands[1] is Register { Name: var vn } && HeapLoadOf(b, b.Instructions.IndexOf(i), vn)) { ok = false; continue; }
                    // ... and a value loaded from a frame struct whose address is taken (a struct a call filled by ref): a copy of
                    // that struct, which the existing copy passes model whole
                    if (i.Operands[1] is Register { Name: var fn } && LoadOf(b, b.Instructions.IndexOf(i), fn) is { Operands: [_, Register fromSlot] }
                        && Offset(fromSlot, out var fromOffset) && (addressTaken.Any(z => z <= fromOffset && fromOffset < z + size)
                            || returnBuffers.Any(rb => rb.Start <= fromOffset && fromOffset < rb.Start + rb.Size)
                            // ... or from a slot that itself holds a copied value (loaded from memory or another slot): the root is then
                            // a copy of some struct, not one built in place
                            || !PrimarySlot(graph, fromSlot.Name))) { ok = false; continue; }
                    home = b; first ??= i;
                    for (var x = 0; x < i.NativeWriteSize; x++) bytes[k - root + x] = true;
                    continue;
                }
                if (Environment.GetEnvironmentVariable("CPP2IL_TRACE_COPYCHAIN") == "1") Console.Error.WriteLine($"  root {root} refused by {i}");
                ok = false;
            }
            if (Environment.GetEnvironmentVariable("CPP2IL_TRACE_COPYCHAIN") == "1") Console.Error.WriteLine($"  root {root} ok {ok} home {home?.ID} covered {bytes.Count(x => x)}/{size}");
            if (ok && home != null && bytes.All(x => x)) break;
            hops.RemoveAt(hops.Count - 1);
        }
        if (hops.Count == 0) return 0;
        foreach (var hop in hops)
        {
            foreach (var piece in hop.Pieces.Where(x => !ReferenceEquals(x, hop.Last))) { piece.OpCode = OpCode.Nop; piece.SetOperands(); piece.NativeWriteSize = 0; }
            hop.Last.SetOperands(new Register(null, SlotName(hop.Destination)), new Register(null, SlotName(hop.Source)));
            hop.Last.NativeWriteSize = hop.Last.NativeReadSize = 0;
        }
        foreach (var (piece, value) in constants) piece.SetOperand(1, new Immediate(value));
        var rootRegion = hops[^1].Source;
        Instruction? firstStore = null;
        foreach (var instruction in graph.Instructions)
            for (var slot = 0; slot < instruction.Operands.Count; slot++)
            {
                if (instruction.Operands[slot] is not Register r || !Offset(r, out var k) || k < rootRegion || k >= rootRegion + size) continue;
                var width = slot == 0 && instruction.Destination != null ? instruction.NativeWriteSize : instruction.NativeReadSize;
                if (width <= 0 || k + width > rootRegion + size) continue;
                if (slot == 0) firstStore ??= instruction;
                instruction.SetOperand(slot, new MemoryOperand(new Register(null, SlotName(rootRegion)), addend: k - rootRegion));
            }
        // the type for the typing passes: a dead `stack_R = default(T)` before the stores (they write every byte of it)
        if (firstStore != null && graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(firstStore)) is { } storeBlock)
        {
            var at = storeBlock.Instructions.Where(x => x.Operands.Count > 0 && x.Operands[0] is MemoryOperand { Base: Register { Name: var bn } } && bn == SlotName(rootRegion))
                .Select(x => storeBlock.Instructions.IndexOf(x)).Min();
            storeBlock.Instructions.Insert(at, new Instruction(firstStore.Index, OpCode.Move, new Register(null, SlotName(rootRegion)), new DefaultStructValue(type))
                { NativeAddress = firstStore.NativeAddress });
        }
        return hops.Count;
    }

    // the stores covering [destination, destination + size) before `before` (in `block`, else back through single predecessors when
    // the block holds none of them), each `Move stack_D+k, Xr` with Xr last written by `Move Xr, stack_S+k` (same width, S fixed)
    private static (int Source, List<Instruction>? Pieces, Instruction? Last)? FindCopy(ISILControlFlowGraph graph, ref Block block, ref int before, int destination, long size)
    {
        for (var hop = 0; hop < 4; hop++)
        {
            var pieces = new List<Instruction>();
            int? source = null;
            var covered = new bool[size];
            var bad = false;
            for (var n = before - 1; n >= 0 && !bad && !covered.All(x => x); n--)
            {
                var store = block.Instructions[n];
                if (store.IsCall) break;
                // an address computed into a register (the argument pointer itself) touches no slot
                if (store is { OpCode: OpCode.Move, Operands: [Register { Name: var addressTo }, AddressOf] } && !addressTo.StartsWith("stack_", StringComparison.Ordinal)) continue;
                if (store is not { OpCode: OpCode.Move, Operands: [Register { Name: var to } d, var value] } || !Offset(d, out var k) || k < destination || k >= destination + size)
                {
                    // a write of a destination slot after the copy, or any access between its pieces: not one plain copy
                    var touches = store.Operands.Any(o => Touches(o, destination, size));
                    var writes = store.Destination is { } w && Touches(w, destination, size);
                    if (writes || touches && pieces.Count > 0) bad = true;
                    continue;
                }
                var width = store.NativeWriteSize;
                // bytes a later piece already writes: this store is overwritten
                if (width is 1 or 2 or 4 or 8 && k + width <= destination + size && Enumerable.Range(0, width).All(b => covered[k - destination + b])) continue;
                if (width is not (1 or 2 or 4 or 8) || k + width > destination + size || value is not Register { Name: var from }
                    || LoadOf(block, n, from) is not { } load || load.Operands[1] is not Register sr || !Offset(sr, out var sk) || load.NativeReadSize != width)
                { bad = true; break; }
                var s = sk - (k - destination);
                if (source != null && source != s) { bad = true; break; }
                source = s;
                for (var b = 0; b < width; b++) covered[k - destination + b] = true;
                pieces.Add(store);
            }
            var here = block;
            if (!bad && pieces.Count > 0 && covered.All(x => x) && source is { } src && (src + size <= destination || destination + size <= src))
            {
                // the source unchanged from its first load to the last piece
                var firstLoad = pieces.Select(p => LoadOf(here, here.Instructions.IndexOf(p), ((Register)p.Operands[1]).Name)!)
                    .Select(l => here.Instructions.IndexOf(l)).Min();
                var lastAt = here.Instructions.IndexOf(pieces[0]);
                if (Enumerable.Range(firstLoad, lastAt - firstLoad + 1).Select(x => here.Instructions[x])
                        .Any(x => x.Destination is { } w && Touches(w, src, size))) return null;
                return (src, pieces, pieces[0]);
            }
            if (Environment.GetEnvironmentVariable("CPP2IL_TRACE_COPYCHAIN") == "1")
                Console.Error.WriteLine($"  findcopy dst {destination} pieces {pieces.Count} bad {bad} source {source} covered {covered.Count(x => x)}/{size}");
            if (pieces.Count > 0 || bad) return null;
            // no piece here: back to the immediate dominator, when nothing in the blocks it dominates (but this one's subtree) touches
            // the destination (a class-init check between the copy and its use)
            var dominance = new DominatorInfo(graph);
            var current = block;
            var dominators = graph.Blocks.Where(x => !ReferenceEquals(x, current) && dominance.Dominates(x, current)).ToList();
            var idom = dominators.FirstOrDefault(x => dominators.All(o => dominance.Dominates(o, x)));
            if (idom == null || idom == graph.EntryBlock) return null;
            if (graph.Blocks.Where(x => !ReferenceEquals(x, idom) && dominance.Dominates(idom, x) && !dominance.Dominates(current, x))
                    .SelectMany(x => x.Instructions).Any(i => i.Operands.Any(o => Touches(o, destination, size)))) return null;
            block = idom;
            before = block.Instructions.Count;
        }
        return null;
    }

    private static bool Touches(IOperand operand, int start, long size) => operand switch
    {
        Register r => Offset(r, out var k) && k >= start && k < start + size,
        AddressOf { Target: Register t } => Offset(t, out var k2) && k2 >= start && k2 < start + size,
        MemoryOperand { Base: Register b } => Offset(b, out var k3) && k3 >= start && k3 < start + size,
        _ => false,
    };

    // a call of the GC write barrier: (x0 = field address, x1 = value), nothing returned - recognised by its key function address
    private static ulong _barrier;
    private static bool IsBarrierLike(Instruction call) => call.Operands[0] is Immediate { UnsignedValue: var t } && t == _barrier && t != 0;

    // the stored value is a constant: an immediate, a register last set to one, or a register loaded from a frame slot written
    // exactly once in the method, with such a constant
    private static long? ConstantPiece(ISILControlFlowGraph graph, Block block, Instruction store)
    {
        long? Constant(Block b, int at, IOperand value, int depth)
        {
            if (value is Immediate immediate) return immediate.Value;
            if (depth > 2 || value is not Register { Name: var name }) return null;
            for (var n = at - 1; n >= 0; n--)
            {
                var i = b.Instructions[n];
                if (i.IsCall) return null;
                if (i.Destination is not Register { Name: var w } || w != name) continue;
                if (i is { OpCode: OpCode.Move, Operands: [_, Immediate set] }) return set.Value;
                if (i is not { OpCode: OpCode.Move, Operands: [_, Register slot] } || !slot.Name.StartsWith("stack_", StringComparison.Ordinal)
                    || i.NativeReadSize != store.NativeWriteSize) return null;
                if (!Offset(slot, out var so)) return null;
                var width = store.NativeWriteSize;
                // every write of the bytes [so, so + width): the ones of exactly this slot and width give the value (one write -
                // followed through - or the same immediate every time); narrower ones (this slot or ones inside it) must all be
                // zero, and then only a zero value is known
                var all = graph.Blocks.SelectMany(x => x.Instructions.Select(y => (x, y)))
                    .Where(p => p.y.Destination is Register dr && Offset(dr, out var dk) && dk < so + width && so < dk + System.Math.Max(1, p.y.NativeWriteSize)).ToList();
                var full = all.Where(p => ((Register)p.y.Destination!).Name == slot.Name && p.y.NativeWriteSize == width).ToList();
                var partial = all.Except(full).ToList();
                if (full.Count == 0 || partial.Any(p => p.y.Operands[1] is not Immediate { Value: 0 }
                        || !Offset((Register)p.y.Destination!, out var pk) || pk < so || pk + p.y.NativeWriteSize > so + width)) return null;
                long? whole = full.Count == 1 ? Constant(full[0].x, full[0].x.Instructions.IndexOf(full[0].y), full[0].y.Operands[1], depth + 1)
                    : full.All(p => p.y.Operands[1] is Immediate) && full.Select(p => ((Immediate)p.y.Operands[1]).Value).Distinct().Count() == 1
                        ? ((Immediate)full[0].y.Operands[1]).Value : null;
                return partial.Count > 0 && whole != 0 ? null : whole;
            }
            return null;
        }
        return Constant(block, block.Instructions.IndexOf(store), store.Operands[1], 0);
    }

    // every write of the slot stores an immediate or a register last set by something other than a load (a new array, a call's
    // result, arithmetic): the slot holds values made here
    private static bool PrimarySlot(ISILControlFlowGraph graph, string slot)
    {
        foreach (var b in graph.Blocks)
        for (var n = 0; n < b.Instructions.Count; n++)
        {
            var w = b.Instructions[n];
            if (w.Destination is not Register { Name: var dn } || dn != slot) continue;
            if (w.Operands[1] is Immediate) continue;
            if (w.Operands[1] is not Register { Name: var vn }) return false;
            for (var k = n - 1; k >= 0; k--)
            {
                var d = b.Instructions[k];
                if (d.Destination is not Register { Name: var dd } || dd != vn) { if (d.IsCall && vn is "X0" or "X1") break; continue; }
                if (d.OpCode == OpCode.Move && d.Operands.Count == 2 && (d.Operands[1] is MemoryOperand
                        || d.Operands[1] is Register loadedFrom && loadedFrom.Name.StartsWith("stack_", StringComparison.Ordinal))) return false;
                break;
            }
        }
        return true;
    }

    // the register's last write before `at` in `block` is a load through a non-frame base ([x21, #0x18])
    private static bool HeapLoadOf(Block block, int at, string name)
    {
        for (var n = at - 1; n >= 0; n--)
        {
            var i = block.Instructions[n];
            if (i.IsCall) return false;
            if (i.Destination is Register { Name: var w } && w == name)
                // (a frame region already modelled as one struct - [stack_R + k] from the memcpy pass - is such a copy too)
                return i is { OpCode: OpCode.Move, Operands: [_, MemoryOperand] };
        }
        return false;
    }

    // the load that last wrote register `name` before position `at` in `block`, when nothing else wrote it between
    private static Instruction? LoadOf(Block block, int at, string name)
    {
        for (var n = at - 1; n >= 0; n--)
        {
            var i = block.Instructions[n];
            if (i.IsCall) return null;
            if (i.Destination is Register { Name: var w } && w == name)
                return i is { OpCode: OpCode.Move, Operands: [_, Register { Name: var src }] } && src.StartsWith("stack_", StringComparison.Ordinal) ? i : null;
        }
        return null;
    }

    private static Instruction? Last(Block block, int index, string name)
    {
        for (var k = index - 1; k >= 0; k--)
        {
            var i = block.Instructions[k];
            if (i.IsCall) return null;
            if (i.Destination is Register { Name: var n } && n == name) return i;
        }
        return null;
    }

    private static string SlotName(int offset) => offset < 0 ? "stack_-" + (-offset).ToString("X") : "stack_" + offset.ToString("X");

    private static bool Offset(Register register, out int offset)
    {
        offset = 0;
        if (!register.Name.StartsWith("stack_", StringComparison.Ordinal)) return false;
        var value = register.Name.Substring(6); var negative = value.StartsWith("-", StringComparison.Ordinal);
        if (negative) value = value.Substring(1);
        if (!int.TryParse(value, NumberStyles.AllowHexSpecifier, CultureInfo.InvariantCulture, out var magnitude) || magnitude < 0) return false;
        offset = negative ? -magnitude : magnitude; return true;
    }
}
