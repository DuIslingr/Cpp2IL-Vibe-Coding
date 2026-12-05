using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork, gap-memory r9) Stack slots are SSA names keyed by their start offset only: a load of [sp+O] of W bytes sees the
// last write of the SAME name, whatever width it had - writes of other widths into its bytes are invisible to it. clang builds a
// struct in a stack local with field-sized stores and copies it out in 8-byte pieces (RELARIVE_POKE_OPTION.Factory: `stp xzr`
// zeroes [sp+8..0x18), `stp s0, s1, [sp+0xc]` / `str s2, [sp+0x14]` write offset.xyz, `ldp x9, x8, [sp]` + `ldp x9, x8,
// [sp+0x10]` copy it to the return buffer). The 8-byte read of [sp+8] then saw the zero of `stp xzr` (m_offset.x = 0 instead of
// the call's x) and the read of [sp+0x10] saw only y (z lost).
// Per load whose bytes may have been written by stores of another start offset, a byte-level reaching-store analysis over the
// CFG decides: every byte from constant stores agreeing on every path -> the load is that constant; an 8-byte load whose two
// 4-byte halves are each either constant or written only by 4-byte stores of exactly that half, and whose register is consumed
// by one 8-byte store to memory (the copy) and is dead after it -> two 4-byte copies. Anything else is left as it was (later
// passes refuse or prove it as before): undefined bytes on some path, stores of unknown width, addresses taken in the region.
public static class MixedWidthStackLoadRecovery
{
    private readonly record struct Store(Instruction Instruction, int Offset, int Width);

    public static int Run(MethodAnalysisContext method)
    {
        var graph = method.ControlFlowGraph;
        if (graph == null) return 0;
        var barrier = method.AppContext.GetOrCreateKeyFunctionAddresses().il2cpp_codegen_write_barrier;
        var failed = new HashSet<Instruction>();
        // (merge round 242) gap-battlelogic's constant-store tiling first, then gap-memory's copy regions (both were "first in Run")
        var changed = SplitConstantStores(graph);
        changed += AddressCopyRegions(method, graph);
        // one rewrite at a time (a split copy into a stack slot is a new mixed-width store a later load may need)
        for (var round = 0; round < 64 && RunOnce(method, graph, barrier, failed); round++) changed++;
        return changed;
    }

    // (gap-memory r25) a memcpy / memmove into a frame region followed by narrower stores into it and loads that read both
    // (BtlTowerWork.Start: memmove(&buf, &class_data[mode], 64), `strb #1, [buf+1]`, `str x0, [buf+8]`, `&buf+0x20` handed to
    // LotTrainer as a ref, then `ldp x9, x8, [buf]` ... copying the 64 bytes back out): the per-load rule below reads such a load
    // through the region's address (the copy may be its latest writer) and loses the strb; the store and the ref argument stay
    // separate slot locals SSA never connects to the memory reads. Here the region becomes memory as a whole from the copy on:
    // every slot access the copy dominates reads / writes [&region + k], an address inside it is &region + k. Only where needed
    // (a load that a later store into the region overlaps without being exactly it, or an address taken inside the region after
    // the copy beside loads of it) and only when every access the copy can reach is one it dominates, of a known width inside the region.
    private static int AddressCopyRegions(MethodAnalysisContext method, ISILControlFlowGraph graph)
    {
        var count = 0;
        DominatorInfo? dominators = null;
        var serial = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        foreach (var copyBlock in graph.Blocks.ToArray())
            for (var copyIndex = 0; copyIndex < copyBlock.Instructions.Count; copyIndex++)
            {
                var (start, size) = CopyIntoSlot(copyBlock, copyIndex);
                if (size <= 16) continue;
                var copy = copyBlock.Instructions[copyIndex];
                // blocks the copy reaches (through its successors; its own block after it counts separately)
                var reached = new HashSet<Block>();
                var work = new Stack<Block>(copyBlock.Successors);
                while (work.Count > 0) { var b = work.Pop(); if (reached.Add(b)) foreach (var s in b.Successors) work.Push(s); }
                dominators ??= new DominatorInfo(graph);
                var accesses = new List<(Block Block, Instruction Instruction, int Operand, int Offset, int Width, bool Store, bool Address)>();
                var ok = true;
                foreach (var block in graph.Blocks)
                {
                    for (var index = 0; index < block.Instructions.Count && ok; index++)
                    {
                        var instruction = block.Instructions[index];
                        if (ReferenceEquals(instruction, copy)) continue;
                        // (gap-verify r10) the argument-aggregate model's whole moves of the region's start slot - the copy's own value
                        // written into it right after the copy, the whole value read out for a by-value argument: the start slot IS
                        // the region's storage (&slot is the address the memory accesses go through), so they stay as they are
                        if (instruction is { OpCode: OpCode.Move, NativeWriteSize: 0, NativeReadSize: 0, Operands: [Register wholeTo, Register wholeFrom] }
                            && (Offset(wholeTo, out var wholeAt) && wholeAt == start && NextAfterCopy(copyBlock, copyIndex, block, index, start, size)
                                || Offset(wholeFrom, out var wholeRead) && wholeRead == start && !(Offset(wholeTo, out var into) && into >= start && into < start + size))) continue;
                        var after = ReferenceEquals(block, copyBlock) ? index > copyIndex : dominators.Dominates(copyBlock, block);
                        var reachable = ReferenceEquals(block, copyBlock) ? index > copyIndex || reached.Contains(block) : reached.Contains(block);
                        for (var o = 0; o < instruction.Operands.Count && ok; o++)
                        {
                            var operand = instruction.Operands[o];
                            int k, width; bool store = false, address = false;
                            if (operand is Register r && Offset(r, out k) && k >= start && k < start + size)
                            {
                                store = o == 0 && instruction.Destination is Register;
                                width = store ? instruction.NativeWriteSize : instruction.NativeReadSize;
                            }
                            else if (operand is AddressOf { Target: Register t } && Offset(t, out k) && k >= start && k < start + size)
                            { address = true; width = 0; }
                            else if (operand is MemoryOperand { Base: AddressOf { Target: Register mt } } && Offset(mt, out var mk) && mk >= start && mk < start + size)
                            { if (reachable) ok = false; continue; }
                            else continue;
                            if (!reachable) continue;
                            if (!after || !address && (width is not (1 or 2 or 4 or 8 or 16) || k + width > start + size
                                    || instruction.OpCode != OpCode.Move || instruction.Operands.Count != 2)
                                || address && instruction is not { OpCode: OpCode.Move, Operands: [Register, AddressOf] })
                            { ok = false; break; }
                            accesses.Add((block, instruction, o, k, width, store, address));
                        }
                    }
                    if (!ok) break;
                }
                if (!ok || accesses.Count == 0) continue;
                // needed: a load some store overlaps without being exactly it, or an inner address beside loads of the region (a
                // callee writing a field the loads then read: LotTrainer's `ref classData.trainer_random`); an inner address with no
                // load is a later pass's (UgFieldManager.IsHaveSecretBase lost its body when that alone triggered)
                var stores = accesses.Where(a => a.Store).ToList();
                var needed = accesses.Any(a => a.Address && a.Offset != start) && accesses.Any(a => !a.Store && !a.Address)
                    || accesses.Any(l => !l.Store && !l.Address && stores.Any(s => s.Offset < l.Offset + l.Width && l.Offset < s.Offset + s.Width
                        && !(s.Offset == l.Offset && s.Width == l.Width)))
                    // (gap-verify r10) or a store into the region's inner bytes that no load of the region reads, beside the region's
                    // own address taken after the copy (a callee or a later libc copy reads the struct whole through it): as a slot
                    // local nothing reads it, the store was dead and went (SoftwareKeyboard.OpenInternal: memcpy(&arg,
                    // &_showKeyboardArg, 184), the Param fields stored into arg.keyboardConfig, then &arg to the setters and to the
                    // memcpy building ShowKeyboard's argument - every one of those stores lost)
                    || accesses.Any(a => a.Address && a.Offset == start)
                    && stores.Any(st => st.Offset != start && !accesses.Any(l => !l.Store && !l.Address && l.Offset < st.Offset + st.Width && st.Offset < l.Offset + l.Width));
                if (Environment.GetEnvironmentVariable("CPP2IL_TRACE_MIXEDWIDTH") == "1")
                    Console.Error.WriteLine($"MIXEDWIDTH copy region {method.FullName} {start}+{size}: {accesses.Count} accesses, needed {needed}");
                if (!needed) continue;
                foreach (var (block, instruction, operand, k, _, _, address) in accesses)
                {
                    var name = new Register(null, "copy_region_address_" + serial.ToString(CultureInfo.InvariantCulture));
                    var at = block.Instructions.IndexOf(instruction);
                    block.Instructions.Insert(at, new Instruction(serial++, OpCode.Move, name, new AddressOf(new Register(null, SlotName(start))))
                        { NativeAddress = instruction.NativeAddress });
                    if (address)
                    {
                        instruction.OpCode = OpCode.Add;
                        instruction.SetOperands(instruction.Operands[0], name, new Immediate(k - start));
                        continue;
                    }
                    instruction.SetOperand(operand, new MemoryOperand(name, null, k - start, 0));
                }
                count++;
            }
        return count;
    }

    private static bool RunOnce(MethodAnalysisContext method, ISILControlFlowGraph graph, ulong barrier, HashSet<Instruction> failed)
    {
        // every stack store with its byte range; writes the model cannot size poison the bytes around them; slot addresses that
        // escape anywhere but into the GC write barrier (which only marks) poison everything above them
        var stores = new List<Store>();
        // writes the model cannot size: [Start, End). (gap-misc) a call writing a frame slot is a struct returned into its hidden
        // buffer - all of the buffer's bytes, not 16 (Ranking2InfoInt.ExchangePtrToStruct: the 40-byte result's fields at +16..
        // read back saw the zero of the local's initialization once no other escape covered them)
        var unknown = new List<(int Start, int End)>();
        // (gap-misc) an escape is the bytes a callee may write through the address: everything above it, or only the receiver's
        // bytes from its call on (Site: the call - loads no path from that call reaches are not affected)
        var escaped = new List<(int Start, int End, Block? Site, int SiteIndex)>();
        foreach (var block in graph.Blocks)
            for (var index = 0; index < block.Instructions.Count; index++)
            {
                var instruction = block.Instructions[index];
                foreach (var operand in instruction.Operands)
                    if (operand is AddressOf { Target: Register target } && Offset(target, out var taken)
                        && (instruction is not { OpCode: OpCode.Move, Operands: [Register address, AddressOf] }
                            || !Harmless(block, index + 1, address.Name, barrier, [], 0)))
                        escaped.Add(instruction is { OpCode: OpCode.Move, Operands: [Register receiver, AddressOf] }
                            && (ReceiverExtent(method, block, index + 1, receiver.Name) ?? ResultBufferExtent(method, block, index + 1, receiver.Name)
                                ?? RefArgumentExtent(method, block, index + 1, receiver.Name)) is var (extent, site)
                            ? (taken, taken + extent, block, site) : (taken, int.MaxValue, null, 0));
                    else if (operand is MemoryOperand { Base: AddressOf { Target: Register mt } } && Offset(mt, out var mtaken)) escaped.Add((mtaken, int.MaxValue, null, 0));
                if (CopyIntoSlot(block, index) is var (copyStart, copySize) && copySize > 0)
                    stores.Add(new Store(instruction, copyStart, copySize));
                if (instruction.Destination is not Register destination || !Offset(destination, out var offset)) continue;
                if (instruction.OpCode == OpCode.Move && instruction.NativeWriteSize is 1 or 2 or 4 or 8 or 16)
                    stores.Add(new Store(instruction, offset, instruction.NativeWriteSize));
                else unknown.Add((offset, instruction.IsCall
                    ? instruction.NativeReturnStorageSize > 16 ? offset + instruction.NativeReturnStorageSize : int.MaxValue
                    // (gap-misc) a whole value moved from another slot (WholeStackValueCopyRecovery's `stack_-50 = stack_-70` of a
                    // returned struct): the size of what that slot holds - a hidden-buffer return's - else every byte above
                    : instruction is { OpCode: OpCode.Move, Operands: [_, Register source] } && Offset(source, out _)
                        ? WholeSlotSize(graph, source) is { } wholeSize ? offset + wholeSize : int.MaxValue
                    : offset + 16));
            }
        if (stores.Count == 0) return false;
        var reach = new Dictionary<Block, HashSet<Block>>();

        var serial = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        foreach (var block in graph.Blocks.ToArray())
            for (var index = 0; index < block.Instructions.Count; index++)
            {
                var load = block.Instructions[index];
                if (load is not { OpCode: OpCode.Move, Operands: [Register target, Register slot] } || Offset(target, out _)
                    || !Offset(slot, out var start) || load.NativeReadSize is not (1 or 2 or 4 or 8) || failed.Contains(load)) continue;
                var width = load.NativeReadSize;
                // (gap-memory r10) a memcpy / memmove wrote these bytes through the slot's address (BtlTowerWork.Start: the
                // class_data element copied into a stack local, then its fields written back): SSA never saw that write and would
                // hand the load the stale zero of the local's initialization. Where the copy may be the latest writer of a byte,
                // the load reads memory through the slot's address instead (a field of the local where that is proven later,
                // else no body)
                if (stores.FirstOrDefault(s => s.Instruction.IsCall && s.Offset <= start && s.Offset + s.Width >= start + width) is { Instruction: not null } copyStore
                    && !failed.Contains(load))
                {
                    failed.Add(load);
                    if (ReachingStores(graph, block, index, start, width, stores) is { } copyReach
                        && !copyReach.Any(r => r.Any(x => x.Instruction.IsCall))) { }
                    else
                    {
                        var addressName = "copy_slot_address_" + serial.ToString(CultureInfo.InvariantCulture);
                        var address = new Register(null, addressName);
                        block.Instructions.Insert(index, new Instruction(serial++, OpCode.Move, address,
                            new AddressOf(new Register(null, SlotName(copyStore.Offset)))) { NativeAddress = load.NativeAddress });
                        load.SetOperands(target, new MemoryOperand(address, null, start - copyStore.Offset, 0));
                        return true;
                    }
                }
                // (gap-memory r10, from gap-calls r13) a narrow zero-extending load of a slot a wider store wrote at the same offset
                // (`stp x2, x3, [sp]` then `ldrb w8, [sp, #8]`): SSA hands it the whole 8-byte register - truncate it
                if (width < 8 && !stores.Any(s => s.Offset != start && s.Offset < start + width && s.Offset + s.Width > start)
                    && stores.Any(s => s.Offset == start && s.Width > width))
                {
                    failed.Add(load);
                    if (unknown.Any(u => u.Start < start + width && start < u.End) || escaped.Any(a => a.Start < start + width && start < a.End && Precedes(a.Site, a.SiteIndex, block, index, reach))) continue;
                    if (ReachingStores(graph, block, index, start, width, stores) is not { } narrowReach
                        || !narrowReach.SelectMany(r => r).Any(r => r.Width > width)
                        || !ZeroExtendingLoad(method, load)) continue;
                    if (Constant(narrowReach, start, 0, width, out var narrowConstant))
                    {
                        load.SetOperands(target, new Immediate((long)narrowConstant));
                        load.NativeReadSize = 0;
                        return true;
                    }
                    var mask = (1L << (8 * width)) - 1;
                    block.Instructions.Insert(index + 1, new Instruction(serial++, OpCode.And, target, target, new Immediate(mask))
                        { NativeAddress = load.NativeAddress, NativeLogicalSize = width == 4 ? 4 : 8 });
                    return true;
                }
                // only loads some store of another start offset reaches into
                // (gap-memory r23) or a NARROWER store at the same start (ContestDataModel.CreateNPCBallInfo: `stp xzr, xzr, [sp, #8]`,
                // `strb w8, [sp, #8]` of an int, then `ldr x8, [sp, #8]`: SSA hands the 8-byte load the whole int register - the
                // native bytes 1..7 are still the zeros)
                if (!stores.Any(s => s.Offset != start && s.Offset < start + width && s.Offset + s.Width > start)
                    && !stores.Any(s => s.Offset == start && s.Width < width && !s.Instruction.IsCall)) continue;
                failed.Add(load);
                var trace = Environment.GetEnvironmentVariable("CPP2IL_TRACE_MIXEDWIDTH") == "1";
                if (unknown.Any(u => u.Start < start + width && start < u.End) || escaped.Any(a => a.Start < start + width && start < a.End && Precedes(a.Site, a.SiteIndex, block, index, reach)))
                {
                    if (trace) Console.Error.WriteLine($"MIXEDWIDTH {method.FullName} {load}: unknown [{string.Join(",", unknown.Where(u => u.Start < start + width && start < u.End).Select(u => u.Start + ".." + u.End))}] escaped [{string.Join(",", escaped.Where(a => a.Start < start + width && start < a.End && Precedes(a.Site, a.SiteIndex, block, index, reach)).Select(a => a.Start + ".." + a.End))}]");
                    continue;
                }
                var reaching = ReachingStores(graph, block, index, start, width, stores);
                if (reaching == null) { if (trace) Console.Error.WriteLine($"MIXEDWIDTH {method.FullName} {load}: no reaching"); continue; }
                if (trace) Console.Error.WriteLine($"MIXEDWIDTH {method.FullName} {load}: reaching {string.Join(" | ", reaching.Select(r => string.Join(";", r.Select(x => x.Instruction.Index + "@" + x.Offset + "/" + x.Width))))}");
                if (Constant(reaching, start, 0, width, out var whole))
                {
                    load.SetOperands(target, new Immediate(width == 8 ? (long)whole : (long)(uint)whole));
                    load.NativeReadSize = 0;
                    return true;
                }
                if (width == 8 && SplitCopy(graph, block, index, target, start, reaching, ref serial)) return true;
                if (Composed(method, block, index, target, start, width, reaching, failed, ref serial)) return true;
            }
        return false;
    }

    // (gap-battlelogic r2) A constant store wider than the slots the rest of the method uses in its bytes: `str xzr, [sp, #0x28]`
    // zeroing two 4-byte counters at +0x28 / +0x2c that are then read, stepped and stored back 4 bytes at a time
    // (ServerCommandPutter.WazaDamagePlural's goodCount / badCount). SSA names slots by start offset, so the counter at +0x2c
    // never saw its zero: its loop phi took an undefined entry value (an unassigned IL local after the loop). When every other
    // access of the store's bytes is a plain 1/2/4/8-byte Move of one slot, those accesses tile the bytes without overlapping
    // each other, at least one starts inside the store (not at its start), and no slot address at or below the store's end is
    // taken anywhere (a callee could write the bytes): the store becomes one constant store per tile - each tile's own bytes of
    // the constant, byte for byte what the native store wrote.
    private static int SplitConstantStores(ISILControlFlowGraph graph)
    {
        var accesses = new Dictionary<int, List<(Instruction Instruction, int Width)>>();
        var lowestTaken = int.MaxValue;
        var poisoned = new HashSet<int>();
        foreach (var instruction in graph.Instructions)
        {
            for (var o = 0; o < instruction.Operands.Count; o++)
            {
                var operand = instruction.Operands[o];
                if (operand is AddressOf { Target: Register taken } && Offset(taken, out var takenAt)) lowestTaken = Math.Min(lowestTaken, takenAt);
                else if (operand is MemoryOperand { Base: AddressOf { Target: Register mt } } && Offset(mt, out var mtAt)) lowestTaken = Math.Min(lowestTaken, mtAt);
                if (operand is not Register slot || !Offset(slot, out var at)) continue;
                // a plain store into the slot (from a constant or a register that is no slot) or a plain load out of it
                int width;
                if (instruction is { OpCode: OpCode.Move, Operands: [_, var source] } && o == 0 && !(source is Register rs && Offset(rs, out _)))
                    width = instruction.NativeWriteSize;
                else if (instruction is { OpCode: OpCode.Move, Operands: [Register t, _] } && o == 1 && !Offset(t, out _))
                    width = instruction.NativeReadSize;
                else { poisoned.Add(at); continue; }
                if (width is not (1 or 2 or 4 or 8)) { poisoned.Add(at); continue; }
                if (!accesses.TryGetValue(at, out var list)) accesses[at] = list = [];
                list.Add((instruction, width));
            }
            if (instruction.IsCall && instruction.Destination is Register callSlot && Offset(callSlot, out var callAt)) poisoned.Add(callAt);
        }
        var changed = 0;
        var serial = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        foreach (var block in graph.Blocks)
            for (var index = 0; index < block.Instructions.Count; index++)
            {
                var store = block.Instructions[index];
                if (store is not { OpCode: OpCode.Move, Operands: [Register slot, Immediate constant], NativeWriteSize: 8 } || !Offset(slot, out var start)) continue;
                var end = start + 8;
                if (lowestTaken < end) continue;
                // every other access touching [start, end): its range, all inside, no overlap except identical ranges
                var tiles = new SortedDictionary<int, int>();
                var ok = true;
                foreach (var (at, list) in accesses)
                foreach (var (other, width) in list)
                {
                    if (ReferenceEquals(other, store) || at + width <= start || at >= end) continue;
                    if (poisoned.Contains(at) || at < start || at + width > end) { ok = false; break; }
                    if (tiles.TryGetValue(at, out var known) && known != width) { ok = false; break; }
                    tiles[at] = width;
                }
                foreach (var p in poisoned) if (p > start - 16 && p < end) ok = false;
                if (!ok || tiles.Count < 2 || !tiles.Keys.Any(k => k > start)) continue;
                var previousEnd = start;
                foreach (var (at, width) in tiles)
                {
                    if (at < previousEnd) { ok = false; break; }
                    previousEnd = at + width;
                }
                if (!ok) continue;
                // the tiles' gaps (bytes nothing else touches) are dropped: only bytes some access reads matter
                var pieces = new List<Instruction>();
                foreach (var (at, width) in tiles)
                {
                    var shift = at - start;
                    var bits = constant.UnsignedValue >> (8 * shift);
                    if (width < 8) bits &= (1UL << (8 * width)) - 1;
                    pieces.Add(new Instruction(serial++, OpCode.Move, new Register(null, SlotName(at)), new Immediate(unchecked((long)bits)))
                        { NativeAddress = store.NativeAddress, NativeWriteSize = width });
                }
                block.Instructions.RemoveAt(index);
                block.Instructions.InsertRange(index, pieces);
                foreach (var branch in graph.Instructions)
                for (var s = 0; s < branch.Operands.Count; s++)
                    if (ReferenceEquals(branch.Operands[s], store)) branch.SetOperand(s, pieces[0]);
                index += pieces.Count - 1;
                changed++;
            }
        return changed;
    }

    // (gap-calls r15) every byte of the load from ONE store on every path, the bytes of each store a run: the load is those stores'
    // slots read whole, each shifted down to the run, masked to it and shifted up to its place, or'ed (UgFieldManager.CheckDigPoint
    // b__2: tonarihoriList[0] copied out as `str x9, [sp+0x10]; str w8, [sp+0x18]` (12-byte ValueTuple<int, Vector2Int>), Item2
    // read back as `ldur x0, [sp+0x14]` for DigPos.op_Implicit(Vector2Int) - the read of stack_14 named no store and was never
    // assigned: (0, 0) sent). Bit for bit the native load; a struct wanted there unpacks the integer (PackedStructArgumentRecovery)
    private static bool Composed(MethodAnalysisContext method, Block block, int index, Register target, int start, int width, HashSet<Store>[] reaching, HashSet<Instruction> failed, ref int serial)
    {
        if (reaching.Any(r => r.Count != 1)) return false;
        var runs = new List<(Store Store, int From, int Count)>();
        for (var b = 0; b < width; b++)
        {
            var store = reaching[b].First();
            if (runs.Count > 0 && runs[^1].Store.Equals(store) && runs[^1].From + runs[^1].Count == b) runs[^1] = (store, runs[^1].From, runs[^1].Count + 1);
            // (gap-memory r22) a constant store may show through in several runs (the zero of `stp xzr` around byte stores of a struct
            // built on the frame: BattleViewSystem.GetBallInfo's ballId at +0, isStrangeBall at +2) - its bits are the same in each
            else if (runs.Any(r => r.Store.Equals(store)) && store.Instruction.Operands is not [_, Immediate]) return false;
            else runs.Add((store, b, 1));
        }
        // one store at the load's own start covering it: the plain read already names it
        if (runs is [{ Store.Offset: var only }] && only == start) return false;
        if (FromHeapCopy(block, index, target, start, width, runs, ref serial)) return true;
        var address = block.Instructions[index].NativeAddress;
        var next = serial;
        Register Next(string what) => new(null, "mixed_" + what + "_" + (next++).ToString(CultureInfo.InvariantCulture));
        var added = new List<Instruction>();
        IOperand? accumulated = null;
        foreach (var (store, from, count) in runs)
        {
            var shift = start + from - store.Offset;   // bytes below the run inside the store
            IOperand part;
            if (store.Instruction.Operands is [_, Immediate immediate])
            {
                var bits = shift >= 8 ? 0UL : immediate.UnsignedValue >> (8 * shift);
                if (count < 8) bits &= (1UL << (8 * count)) - 1;
                if (bits == 0) continue;
                part = new Immediate(unchecked((long)(from >= 8 ? 0 : bits << (8 * from))));
            }
            else
            {
                IOperand value = Next("read");
                // (gap-e2e) the store's own slot read whole: the bytes other stores overlap are masked off below - composing this
                // read again nested the same expression once per round (64 rounds, ContestWork.ResetContestData)
                var whole = new Instruction(next++, OpCode.Move, value, new Register(null, SlotName(store.Offset))) { NativeReadSize = store.Width, NativeAddress = address };
                failed.Add(whole);
                added.Add(whole);
                if (shift > 0)
                {
                    var down = Next("down");
                    added.Add(new Instruction(next++, OpCode.ShiftRightUnsigned, down, value, new Immediate(8 * shift)) { NativeAddress = address });
                    value = down;
                }
                // (gap-memory r23) a byte / halfword store leaves only its own bytes of the W register it stored
                // (strb w8 of an int), so its slot read is masked to the run even when the run is the whole store
                if (shift + count < store.Width || store.Width < 4 && shift == 0 && count == store.Width && store.Instruction.Operands is [_, not Immediate])
                {
                    var masked = Next("mask");
                    added.Add(new Instruction(next++, OpCode.And, masked, value, new Immediate(unchecked((long)((1UL << (8 * count)) - 1)))) { NativeAddress = address });
                    value = masked;
                }
                // (gap-memory r23) a run of at most 4 bytes moved to byte 4 or above: zero-extended to 64 bits first, or the IL's
                // 32-bit shl by >= 32 (its type comes from the 32-bit read) loses it (NexInitParam.GetNexInitParam: autoLogin /
                // autoLogout bytes at +4 / +5 above the 4-byte dispatchFlag)
                // ... and in an 8-byte load every run of at most 4 bytes, zero-extended (a 4-byte run at byte 0 read as an int32 was
                // sign-extended by the IL's or with the upper runs: a negative dispatchFlag set autoLogin / autoLogout)
                // (never a SIMD register's run - a float - which only a later field split may take: a numeric conv.u8 would change it)
                if (width == 8 && count <= 4 && store.Instruction.Operands is [_, not Register { Name: ['V', ..] }])
                {
                    var wide = Next("wide");
                    added.Add(new Instruction(next++, OpCode.NumericConvert, wide, method.AppContext.SystemTypes.SystemUInt64Type,
                        method.AppContext.SystemTypes.SystemUInt32Type, value) { NativeAddress = address });
                    value = wide;
                }
                if (from > 0)
                {
                    var up = Next("up");
                    added.Add(new Instruction(next++, OpCode.ShiftLeft, up, value, new Immediate(8 * from)) { NativeAddress = address });
                    value = up;
                }
                part = value;
            }
            if (accumulated == null) { accumulated = part; continue; }
            var combined = Next("or");
            added.Add(new Instruction(next++, OpCode.Or, combined, accumulated, part) { NativeAddress = address });
            accumulated = combined;
        }
        serial = next;
        accumulated ??= new Immediate(0);
        var load = block.Instructions[index];
        block.Instructions.InsertRange(index, added);
        load.SetOperands(target, accumulated);
        load.NativeReadSize = 0;
        return true;
    }

    // (gap-misc) the address in `name` (X0) from `from` on is only the receiver of the next call, a direct call of an instance method
    // of a non-generic value type T (a struct method called on a frame local: Nullable<T>.get_Value, Vector3's constructor): the
    // callee reaches [address, address + sizeof(T)) through it and nothing else - managed code writes inside its receiver. X0 dies
    // at that call (caller-saved). Null: any other use, an unknown callee, or candidates that disagree.
    // (gap-memory r22) the address in `name` from `from` on is only a `ref` / `out` argument of the next call, a direct call whose every
    // callee takes a ref to T there: the callee writes sizeof(T) bytes through it (a reference: 8) - BattleViewSystem.GetBallInfo's
    // `ref sealData` (an AffixSealData[]) at sp+0 handed to GetBallDecoSeals left the struct built at sp+8 out of the analysis
    private static (int Size, int Site)? RefArgumentExtent(MethodAnalysisContext method, Block block, int from, string name)
    {
        if (name.Length < 2 || name[0] != 'X' || !int.TryParse(name.AsSpan(1), out var number) || number > 7) return null;
        for (var i = from; i < block.Instructions.Count; i++)
        {
            var instruction = block.Instructions[i];
            if (instruction.IsCall)
            {
                var first = instruction.OpCode == OpCode.Call ? 2 : 1;
                if (instruction.Operands.Count(o => o is Register { Name: var used } && used == name) != 1
                    || instruction.Operands.Take(first).Any(o => o is Register { Name: var early } && early == name)
                    || instruction.Operands[0] is not Immediate target
                    || !method.AppContext.MethodsByAddress.TryGetValue(target.UnsignedValue, out var callees) || callees.Count == 0) return null;
                int? size = null;
                foreach (var callee in callees)
                {
                    var ordinal = number - (callee.IsStatic ? 0 : 1);
                    if (ordinal < 0 || ordinal >= callee.Parameters.Count
                        || callee.Parameters[ordinal].ParameterType is not ByRefTypeAnalysisContext { ElementType: { } referent }
                        || referent.HasAnyGenericParameters() || referent is GenericInstanceTypeAnalysisContext { IsValueType: true }) return null;
                    var n = referent.IsValueType ? (int)TypeSizes.UnboxedSize(referent.IsEnumType ? referent.EnumUnderlyingType ?? referent : referent, 8) : 8;
                    if (n <= 0 || size != null && size != n) return null;
                    size = n;
                }
                return size is { } known ? (known, i) : null;
            }
            if (Reads(instruction, name) || Writes(instruction, name)) return null;
            if (instruction.OpCode is OpCode.Return or OpCode.IndirectJump or OpCode.IndirectCall) return null;
        }
        return null;
    }

    private static (int Size, int Site)? ReceiverExtent(MethodAnalysisContext method, Block block, int from, string name)
    {
        if (name != "X0") return null;
        for (var i = from; i < block.Instructions.Count; i++)
        {
            var instruction = block.Instructions[i];
            if (instruction.IsCall)
            {
                var first = instruction.OpCode == OpCode.Call ? 2 : 1;
                if (instruction.Operands.Count <= first || instruction.Operands[first] is not Register { Name: "X0" }
                    || instruction.Operands.Skip(first + 1).Any(o => o is Register { Name: var other } && other == name)
                    || instruction.Operands[0] is not Immediate target
                    || !method.AppContext.MethodsByAddress.TryGetValue(target.UnsignedValue, out var callees) || callees.Count == 0)
                {
                    if (Environment.GetEnvironmentVariable("CPP2IL_TRACE_MIXEDWIDTH") == "1") Console.Error.WriteLine($"MIXEDWIDTH receiver {method.FullName} {instruction}: not a known receiver call");
                    return null;
                }
                int? size = null;
                foreach (var callee in callees)
                {
                    if (callee.IsStatic || callee.DeclaringType is not { IsValueType: true } owner || owner.IsEnumType
                        || owner.HasAnyGenericParameters()) return null;
                    // (a closed generic struct - Nullable<LOCATION_WORK>.get_Value - by its instantiated layout)
                    var n = owner is GenericInstanceTypeAnalysisContext ? (int)(ClosedGenericValueLayout.TryGet(owner, 8)?.Size ?? 0)
                        : (int)TypeSizes.UnboxedSize(owner, 8);
                    if (Environment.GetEnvironmentVariable("CPP2IL_TRACE_MIXEDWIDTH") == "1") Console.Error.WriteLine($"MIXEDWIDTH receiver {method.FullName} {instruction}: {callee.FullName} {owner.FullName} {n}");
                    if (n <= 0 || size != null && size != n) return null;
                    size = n;
                }
                return size is { } known ? (known, i) : null;
            }
            if (Reads(instruction, name) || Writes(instruction, name)) return null;
            if (instruction.OpCode is OpCode.Return or OpCode.IndirectJump or OpCode.IndirectCall) return null;
        }
        return null;
    }

    // (gap-misc) the address in X8 from `from` on is only the indirect result location of the next call (a struct returned through a
    // hidden buffer: Detail.ExchangePtrToStruct<Ranking2InfoInt> writes the 32 bytes at sp): it writes [address, address + size) there
    private static (int Size, int Site)? ResultBufferExtent(MethodAnalysisContext method, Block block, int from, string name)
    {
        if (name != "X8" || method.AppContext.InstructionSet.CallingConventionResolver is not Arm64CallingConventionResolver resolver) return null;
        for (var i = from; i < block.Instructions.Count; i++)
        {
            var instruction = block.Instructions[i];
            if (instruction.IsCall)
            {
                if (instruction.Operands.Skip(1).Any(o => Mentions(o, name))) return null;
                var size = (long)instruction.NativeReturnStorageSize;
                if (size <= 0 && instruction.Operands[0] is Immediate target
                    && method.AppContext.MethodsByAddress.TryGetValue(target.UnsignedValue, out var callees) && callees.Count > 0
                    && callees.All(c => resolver.ReturnsViaHiddenBuffer(c)))
                {
                    var sizes = callees.Select(c => resolver.ReturnStorageSize(c)).Distinct().ToList();
                    if (sizes.Count == 1) size = sizes[0];
                }
                return size is > 0 and <= 4096 ? ((int)size, i) : null;
            }
            if (Reads(instruction, name) || Writes(instruction, name)) return null;
            if (instruction.OpCode is OpCode.Return or OpCode.IndirectJump or OpCode.IndirectCall) return null;
        }
        return null;
    }

    private static bool Mentions(IOperand operand, string name) => operand switch
    {
        Register r => r.Name == name,
        MemoryOperand m => m.Base is Register b && b.Name == name || m.Index is Register x && x.Name == name,
        _ => false,
    };

    // the size of the value a frame slot holds when it is a call's hidden return buffer (all such calls agree), else null
    private static int? WholeSlotSize(ISILControlFlowGraph graph, Register slot)
    {
        var sizes = graph.Instructions.Where(i => i.IsCall && i.Destination is Register d && d.Name == slot.Name)
            .Select(i => i.NativeReturnStorageSize).Distinct().ToList();
        return sizes is [> 0 and <= 4096 and var only] ? only : null;
    }

    // whether the escaping call (null: an unbounded escape, always) can run before the load at (block, index)
    private static bool Precedes(Block? site, int siteIndex, Block block, int index, Dictionary<Block, HashSet<Block>> reach)
    {
        if (site == null) return true;
        if (ReferenceEquals(site, block) && siteIndex < index) return true;
        if (!reach.TryGetValue(site, out var reached))
        {
            reached = new HashSet<Block>();
            var work = new Stack<Block>(site.Successors);
            while (work.Count > 0)
            {
                var next = work.Pop();
                if (!reached.Add(next)) continue;
                foreach (var successor in next.Successors) work.Push(successor);
            }
            reach[site] = reached;
        }
        return reached.Contains(block);
    }

    // the address in `name` from `from` on only reaches the GC write barrier's first argument (or copies of itself / offsets
    // from it that do the same) before it dies: a call clobbers X0-X17, a write kills it
    internal static bool Harmless(Block block, int from, string name, ulong barrier, HashSet<(Block, string)> seen, int depth)
    {
        if (depth > 8) return false;
        for (var i = from; i < block.Instructions.Count; i++)
        {
            var instruction = block.Instructions[i];
            if (instruction.IsCall)
            {
                var isBarrier = barrier != 0 && instruction.Operands.Count > 0 && instruction.Operands[0] is Immediate target
                    && target.UnsignedValue == barrier;
                // (a memcpy / memmove: the destination is modelled as a store of unknown bytes, a source is only read)
                var isCopy = instruction.Operands.Count > 0 && instruction.Operands[0] is Immediate copyTarget
                    && NativeStructCopyRecovery.CopyAddresses().Contains(copyTarget.UnsignedValue);
                var first = instruction.OpCode == OpCode.Call ? 2 : 1;
                for (var k = 1; k < instruction.Operands.Count; k++)
                    if (instruction.Operands[k] is Register r && r.Name == name && !(isBarrier && k == first)
                        && !(isCopy && (k == first && depth == 0 && name == "X0" || k == first + 1)) && k >= first) return false;
                // (gap-misc) X8 is the indirect result register: every call but the barrier / a libc copy may write through it
                if (name == "X8" && !isBarrier && !isCopy) return false;
                if (Clobbered(name)) return true;
                continue;
            }
            if (Reads(instruction, name))
            {
                if (instruction is { OpCode: OpCode.Move or OpCode.Add, Operands: [Register copy, Register, ..] }
                    && instruction.Operands.Skip(2).All(o => o is Immediate) && copy.Name != name
                    && Harmless(block, i + 1, copy.Name, barrier, seen, depth + 1)) { }
                else return false;
            }
            if (Writes(instruction, name)) return true;
            if (instruction.OpCode is OpCode.Return) return true;
            if (instruction.OpCode is OpCode.IndirectJump or OpCode.IndirectCall) return false;
        }
        foreach (var successor in block.Successors)
            if (seen.Add((successor, name)) && !Harmless(successor, 0, name, barrier, seen, depth)) return false;
        return true;
    }

    private static bool Clobbered(string name)
        => name.Length > 1 && name[0] == 'X' && int.TryParse(name.AsSpan(1), NumberStyles.None, CultureInfo.InvariantCulture, out var n) && n <= 17;

    // a memcpy / memmove call whose destination X0 is set in its block to &stack_P and whose size X2 to a constant: (P, size)
    // (gap-verify r10) whether (block, index) follows the copy with nothing between but instructions that are no call and read or write no
    // byte of the region (taking its address is neither) - in the copy's block, or on into its only successor when that block has no other predecessor
    private static bool NextAfterCopy(Block copyBlock, int copyIndex, Block block, int index, int start, int size)
    {
        var current = copyBlock; var at = copyIndex + 1;
        for (var hops = 0; hops < 4; hops++)
        {
            for (; at < current.Instructions.Count; at++)
            {
                if (ReferenceEquals(current, block) && at == index) return true;
                var between = current.Instructions[at];
                if (between.IsCall || between.Operands.Any(o => o is Register r && Offset(r, out var k) && k >= start && k < start + size)) return false;
            }
            if (current.Successors.Count != 1 || current.Successors[0].Predecessors.Count != 1) return false;
            current = current.Successors[0]; at = 0;
        }
        return false;
    }

    private static (int Start, int Size) CopyIntoSlot(Block block, int index)
    {
        var call = block.Instructions[index];
        if (!call.IsCall || call.Operands.Count == 0 || call.Operands[0] is not Immediate target
            || !NativeStructCopyRecovery.CopyAddresses().Contains(target.UnsignedValue)) return (0, 0);
        int? start = null; long size = 0; bool haveSize = false;
        for (var k = index - 1; k >= 0 && (start == null || !haveSize); k--)
        {
            var i = block.Instructions[k];
            if (i.IsCall) break;
            if (i.Destination is not Register { Name: var name }) continue;
            if (name == "X0" && start == null)
            {
                if (i is { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: Register slot }] } && Offset(slot, out var o)) start = o;
                else return (0, 0);
            }
            else if (name == "X2" && !haveSize)
            {
                if (i is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: > 0 and <= 4096 } n] }) { size = n.Value; haveSize = true; }
                else return (0, 0);
            }
        }
        return start is { } s && haveSize ? (s, (int)size) : (0, 0);
    }

    // the load's native instruction is a zero-extending single-register load (LDRB/LDRH/LDR W, unscaled or not; not LDRS*, not LDP)
    private static bool ZeroExtendingLoad(MethodAnalysisContext method, Instruction load)
    {
        var binary = method.AppContext.Binary;
        if (load.NativeAddress == 0 || !binary.TryMapVirtualAddressToRaw(load.NativeAddress, out var raw) || raw < 0 || raw + 4 > binary.RawLength)
            return false;
        var bytes = binary.GetRawBinaryContent().Slice((int)raw, 4);
        var word = (uint)(bytes[0] | bytes[1] << 8 | bytes[2] << 16 | bytes[3] << 24);
        // load/store register (immediate, unscaled, register offset): bits 29:27 = 111, bit 26 = 0 (general registers)
        if ((word >> 27 & 0x7) != 0x7 || (word >> 26 & 1) != 0) return false;
        var opc = word >> 22 & 0x3;
        return opc == 1;   // 01 = LDR (zero-extending); 1x = LDRS*; 00 = STR
    }

    // the stores reaching each byte of [start, start+width) at the load; null when a byte may be unwritten on some path
    private static HashSet<Store>[]? ReachingStores(ISILControlFlowGraph graph, Block loadBlock, int loadIndex, int start, int width,
        List<Store> stores)
    {
        var relevant = stores.Where(s => s.Offset < start + width && s.Offset + s.Width > start).ToList();
        var byInstruction = relevant.ToDictionary(s => s.Instruction);
        // forward dataflow: per block, the reaching stores of each byte at its end (null entry = not yet computed)
        var outState = new Dictionary<Block, HashSet<Store>?[]>();
        HashSet<Store>?[] Transfer(Block block, HashSet<Store>?[] state, int stop)
        {
            var bytes = state.Select(s => s == null ? null : new HashSet<Store>(s)).ToArray();
            for (var i = 0; i < stop; i++)
                if (byInstruction.TryGetValue(block.Instructions[i], out var store))
                    for (var b = Math.Max(store.Offset, start); b < Math.Min(store.Offset + store.Width, start + width); b++)
                        bytes[b - start] = [store];
            return bytes;
        }
        HashSet<Store>?[]? In(Block block)
        {
            var merged = new HashSet<Store>?[width];
            if (block.Predecessors.Count == 0) return merged;   // entry: unwritten (null)
            var first = true;
            foreach (var predecessor in block.Predecessors)
            {
                if (!outState.TryGetValue(predecessor, out var state)) continue;   // not reached yet: optimistic
                for (var b = 0; b < width; b++)
                    if (first) merged[b] = state[b] == null ? null : new HashSet<Store>(state[b]!);
                    else if (merged[b] == null || state[b] == null) merged[b] = null;
                    else merged[b]!.UnionWith(state[b]!);
                first = false;
            }
            return first ? null : merged;   // no predecessor reached yet
        }
        // unwritten is the bottom here (null absorbs): iterate until no out state changes
        var blocks = graph.Blocks.ToList();
        for (var round = 0; round < 64; round++)
        {
            var any = false;
            foreach (var block in blocks)
            {
                if (In(block) is not { } entry) continue;
                var result = Transfer(block, entry, block.Instructions.Count);
                if (outState.TryGetValue(block, out var old) && Same(old, result)) continue;
                outState[block] = result; any = true;
            }
            if (!any) break;
            if (round == 63) return null;
        }
        if (In(loadBlock) is not { } atEntry) return null;
        var atLoad = Transfer(loadBlock, atEntry, loadIndex);
        if (atLoad.Any(s => s == null || s.Count == 0)) return null;
        return atLoad!;
    }

    private static bool Same(HashSet<Store>?[] a, HashSet<Store>?[] b)
    {
        for (var i = 0; i < a.Length; i++)
            if (a[i] == null ? b[i] != null : b[i] == null || !a[i]!.SetEquals(b[i]!)) return false;
        return true;
    }

    // the bytes [from, from+count) of the read: all from constant stores with one byte value each
    private static bool Constant(HashSet<Store>[] reaching, int start, int from, int count, out ulong value)
    {
        value = 0;
        for (var b = from; b < from + count; b++)
        {
            int? byteValue = null;
            foreach (var store in reaching[b])
            {
                if (store.Instruction.Operands is not [_, Immediate immediate]) return false;
                var shift = 8 * (start + b - store.Offset);
                var v = (int)((immediate.UnsignedValue >> shift) & 0xff);
                if (byteValue != null && byteValue != v) return false;
                byteValue = v;
            }
            value |= (ulong)byteValue!.Value << (8 * (b - from));
        }
        return true;
    }

    // (gap-calls r15) the stores copied memory: each stored register a full-width load [B + a] of one base B at one constant distance
    // from the frame offsets, in the load's block, no call or store outside the frame between the first and last of those loads and
    // B not rewritten between them. The frame load is then the memory at that distance, read where the first copy load read
    // (CheckDigPoint b__2: ldr x9, [x8, #0x20]; ldr w8, [x8, #0x28] - tonarihoriList._items[0] - stored to sp+0x10/0x18, Item2
    // read back at sp+0x14 = [items + 0x24], 8 bytes: items[0].Item2, a Vector2Int field the element layout names)
    private static bool FromHeapCopy(Block block, int index, Register target, int start, int width, List<(Store Store, int From, int Count)> runs, ref int serial)
    {
        string? baseName = null; long? delta = null; var first = int.MaxValue; var last = -1;
        foreach (var (store, _, _) in runs)
        {
            var at = block.Instructions.IndexOf(store.Instruction);
            if (at < 0 || at > index || store.Instruction.Operands is not [_, Register { Name: var value }]) return false;
            var definition = -1;
            for (var k = at - 1; k >= 0; k--)
                if (Writes(block.Instructions[k], value)) { definition = k; break; }
            if (definition < 0 || block.Instructions[definition] is not { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: Register { Name: var b }, Index: null } memory] } load
                || load.NativeReadSize != store.Width || b.StartsWith("stack_", StringComparison.Ordinal)) return false;
            // the value not rewritten between its load and its store
            for (var k = definition + 1; k < at; k++) if (Writes(block.Instructions[k], value)) return false;
            var d = memory.Addend - store.Offset;
            if (baseName != null && (baseName != b || delta != d)) return false;
            baseName = b; delta = d;
            first = Math.Min(first, definition); last = Math.Max(last, definition);
        }
        if (baseName == null || delta == null) return false;
        for (var k = first; k <= last; k++)
        {
            var i = block.Instructions[k];
            if (i.IsCall || i.Destination is MemoryOperand || i.OpCode is OpCode.Move && i.Operands[0] is MemoryOperand) return false;
            if (k < last && Writes(i, baseName)) return false;
        }
        var captured = new Register(null, "mixed_heap_" + serial.ToString(CultureInfo.InvariantCulture));
        var read = new Instruction(serial++, OpCode.Move, captured, new MemoryOperand(new Register(null, baseName), addend: start + delta.Value))
            { NativeReadSize = width, NativeAddress = block.Instructions[first].NativeAddress };
        var frameLoad = block.Instructions[index];
        block.Instructions.Insert(first, read);
        frameLoad.SetOperands(target, captured);
        frameLoad.NativeReadSize = 0;
        return true;
    }

    private static bool SplitCopy(ISILControlFlowGraph graph, Block block, int index, Register target, int start,
        HashSet<Store>[] reaching, ref int serial)
    {
        // the copy: one 8-byte store of the loaded register to memory later in the block; nothing else reads it before
        var copyIndex = -1;
        for (var i = index + 1; i < block.Instructions.Count; i++)
        {
            var instruction = block.Instructions[i];
            var reads = Reads(instruction, target.Name);
            if (instruction is { OpCode: OpCode.Move, Operands: [MemoryOperand memory, Register source] } && source.Name == target.Name
                && instruction.NativeWriteSize == 8 && !Uses(memory, target.Name)
                || instruction is { OpCode: OpCode.Move, Operands: [Register slot, Register value] } && value.Name == target.Name
                && instruction.NativeWriteSize == 8 && Offset(slot, out var to) && (to >= start + 8 || to + 8 <= start))
            {
                copyIndex = i;
                break;
            }
            if (reads || instruction.IsCall || Writes(instruction, target.Name)) return false;
            // the halves are re-read at the copy: no store between the load and the copy may touch them
            if (instruction.Destination is Register d && Offset(d, out var o) && o < start + 8
                && o + (instruction.NativeWriteSize > 0 ? instruction.NativeWriteSize : 16) > start) return false;
        }
        if (copyIndex < 0 || LiveAfter(block, copyIndex + 1, target.Name, [])) return false;
        var copy = block.Instructions[copyIndex];
        var destination = copy.Operands[0];
        var pieces = new IOperand[2];
        var loads = new List<Instruction>();
        var zeroAliases = new List<(Instruction Zero, int Half)>();
        for (var h = 0; h < 2; h++)
        {
            if (Constant(reaching, start, 4 * h, 4, out var constant)) { pieces[h] = new Immediate((long)(uint)constant); continue; }
            // every byte of the half written by 4-byte stores of exactly that half only
            // (2026-12-04 gap-boot r2) or, on some paths, by a wider constant-zero store covering the whole half (`stp xzr, xzr` of
            // a default(T) frame struct before the branch that fills its fields: TradeSelectPokeModel.SettingBoxPokeData's
            // teamIndex = TrayIndex / 0): that store gets a 4-byte zero alias of the half's own slot right after it - the same bytes
            bool ZeroCover(Store s, int half) => s.Instruction is { OpCode: OpCode.Move, Operands: [Register, Immediate { Value: 0 }] }
                && s.Offset <= start + 4 * half && s.Offset + s.Width >= start + 4 * half + 4 && !(s.Offset == start + 4 * half && s.Width == 4);
            if (Enumerable.Range(4 * h, 4).Any(b => reaching[b].Any(s => (s.Offset != start + 4 * h || s.Width != 4 || s.Instruction.IsCall) && !ZeroCover(s, h)))) return false;
            foreach (var zero in Enumerable.Range(4 * h, 4).SelectMany(b => reaching[b]).Where(s => ZeroCover(s, h)).Select(s => s.Instruction).Distinct())
                zeroAliases.Add((zero, start + 4 * h));
            var piece = new Register(null, "mixed_piece_" + serial.ToString(CultureInfo.InvariantCulture));
            loads.Add(new Instruction(serial++, OpCode.Move, piece, new Register(null, SlotName(start + 4 * h)))
                { NativeReadSize = 4, NativeAddress = block.Instructions[index].NativeAddress });
            pieces[h] = piece;
        }
        var stores = new List<Instruction>();
        for (var h = 0; h < 2; h++)
            stores.Add(new Instruction(serial++, OpCode.Move, destination switch
                {
                    MemoryOperand m => new MemoryOperand(m.Base, m.Index, m.Addend + 4 * h, m.Scale),
                    Register r when Offset(r, out var o) => new Register(null, SlotName(o + 4 * h)),
                    _ => throw new InvalidOperationException()
                }, pieces[h])
            { NativeWriteSize = 4, NativeAddress = copy.NativeAddress });
        block.Instructions.RemoveAt(copyIndex);
        block.Instructions.InsertRange(copyIndex, stores);
        var load = block.Instructions[index];
        load.OpCode = OpCode.Nop; load.SetOperands(); load.NativeReadSize = 0;
        block.Instructions.InsertRange(index + 1, loads);
        foreach (var (zero, half) in zeroAliases)
            foreach (var holder in graph.Blocks)
                if (holder.Instructions.IndexOf(zero) is var at and >= 0)
                {
                    holder.Instructions.Insert(at + 1, new Instruction(serial++, OpCode.Move, new Register(null, SlotName(half)), new Immediate(0))
                        { NativeWriteSize = 4, NativeAddress = zero.NativeAddress });
                    break;
                }
        return true;
    }

    private static bool Uses(MemoryOperand memory, string name)
        => memory.Base is Register b && b.Name == name || memory.Index is Register i && i.Name == name;

    private static bool Writes(Instruction instruction, string name)
        => instruction.Destination is Register d && d.Name == name;

    private static bool Reads(Instruction instruction, string name) => instruction.Sources.Any(operand => operand switch
    {
        Register r => r.Name == name,
        AddressOf { Target: Register r } => r.Name == name,
        MemoryOperand m => Uses(m, name),
        _ => false
    }) || instruction.Operands.Skip(instruction.IsAssignment ? 1 : 0).Any(o => o is Register r && r.Name == name)
         || instruction.Operands.Any(o => o is MemoryOperand m && Uses(m, name));

    private static bool LiveAfter(Block block, int from, string name, HashSet<Block> seen)
    {
        for (var i = from; i < block.Instructions.Count; i++)
        {
            var instruction = block.Instructions[i];
            if (Reads(instruction, name)) return true;
            if (Writes(instruction, name)) return false;
            if (instruction.OpCode is OpCode.Return or OpCode.IndirectJump) return instruction.OpCode == OpCode.IndirectJump;
        }
        foreach (var successor in block.Successors)
            if (seen.Add(successor) && LiveAfter(successor, 0, name, seen)) return true;
        return false;
    }

    private static bool Offset(Register register, out int offset)
    {
        offset = 0;
        if (!register.Name.StartsWith("stack_", StringComparison.Ordinal)) return false;
        var value = register.Name.Substring(6); var negative = value.StartsWith("-", StringComparison.Ordinal);
        if (negative) value = value.Substring(1);
        if (!int.TryParse(value, NumberStyles.AllowHexSpecifier, CultureInfo.InvariantCulture, out var magnitude) || magnitude < 0) return false;
        offset = negative ? -magnitude : magnitude; return true;
    }

    private static string SlotName(int offset) => offset < 0 ? "stack_-" + (-offset).ToString("X") : "stack_" + offset.ToString("X");
}
