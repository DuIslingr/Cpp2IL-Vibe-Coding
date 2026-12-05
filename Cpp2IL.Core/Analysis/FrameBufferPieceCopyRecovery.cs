using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-misc r2) A struct moved from one address to another THROUGH a frame buffer: clang copies the source into the frame with
// libc memmove(&buf, src, n) and then the frame bytes out to the destination with plain loads and stores (FieldObjWork.BuildData:
// `save.fldobj_sv[i] = PlayerWork.fieldObjSave.fldobj_sv[i]` is memmove(sp, &src[i], 0x44), then ldr/ldp of sp+0..0x40 stored to
// dst[i] + 0..0x40). The frame model sees the buffer's slots as separate locals nothing writes, and the call as "Method not
// found". When EVERY read of the buffer's bytes is a store of exactly that piece to the same offset of one destination address,
// the pieces in one block after the call with no call and no other memory access between the first and the last piece, and the
// pieces tile [0, n) exactly, this is `buf = [src]` (n bytes) at the call and `[dst] = buf` (n bytes) at the last piece; the
// induction pass then makes them whole elements (arr[i]) or the access stays an unmanaged marker (refused).
public static class FrameBufferPieceCopyRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var copies = NativeStructCopyRecovery.CopyAddresses();
        if (copies.Count == 0) return 0;
        var count = 0;
        var trace = Environment.GetEnvironmentVariable("CPP2IL_TRACE_FRAMEBUFFER") == "1";
        void Trace(string why) { if (trace) Console.Error.WriteLine($"frame-buffer {method.FullName}: {why}"); }
        foreach (var block in graph.Blocks)
        foreach (var call in block.Instructions.ToArray())
        {
            if (call is not { OpCode: OpCode.Call or OpCode.CallVoid, Operands: [Immediate target, ..] } || !copies.Contains(target.UnsignedValue)) continue;
            var first = call.OpCode == OpCode.Call ? 2 : 1;
            if (call.Operands.Count < first + 3 || call.Operands[first] is not AddressOf { Target: LocalVariable { Type: null } buffer }
                || !Offset(buffer, out var start) || call.Operands[first + 1] is not LocalVariable source || source.Type is { IsValueType: true }
                || call.Operands[first + 2] is not Immediate { Value: > 16 and <= 4096 } size) continue;
            if (call.OpCode == OpCode.Call && call.Operands[1] is LocalVariable result
                && graph.Instructions.Any(i => !ReferenceEquals(i, call) && i.Operands.Any(o => Mentions(o, result)))) continue;
            var n = size.Value;
            bool Inside(LocalVariable l, out long at) => Offset(l, out at) && at >= start && at < start + n;
            // every mention of a buffer byte: the call itself, else a piece store
            var at0 = block.Instructions.IndexOf(call);
            var pieces = new List<(Instruction Store, long Offset, int Width)>();
            LocalVariable? destination = null; long addend = 0; var ok = true;
            Cpp2IL.Core.Graphs.Block? home = null;
            foreach (var other in graph.Blocks)
            foreach (var instruction in other.Instructions)
            {
                if (ReferenceEquals(instruction, call)) continue;
                if (!instruction.Operands.Any(o => o is LocalVariable l && Inside(l, out _) || o is AddressOf { Target: LocalVariable a } && Inside(a, out _)
                        || o is MemoryOperand { Base: LocalVariable mb } && Inside(mb, out _) || o is FieldReference { Local: var fl } && Inside(fl, out _)))
                    continue;
                // (the pieces in the call's block after it, or all in its one successor that has no other way in: a bounds check of
                // the destination between them - BuildData's `b.hs` to the IndexOutOfRange throw)
                if (!(ReferenceEquals(other, block) ? other.Instructions.IndexOf(instruction) > at0 : other.Predecessors is [var only] && ReferenceEquals(only, block))
                    || home != null && !ReferenceEquals(home, other)
                    || instruction is not { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable pointer, Index: null, Scale: 0 } store, LocalVariable piece] }
                    || !Inside(piece, out var pieceAt) || instruction.NativeWriteSize is not (1 or 2 or 4 or 8 or 16)
                    || destination != null && (!ReferenceEquals(destination, pointer) || store.Addend - addend != pieceAt - start))
                { Trace($"mention {instruction}"); ok = false; break; }
                if (destination == null) { destination = pointer; addend = store.Addend - (pieceAt - start); home = other; }
                pieces.Add((instruction, pieceAt - start, instruction.NativeWriteSize));
            }
            if (!ok || destination == null || ReferenceEquals(destination, source) || pieces.Count == 0) { Trace($"pieces {call}"); continue; }
            // nothing writes a buffer byte but the call
            if (graph.Instructions.Any(i => i.Destination is LocalVariable d && Inside(d, out _))) { Trace("buffer written"); continue; }
            // the pieces tile [0, n)
            var covered = new bool[n];
            foreach (var (_, offset, width) in pieces)
                for (var b = offset; b < offset + width; b++)
                {
                    if (b >= n || covered[b]) { ok = false; break; }
                    covered[b] = true;
                }
            if (!ok || covered.Any(c => !c)) { Trace("coverage"); continue; }
            // between the call and the last piece: no call; between the first and the last piece no write of the destination
            // address and no memory access but the pieces
            var sequence = block.Instructions.Skip(at0 + 1).ToList();
            if (!ReferenceEquals(home, block)) sequence.AddRange(home!.Instructions);
            var positions = pieces.Select(p => sequence.IndexOf(p.Store)).ToList();
            var firstPiece = positions.Min(); var lastPiece = positions.Max();
            for (var k = 0; k <= lastPiece && ok; k++)
            {
                var i = sequence[k];
                // (the source is read at the call; the destination address may be computed after it, but not change between pieces)
                if (i.IsCall || i.OpCode is OpCode.IndirectCall or OpCode.IndirectJump || i.ImplicitDefinition != null
                    || k > firstPiece && ReferenceEquals(i.Destination, destination)) ok = false;
                else if (k > firstPiece && !positions.Contains(k) && i.Operands.Any(o => o is MemoryOperand or FieldReference or ArrayAccess)) ok = false;
            }
            if (!ok) { Trace("between"); continue; }
            call.OpCode = OpCode.Move;
            call.SetOperands(buffer, new MemoryOperand(source));
            call.NativeReadSize = (int)n; call.NativeWriteSize = 0;
            call.ImplicitDefinition = null;
            var last = sequence[lastPiece];
            foreach (var (store, _, _) in pieces)
            {
                if (ReferenceEquals(store, last)) continue;
                store.OpCode = OpCode.Nop; store.SetOperands(); store.NativeReadSize = store.NativeWriteSize = 0;
            }
            last.SetOperands(new MemoryOperand(destination, null, addend, 0), buffer);
            last.NativeWriteSize = (int)n; last.NativeReadSize = 0;
            block.CalculateBlockType(); home!.CalculateBlockType();
            count++;
        }
        return count;
    }

    // (gap-verify r6) the same copy after MixedWidthStackLoadRecovery read the buffer through its address (`A = &buf; v = [A + k]`,
    // the memmove being the latest writer of those bytes) and the array passes named some destination pieces as fields of the
    // element (`E = &arr[i]; E.name = v`) while pieces that span two fields stayed raw (`[arr + i*size + 0x20 + k] = v`:
    // RandomGroupWork.Copy's sex + region_code in one 8-byte piece): when the source is an element address arr2 + j*size + 0x20,
    // every buffer read is one load of k..k+w used by exactly one store of the same width at offset k of ONE destination element
    // arr[i] (either form, the same arr and index local), and the loads tile [0, size) exactly, this is `buf = arr2[j]` at the
    // call and `arr[i] = buf` at the last store (the other loads, stores and address copies go).
    // (gap-memory r25) copy in and copy out are separate facts, and the buffer may be changed in between (BtlTowerWork.Start:
    // `buf = class_data[mode]; buf.suspension_flag = true; buf.btl_play_rand_seed = seed; LotTrainer(..., buf.rank, ref
    // buf.trainer_random); class_data[mode] = buf` - MixedWidthStackLoadRecovery.AddressCopyRegions made all of the region memory
    // through its address). The element address may be scaled by a shift (`add x28, x26, x9, lsl #6`) and a destination piece
    // may go through the element's data address (base + 0x20 kept in its own register). Every access of the buffer is through
    // an address copy dominated by the call: a load / store [A + k] or an inner address A + k; the copy-out loads (if any) are
    // in the block of their stores or its only predecessor with no call and no other memory write from the first load to the
    // last store; every other access is exactly one leaf field of the element type (buf.field / &buf.field). Writes of the
    // buffer's frame slots the call cannot reach (the zero-initialisation it overwrites) go.
    public static int RunAddressed(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var copies = NativeStructCopyRecovery.CopyAddresses();
        if (copies.Count == 0) return 0;
        var trace = Environment.GetEnvironmentVariable("CPP2IL_TRACE_FRAMEBUFFER") == "1";
        void Trace(string why) { if (trace) Console.Error.WriteLine($"frame-buffer-addressed {method.FullName}: {why}"); }
        var defs = new Dictionary<LocalVariable, List<Instruction>>();
        var uses = new Dictionary<LocalVariable, List<Instruction>>();
        foreach (var instruction in graph.Instructions)
        {
            if (instruction.Destination is LocalVariable d) { if (!defs.TryGetValue(d, out var l)) defs[d] = l = []; l.Add(instruction); }
            for (var o = 0; o < instruction.Operands.Count; o++)
            {
                if (instruction.Destination is LocalVariable && ReferenceEquals(instruction.Operands[o], instruction.Destination)) continue;
                foreach (var local in MentionedLocals(instruction.Operands[o]))
                { if (!uses.TryGetValue(local, out var l)) uses[local] = l = []; if (!l.Contains(instruction)) l.Add(instruction); }
            }
        }
        Instruction? Single(LocalVariable l) => defs.TryGetValue(l, out var d) && d.Count == 1 ? d[0] : null;
        // arr + idx*size (+ extra): (arr, idx) where idx is an index local or immediate, through one widening conversion; the
        // scaling a multiply or (a power-of-two size) a left shift; or such a base plus a constant (`extra`, the data offset kept
        // in its own register)
        bool ElementBase(IOperand operand, long size, out LocalVariable? array, out IOperand? index, out long extra)
        {
            array = null; index = null; extra = 0;
            if (operand is not LocalVariable b || Single(b) is not { OpCode: OpCode.Add, Operands: [_, var x, var y] }) return false;
            if (x is LocalVariable inner && y is Immediate { Value: var plus } && ElementBase(inner, size, out array, out index, out var deeper) && deeper == 0)
            { extra = plus; return true; }
            foreach (var (a, m) in new[] { (x, y), (y, x) })
            {
                if (a is not LocalVariable { Type: SzArrayTypeAnalysisContext } arr) continue;
                IOperand? scaled = null;
                if (m is LocalVariable ml && Single(ml) is { OpCode: OpCode.Multiply, Operands: [_, var f1, var f2] })
                    scaled = f2 is Immediate { Value: var s1 } && s1 == size ? f1 : f1 is Immediate { Value: var s2 } && s2 == size ? f2 : null;
                else if (m is LocalVariable sh && Single(sh) is { OpCode: OpCode.ShiftLeft, Operands: [_, var shifted, Immediate { Value: >= 0 and < 32 } amount] }
                         && 1L << (int)amount.Value == size)
                    scaled = shifted;
                if (scaled is LocalVariable sl && Single(sl) is { OpCode: OpCode.NumericConvert, Operands: [_, _, _, LocalVariable narrow] }
                    && sl.Type?.FullName is "System.Int64" or "System.UInt64" or null)
                    scaled = narrow;
                if (scaled is not (LocalVariable or Immediate)) continue;
                array = arr; index = scaled; return true;
            }
            return false;
        }
        static bool SameIndex(IOperand a, IOperand b) => a is LocalVariable la && b is LocalVariable lb ? ReferenceEquals(la, lb)
            : a is Immediate ia && b is Immediate ib && ia.Value == ib.Value;
        DominatorInfo? dominators = null;
        var count = 0;
        foreach (var block in graph.Blocks.ToArray())
        foreach (var call in block.Instructions.ToArray())
        {
            if (call is not { OpCode: OpCode.Call or OpCode.CallVoid, Operands: [Immediate target, ..] } || !copies.Contains(target.UnsignedValue)) continue;
            var first = call.OpCode == OpCode.Call ? 2 : 1;
            if (call.Operands.Count < first + 3 || call.Operands[first] is not AddressOf { Target: LocalVariable { Type: null } buffer }
                || call.Operands[first + 1] is not LocalVariable source || call.Operands[first + 2] is not Immediate { Value: > 16 and <= 4096 } size) continue;
            if (call.OpCode == OpCode.Call && call.Operands[1] is LocalVariable result && uses.ContainsKey(result)) continue;
            var n = size.Value;
            // the source: arr2 + j*size + 0x20 (an element of a struct array of exactly n bytes)
            if (Single(source) is not { OpCode: OpCode.Add, Operands: [_, LocalVariable sourceBase, Immediate { Value: 32 }] }
                || !ElementBase(sourceBase, n, out var sourceArray, out var sourceIndex, out var sourceExtra) || sourceExtra != 0
                || ((SzArrayTypeAnalysisContext)sourceArray!.Type!).ElementType is not { IsValueType: true } elementType
                || elementType.IsEnumType || TypeSizes.UnboxedSize(elementType, 8) != n) { Trace($"source {call}"); continue; }
            dominators ??= new DominatorInfo(graph);
            var callAt = block.Instructions.IndexOf(call);
            var reached = new HashSet<Cpp2IL.Core.Graphs.Block>();
            var work = new Stack<Cpp2IL.Core.Graphs.Block>(block.Successors);
            while (work.Count > 0) { var b = work.Pop(); if (reached.Add(b)) foreach (var s in b.Successors) work.Push(s); }
            Cpp2IL.Core.Graphs.Block? Home(Instruction i) => graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(i));
            bool After(Instruction i) => Home(i) is { } h && (ReferenceEquals(h, block) ? h.Instructions.IndexOf(i) > callAt : dominators.Dominates(block, h));
            bool Reachable(Instruction i) => Home(i) is { } h && (reached.Contains(h) || ReferenceEquals(h, block) && h.Instructions.IndexOf(i) > callAt);
            // every other mention of the buffer: an address copy A = &buf (or an inner address &buf + k) after the call; each use
            // of A a load / store [A + k] or an inner address A + k
            var addressCopies = new List<Instruction>();
            var loads = new List<(Instruction Load, long Offset, int Width, LocalVariable Value)>();
            var others = new List<(Instruction Access, long Offset, int Width, int Kind)>();   // 0 load, 1 store, 2 address
            var deadInits = new List<Instruction>();
            var ok = true;
            bool Access(Instruction use, LocalVariable address)
            {
                if (use is { OpCode: OpCode.Move, Operands: [LocalVariable value, MemoryOperand { Base: LocalVariable lb, Index: null } memory] } && ReferenceEquals(lb, address)
                    && !ReferenceEquals(value, address) && use.NativeReadSize is 1 or 2 or 4 or 8 or 16 && memory.Addend >= 0 && memory.Addend + use.NativeReadSize <= n)
                {
                    if (Single(value) != null) loads.Add((use, memory.Addend, use.NativeReadSize, value));
                    others.Add((use, memory.Addend, use.NativeReadSize, 0));
                    return true;
                }
                if (use is { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable sb, Index: null } stored, LocalVariable or Immediate] } && ReferenceEquals(sb, address)
                    && !MentionedLocals(use.Operands[1]).Any(l => ReferenceEquals(l, address))
                    && use.NativeWriteSize is 1 or 2 or 4 or 8 or 16 && stored.Addend >= 0 && stored.Addend + use.NativeWriteSize <= n)
                { others.Add((use, stored.Addend, use.NativeWriteSize, 1)); return true; }
                if (use is { OpCode: OpCode.Add, Operands: [LocalVariable inner, LocalVariable added, Immediate { Value: > 0 } k] } && ReferenceEquals(added, address)
                    && !ReferenceEquals(inner, address) && k.Value < n)
                { others.Add((use, k.Value, 0, 2)); return true; }
                return false;
            }
            foreach (var instruction in graph.Instructions)
            {
                if (ReferenceEquals(instruction, call) || !instruction.Operands.Any(o => MentionedLocals(o).Any(l => ReferenceEquals(l, buffer)))) continue;
                if (instruction is { OpCode: OpCode.Add, Operands: [LocalVariable, AddressOf { Target: LocalVariable direct }, Immediate { Value: > 0 } dk] }
                    && ReferenceEquals(direct, buffer) && dk.Value < n && After(instruction))
                { others.Add((instruction, dk.Value, 0, 2)); continue; }
                // (a write of the slot itself the call cannot reach: the zero-initialisation it overwrites)
                if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable written, Immediate] } && ReferenceEquals(written, buffer) && !Reachable(instruction))
                { deadInits.Add(instruction); continue; }
                if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable address, AddressOf { Target: LocalVariable taken }] } || !ReferenceEquals(taken, buffer)
                    || Single(address) == null || !After(instruction) || !uses.TryGetValue(address, out var addressUses)) { Trace($"buffer mention {instruction}"); ok = false; break; }
                foreach (var use in addressUses)
                    if (!Access(use, address)) { Trace($"access {use}"); ok = false; break; }
                if (!ok) break;
                addressCopies.Add(instruction);
            }
            if (!ok || others.Count == 0) continue;
            // the buffer's other frame slots: only writes the call cannot reach
            if (!Offset(buffer, out var bufferAt)) continue;
            foreach (var instruction in graph.Instructions)
                foreach (var local in instruction.Operands.SelectMany(MentionedLocals).Distinct())
                {
                    if (ReferenceEquals(local, buffer) || !Offset(local, out var at) || at <= bufferAt || at >= bufferAt + n) continue;
                    if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable w, Immediate] } && ReferenceEquals(w, local) && !Reachable(instruction))
                    { if (!deadInits.Contains(instruction)) deadInits.Add(instruction); continue; }
                    Trace($"frame slot {instruction}"); ok = false;
                }
            if (!ok) continue;
            // copy out: loads each used by one store of the same width at the same offset of one destination element, tiling [0, n)
            LocalVariable? destinationArray = null; IOperand? destinationIndex = null;
            var stores = new List<Instruction>(); var pieceLoads = new List<Instruction>();
            var covered = new bool[n];
            foreach (var (load, offset, width, value) in loads)
            {
                if (!uses.TryGetValue(value, out var valueUses) || valueUses.Count != 1) continue;
                var store = valueUses[0];
                LocalVariable? array = null; IOperand? index = null; long at = -1;
                if (store is { OpCode: OpCode.Move, Operands: [MemoryOperand { Index: null } dst, LocalVariable stored] } && ReferenceEquals(stored, value)
                    && store.NativeWriteSize == width && ElementBase(dst.Base, n, out array, out index, out var extra))
                    at = dst.Addend + extra - 32;
                else if (store is { OpCode: OpCode.Move, Operands: [FieldReference { Parent: null, Local: var element } field, LocalVariable stored2] } && ReferenceEquals(stored2, value)
                    && store.NativeWriteSize == width && Single(element) is { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: ArrayAccess access }] })
                { array = access.Array; index = access.Index; at = field.Field.Offset; }
                if (array == null || index == null || at != offset
                    || destinationArray != null && (!ReferenceEquals(array, destinationArray) || !SameIndex(index, destinationIndex!))) continue;
                var overlap = false;
                for (var b = offset; b < offset + width; b++) if (covered[b]) overlap = true;
                if (overlap) continue;
                for (var b = offset; b < offset + width; b++) covered[b] = true;
                destinationArray ??= array; destinationIndex ??= index;
                stores.Add(store); pieceLoads.Add(load);
            }
            var copyOut = destinationArray?.Type is SzArrayTypeAnalysisContext { ElementType: var destinationElement }
                && TrivialConstructorRecovery.SameType(destinationElement, elementType) && covered.All(c => c);
            Instruction? lastStore = null;
            Cpp2IL.Core.Graphs.Block? home = null;
            if (copyOut)
            {
                // the stores in one block, the loads there or in its only predecessor; from the first load to the last store no call,
                // no write but the pieces, and from the first store no read of memory but the piece loads
                home = Home(stores[0]);
                var loadBlock = Home(pieceLoads[0]);
                if (home == null || loadBlock == null || stores.Any(st => !home.Instructions.Contains(st))
                    || pieceLoads.Any(l => !loadBlock.Instructions.Contains(l))
                    || !ReferenceEquals(loadBlock, home) && !(home.Predecessors is [var only] && ReferenceEquals(only, loadBlock))) { Trace("blocks"); copyOut = false; }
                else
                {
                    var sequence = ReferenceEquals(loadBlock, home) ? home.Instructions.ToList() : loadBlock.Instructions.Concat(home.Instructions).ToList();
                    var firstLoad = pieceLoads.Min(l => sequence.IndexOf(l));
                    var storePositions = stores.Select(st => sequence.IndexOf(st)).ToList();
                    var last = storePositions.Max(); var firstStore = storePositions.Min();
                    if (firstStore < firstLoad) copyOut = false;
                    for (var k = firstLoad; k <= last && copyOut; k++)
                    {
                        var i = sequence[k];
                        if (i.IsCall || i.OpCode is OpCode.IndirectCall or OpCode.IndirectJump) copyOut = false;
                        else if (!stores.Contains(i) && i.Destination is MemoryOperand or FieldReference or ArrayAccess) copyOut = false;
                        else if (k > firstStore && !pieceLoads.Contains(i) && !stores.Contains(i) && i.Sources.Any(o => o is MemoryOperand or FieldReference or ArrayAccess)) copyOut = false;
                    }
                    if (!copyOut) Trace("between");
                    lastStore = sequence[last];
                }
            }
            if (!copyOut) { stores.Clear(); pieceLoads.Clear(); }
            // every other access one leaf field of the element
            var fields = new List<(Instruction Access, FieldReference Field, int Kind)>();
            foreach (var (access, offset, width, kind) in others)
            {
                if (pieceLoads.Contains(access)) continue;
                // (an inner address: the field of the referent type its typed destination names - ref ulong[] for &buf.trainer_random)
                FieldReference? field = null;
                if (kind == 2)
                {
                    if (access.Operands[0] is LocalVariable { Type: ByRefTypeAnalysisContext { ElementType: { } referent } })
                    {
                        var referentSize = referent.IsValueType ? (int)TypeSizes.UnboxedSize(referent.IsEnumType ? referent.EnumUnderlyingType ?? referent : referent, 8) : 8;
                        field = referentSize > 0 ? NestedFieldAccess.FindAddress(elementType, buffer, offset, referentSize) : null;
                        if (field != null && !TrivialConstructorRecovery.SameType(field.Field.FieldType, referent)) field = null;
                    }
                }
                else if (SlotLeaf.Exact(elementType, offset, width)) field = NestedFieldAccess.Find(elementType, buffer, offset, width);
                long fieldAt = 0;
                for (var level = field; level != null; level = level.Parent) fieldAt += level.Offset;
                if (field == null || fieldAt != offset) { Trace($"leaf {access}"); ok = false; break; }
                fields.Add((access, field, kind));
            }
            if (!ok || !copyOut && fields.Count == 0) continue;
            buffer.Type = elementType;
            call.OpCode = OpCode.Move;
            call.SetOperands(buffer, new ArrayAccess(sourceArray, sourceIndex!));
            call.NativeReadSize = 0; call.NativeWriteSize = 0; call.ImplicitDefinition = null;
            foreach (var (access, field, kind) in fields)
            {
                switch (kind)
                {
                    case 0: access.SetOperands(access.Operands[0], field); break;
                    case 1: access.SetOperands(field, access.Operands[1]); break;
                    default: access.OpCode = OpCode.Move; access.SetOperands(access.Operands[0], new AddressOf(field)); break;
                }
                access.NativeReadSize = access.NativeWriteSize = 0;
            }
            foreach (var dead in pieceLoads.Concat(stores).Concat(addressCopies).Concat(deadInits))
            {
                if (ReferenceEquals(dead, lastStore)) continue;
                dead.OpCode = OpCode.Nop; dead.SetOperands(); dead.NativeReadSize = dead.NativeWriteSize = 0;
            }
            if (lastStore != null)
            {
                lastStore.SetOperands(new ArrayAccess(destinationArray!, destinationIndex!), buffer);
                lastStore.NativeReadSize = lastStore.NativeWriteSize = 0;
            }
            foreach (var b in graph.Blocks) b.CalculateBlockType();
            count++;
        }
        if (count > 0) DeadCodeEliminator.Run(method);
        return count;
    }

    private static IEnumerable<LocalVariable> MentionedLocals(IOperand operand)
    {
        switch (operand)
        {
            case LocalVariable l: yield return l; break;
            case AddressOf { Target: var t }: foreach (var m in MentionedLocals(t)) yield return m; break;
            case MemoryOperand m:
                if (m.Base is { } b) foreach (var x in MentionedLocals(b)) yield return x;
                if (m.Index is { } i) foreach (var x in MentionedLocals(i)) yield return x;
                break;
            case FieldReference f: yield return f.Local; if (f.Parent != null) foreach (var x in MentionedLocals(f.Parent)) yield return x; break;
            case ArrayAccess a: yield return a.Array; foreach (var x in MentionedLocals(a.Index)) yield return x; break;
        }
    }

    private static bool Mentions(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        AddressOf a => Mentions(a.Target, local),
        MemoryOperand m => m.Base is { } b && Mentions(b, local) || m.Index is { } x && Mentions(x, local),
        FieldReference f => ReferenceEquals(f.Local, local),
        _ => false,
    };

    private static bool Offset(LocalVariable local, out long offset)
    {
        offset = 0;
        var name = local.Register.Name;
        if (name == null || !name.StartsWith("stack_", StringComparison.Ordinal)) return false;
        var value = name.Substring(6);
        var version = value.IndexOf("_v", StringComparison.Ordinal);   // an SSA version suffix (stack_-C0_v1)
        if (version >= 0) value = value.Substring(0, version);
        var negative = value.StartsWith("-", StringComparison.Ordinal);
        if (negative) value = value.Substring(1);
        if (!long.TryParse(value, NumberStyles.AllowHexSpecifier, CultureInfo.InvariantCulture, out var magnitude)) return false;
        offset = negative ? -magnitude : magnitude; return true;
    }
}
