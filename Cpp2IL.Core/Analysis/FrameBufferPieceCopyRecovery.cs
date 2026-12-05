using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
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
        // arr + idx*size (+ extra): (arr, idx) where idx is an index local or immediate, through one widening conversion
        bool ElementBase(IOperand operand, long size, out LocalVariable? array, out IOperand? index)
        {
            array = null; index = null;
            if (operand is not LocalVariable b || Single(b) is not { OpCode: OpCode.Add, Operands: [_, var x, var y] }) return false;
            foreach (var (a, m) in new[] { (x, y), (y, x) })
            {
                if (a is not LocalVariable { Type: SzArrayTypeAnalysisContext } arr) continue;
                IOperand? scaled = null;
                if (m is LocalVariable ml && Single(ml) is { OpCode: OpCode.Multiply, Operands: [_, var f1, var f2] })
                    scaled = f2 is Immediate { Value: var s1 } && s1 == size ? f1 : f1 is Immediate { Value: var s2 } && s2 == size ? f2 : null;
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
        var count = 0;
        foreach (var block in graph.Blocks)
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
                || !ElementBase(sourceBase, n, out var sourceArray, out var sourceIndex)
                || ((SzArrayTypeAnalysisContext)sourceArray!.Type!).ElementType is not { IsValueType: true } elementType
                || elementType.IsEnumType || TypeSizes.UnboxedSize(elementType, 8) != n) { Trace($"source {call}"); continue; }
            // every other mention of the buffer: an address copy A = &buf whose uses are all loads [A + k]
            var addressCopies = new List<Instruction>();
            var loads = new List<(Instruction Load, long Offset, int Width, LocalVariable Value)>();
            var ok = true;
            foreach (var instruction in graph.Instructions)
            {
                if (ReferenceEquals(instruction, call) || !instruction.Operands.Any(o => MentionedLocals(o).Any(l => ReferenceEquals(l, buffer)))) continue;
                if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable address, AddressOf { Target: LocalVariable taken }] } || !ReferenceEquals(taken, buffer)
                    || Single(address) == null || !uses.TryGetValue(address, out var addressUses)) { Trace($"buffer mention {instruction}"); ok = false; break; }
                foreach (var load in addressUses)
                {
                    if (load is not { OpCode: OpCode.Move, Operands: [LocalVariable value, MemoryOperand { Base: LocalVariable lb, Index: null } memory] }
                        || !ReferenceEquals(lb, address) || load.NativeReadSize is not (1 or 2 or 4 or 8) || Single(value) == null
                        || memory.Addend < 0 || memory.Addend + load.NativeReadSize > n) { Trace($"load {load}"); ok = false; break; }
                    loads.Add((load, memory.Addend, load.NativeReadSize, value));
                }
                if (!ok) break;
                addressCopies.Add(instruction);
            }
            if (!ok || loads.Count == 0) continue;
            // each loaded value: one store of the same width at the same offset of one destination element
            LocalVariable? destinationArray = null; IOperand? destinationIndex = null;
            var stores = new List<Instruction>();
            foreach (var (load, offset, width, value) in loads)
            {
                if (!uses.TryGetValue(value, out var valueUses) || valueUses.Count != 1) { ok = false; Trace($"value uses {load}"); break; }
                var store = valueUses[0];
                LocalVariable? array = null; IOperand? index = null; long at = -1;
                if (store is { OpCode: OpCode.Move, Operands: [MemoryOperand { Index: null } dst, LocalVariable stored] } && ReferenceEquals(stored, value)
                    && store.NativeWriteSize == width && ElementBase(dst.Base, n, out array, out index))
                    at = dst.Addend - 32;
                else if (store is { OpCode: OpCode.Move, Operands: [FieldReference { Parent: null, Local: var element } field, LocalVariable stored2] } && ReferenceEquals(stored2, value)
                    && store.NativeWriteSize == width && Single(element) is { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: ArrayAccess access }] })
                { array = access.Array; index = access.Index; at = field.Field.Offset; }
                if (array == null || index == null || at != offset
                    || destinationArray != null && (!ReferenceEquals(array, destinationArray) || !SameIndex(index, destinationIndex!)))
                { Trace($"store {store}"); ok = false; break; }
                destinationArray ??= array; destinationIndex ??= index;
                stores.Add(store);
            }
            if (!ok || destinationArray?.Type is not SzArrayTypeAnalysisContext { ElementType: var destinationElement }
                || !TrivialConstructorRecovery.SameType(destinationElement, elementType)) { Trace($"destination {call}"); continue; }
            // the loads tile [0, n)
            var covered = new bool[n];
            foreach (var (_, offset, width, _) in loads)
                for (var b = offset; b < offset + width; b++) { if (covered[b]) ok = false; covered[b] = true; }
            if (!ok || covered.Any(c => !c)) { Trace("coverage"); continue; }
            // all loads and stores in one block: the call's, after it, or its only successor; no call or other store between the
            // first and last store, nothing but the pieces writes memory there
            var home = graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(stores[0]));
            if (home == null || !ReferenceEquals(home, block) && !(home.Predecessors is [var only] && ReferenceEquals(only, block))
                || loads.Any(l => !home.Instructions.Contains(l.Load)) || stores.Any(st => !home.Instructions.Contains(st))
                || addressCopies.Any(a => !home.Instructions.Contains(a))) { Trace("blocks"); continue; }
            var positions = stores.Select(st => home.Instructions.IndexOf(st)).ToList();
            var lastStore = home.Instructions[positions.Max()];
            var start = ReferenceEquals(home, block) ? block.Instructions.IndexOf(call) + 1 : 0;
            for (var k = start; k <= positions.Max() && ok; k++)
            {
                var i = home.Instructions[k];
                if (i.IsCall || i.OpCode is OpCode.IndirectCall or OpCode.IndirectJump) ok = false;
                else if (k >= positions.Min() && !stores.Contains(i) && i.Destination is MemoryOperand or FieldReference or ArrayAccess) ok = false;
            }
            if (!ok) { Trace("between"); continue; }
            buffer.Type = elementType;
            call.OpCode = OpCode.Move;
            call.SetOperands(buffer, new ArrayAccess(sourceArray, sourceIndex!));
            call.NativeReadSize = 0; call.NativeWriteSize = 0; call.ImplicitDefinition = null;
            foreach (var dead in loads.Select(l => l.Load).Concat(stores).Concat(addressCopies))
            {
                if (ReferenceEquals(dead, lastStore)) continue;
                dead.OpCode = OpCode.Nop; dead.SetOperands(); dead.NativeReadSize = dead.NativeWriteSize = 0;
            }
            lastStore.SetOperands(new ArrayAccess(destinationArray, destinationIndex!), buffer);
            lastStore.NativeReadSize = lastStore.NativeWriteSize = 0;
            block.CalculateBlockType(); home.CalculateBlockType();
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
