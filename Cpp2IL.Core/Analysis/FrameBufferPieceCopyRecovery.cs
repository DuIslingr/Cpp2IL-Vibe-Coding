using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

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
