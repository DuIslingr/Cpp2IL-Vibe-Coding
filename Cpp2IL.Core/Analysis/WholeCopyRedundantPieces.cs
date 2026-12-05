using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-memory r18, e2e boot: EmissionColorChanger.get_Item) A struct field selected by a switch and returned: each case reads the
// field in register pieces (ldp x8, x9, [this, #off]; ldr s10, [this, #off + 0x10]) and the join stores them into the return
// buffer. The first piece became a whole copy `w = this._morningProp` (typed as the struct, so in IL a copy of all of it), the
// others stayed piece stores next to it (`rb.intensity = s`, `[rb + 8] = x9`). When the block stores `D = W` whole and, in the
// same block, pieces `D.f = L` / `[D + k] = L` where, on EVERY definition of W (`W = obj.F`), L's definition in the same block
// reads exactly those bytes of the same obj.F (`L = obj.F.f`, or `[obj + off(F) + k]` of that width) with nothing between the two
// reads writing memory or calling, the piece stores write what the whole copy writes: they go. Anything else stays.
public static class WholeCopyRedundantPieces
{
    // (gap-memory r29) only the first part (pieces next to `D = W` for a local D), before the packed-lane split: the field-copy parts
    // stay late - there a "whole" field copy can still be the narrow native store of its first lanes (UnionWork.<StartHeight>:
    // targetPos = v's 8-byte store beside the z piece) that the passes between split into lane stores
    public static int RunLocals(MethodAnalysisContext method)
    {
        var count = Run(method, localsOnly: true);
        return count;
    }

    public static int Run(MethodAnalysisContext method) => Run(method, localsOnly: false);

    private static int Run(MethodAnalysisContext method, bool localsOnly)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var defs = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.ToList());
        var homes = new Dictionary<Instruction, Block>();
        foreach (var block in graph.Blocks) foreach (var instruction in block.Instructions) homes[instruction] = block;
        var count = 0;
        foreach (var block in graph.Blocks)
        foreach (var whole in block.Instructions.ToArray())
        {
            if (whole is not { OpCode: OpCode.Move, Operands: [LocalVariable { Type: { IsValueType: true, IsEnumType: false } structType } destination, LocalVariable source] }
                || TypeSizes.IsScalarValueType(structType) || !TrivialConstructorRecovery.SameType(source.Type ?? structType, structType)
                || !defs.TryGetValue(source, out var sourceDefs) || sourceDefs.Count == 0) continue;
            // every definition of W: a read of a struct field of exactly the struct's type, with no parent chain
            var reads = new List<(Instruction Definition, FieldReference Field)>();
            foreach (var d in sourceDefs)
                if (d is { OpCode: OpCode.Move, Operands: [_, FieldReference { Parent: null } f] } && TrivialConstructorRecovery.SameType(f.Field.FieldType, structType)
                    && homes.ContainsKey(d)) reads.Add((d, f));
            if (reads.Count != sourceDefs.Count) continue;
            // the piece stores into D in this block
            foreach (var piece in block.Instructions.ToArray())
            {
                if (ReferenceEquals(piece, whole) || piece.OpCode != OpCode.Move || piece.Operands.Count != 2 || piece.Operands[1] is not LocalVariable value) continue;
                long at; int width;
                if (piece.Operands[0] is FieldReference { Parent: null, Local: var pl } pf && ReferenceEquals(pl, destination) && !pf.Field.IsStatic)
                { at = pf.Offset; width = Width(pf.Field.FieldType); }
                else if (piece.Operands[0] is MemoryOperand { Base: LocalVariable mb, Index: null } pm && ReferenceEquals(mb, destination) && piece.NativeWriteSize > 0)
                { at = pm.Addend; width = piece.NativeWriteSize; }
                else continue;
                if (width <= 0 || !defs.TryGetValue(value, out var valueDefs) || valueDefs.Count != reads.Count) continue;
                var ok = true;
                foreach (var (definition, field) in reads)
                {
                    var home = homes[definition];
                    // L's definition in the same block as this W definition, reading the same bytes of the same field
                    var mine = valueDefs.Where(v => homes.TryGetValue(v, out var vh) && ReferenceEquals(vh, home)).ToList();
                    if (mine is not [var valueDefinition] || !SameBytes(valueDefinition, field, at, width) || !Quiet(home, definition, valueDefinition))
                    { ok = false; break; }
                }
                if (!ok) continue;
                // a piece stored BEFORE the whole copy is overwritten by it - unless D is read in between (that read sees the piece)
                int p = block.Instructions.IndexOf(piece), w = block.Instructions.IndexOf(whole);
                if (p < w && block.Instructions.Skip(p + 1).Take(w - p - 1).Any(x => x.Operands.Skip(x.Destination != null ? 1 : 0).Any(o => Mentions(o, destination))
                        || x.Operands.Count > 0 && x.Destination == null && Mentions(x.Operands[0], destination))) continue;
                piece.OpCode = OpCode.Nop; piece.SetOperands(); piece.NativeWriteSize = 0; piece.NativeReadSize = 0;
                count++;
            }
        }
        if (localsOnly) { if (count > 0) DeadCodeEliminator.Run(method); return count; }
        count += SplitWholeValueStores(graph, defs);
        count += FieldCopyPieces(graph);
        count += FrameSlotPieceCopies(method, graph);
        count += OverwrittenPieceStores(graph);
        if (count > 0) DeadCodeEliminator.Run(method);
        return count;
    }

    // (gap-memory r19, e2e boot: FieldManager.update, PlayerWork.SetWarp) A struct local W copied whole into an object's struct field,
    // `O.F = W`, with some of its bytes also stored raw just before (display.result = fishing.Update(..): `ldp x11, x10, [sp, #0x10];
    // stp x11, x10, [x20, #0x20]` lifted as [O + off(F) + 0x10] = W.state and [O + off(F) + 0x18] = W.attriEx next to the whole copy;
    // transitionLocation = GetLocationWork(): the tail of the Nullable read as [W + 0x10] into a frame temp, value.posY / posZ as
    // lanes): a piece writing bytes k.. of O.F - [O + off(F) + k], or a field path under O.F at k - with bytes k.. of W - a field
    // path under W at k, or a local defined once (in this block or a single-predecessor chain before it) by such a read or by
    // [W + k] of the piece's width, W not written and its address not taken from that read on - earlier in the same block than the
    // whole copy, with nothing between them calling or touching O, writes what the whole copy writes: it goes.
    private static int FieldCopyPieces(ISILControlFlowGraph graph)
    {
        var count = 0;
        var defs = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.ToList());
        var homes = new Dictionary<Instruction, Block>();
        foreach (var block in graph.Blocks) foreach (var instruction in block.Instructions) homes[instruction] = block;
        // the offset of a field path below its top link (top = the link with no parent; each link's offset is inside its parent's
        // type), and that top link
        static (FieldReference Top, long Below)? Path(FieldReference f)
        {
            long below = 0;
            var current = f;
            for (var hop = 0; hop < 8; hop++)
            {
                if (current.Parent == null) return (current, below);
                below += current.Offset;
                current = current.Parent;
            }
            return null;
        }
        bool WritesW(Instruction x, LocalVariable w) => x.Destination != null && Mentions(x.Destination, w) || x.Operands.Any(o => o is AddressOf a && Mentions(a.Target, w));
        foreach (var block in graph.Blocks)
        foreach (var whole in block.Instructions.ToArray())
        {
            if (whole is not { OpCode: OpCode.Move, Operands: [FieldReference { Parent: null, Local: { Type: { IsValueType: false } } owner } field, LocalVariable source] }
                // (gap-memory r29) W untyped (a register copy of a typed struct local, one definition): that local's type
                || (source.Type ?? (defs.GetValueOrDefault(source) is [{ OpCode: OpCode.Move, Operands: [_, LocalVariable { Type: { IsValueType: true } copiedType }] }] ? copiedType : null)) is not { } wType
                // (gap-memory r29) a static field through its class's static storage local too (pieces at [storage + off + k])
                || field.Field.IsStatic && owner.Type is not StaticFieldStorageTypeAnalysisContext || !field.Field.FieldType.IsValueType || field.Field.FieldType.IsEnumType || TypeSizes.IsScalarValueType(field.Field.FieldType)
                || !TrivialConstructorRecovery.SameType(wType, field.Field.FieldType)) continue;
            var size = field.Field.FieldType is GenericInstanceTypeAnalysisContext ? ClosedGenericValueLayout.TryGet(field.Field.FieldType, 8)?.Size ?? 0
                : TypeSizes.UnboxedSize(field.Field.FieldType, 8);
            if (size <= 0) continue;
            var w = block.Instructions.IndexOf(whole);
            // (gap-memory r21) W may be a plain copy of S made earlier in this block (BattlePokemonEntity.Initialize: `tmp = new
            // SimpleParam(catalog, isContest)` in a frame slot, w = tmp (ldp), the pieces read tmp's fields): pieces of S count too
            var roots = new List<LocalVariable> { source };
            for (var hop = 0; hop < 4 && defs.GetValueOrDefault(roots[^1]) is [{ OpCode: OpCode.Move, Operands: [_, LocalVariable { Type: { } upType } up] } copyDef]
                    && TrivialConstructorRecovery.SameType(upType, wType) && homes.TryGetValue(copyDef, out var copyHome) && ReferenceEquals(copyHome, block)
                    && block.Instructions.IndexOf(copyDef) < w; hop++)
                roots.Add(up);
            bool Root(LocalVariable? l) => l != null && roots.Any(r => ReferenceEquals(r, l));
            bool WritesRoot(Instruction x) => roots.Any(r => WritesW(x, r)) && !(x.OpCode == OpCode.Move && x.Operands is [LocalVariable d, LocalVariable from]
                && Root(d) && Root(from));
            for (var p = w - 1; p >= 0; p--)
            {
                var piece = block.Instructions[p];
                if (piece.IsCall) break;
                long at = -1; int width = 0;
                if (piece is { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable mb, Index: null } pm, _] } && ReferenceEquals(mb, owner) && piece.NativeWriteSize > 0)
                { at = pm.Addend - field.Offset; width = piece.NativeWriteSize; }
                else if (piece is { OpCode: OpCode.Move, Operands: [FieldReference { Parent: not null } pf, _] } && Path(pf) is var (top, below)
                    && ReferenceEquals(top.Local, owner) && ReferenceEquals(top.Field, field.Field))
                { at = below; width = piece.NativeWriteSize > 0 ? piece.NativeWriteSize : Width(pf.Field.FieldType); }
                long? valueAt = null; Instruction? readAt = null;
                if (at >= 0 && width > 0 && at + width <= size)
                {
                    var value = piece.Operands[1];
                    if (value is LocalVariable copy && defs.GetValueOrDefault(copy) is [{ OpCode: OpCode.Move, Operands: [_, var read] } definition])
                    {
                        if (read is MemoryOperand { Base: LocalVariable rb, Index: null } rm && Root(rb)
                            && (definition.NativeReadSize == width || definition.NativeReadSize == 0)) { valueAt = rm.Addend; readAt = definition; }
                        else if (read is FieldReference rf && Path(rf) is var (rtop, rbelow) && Root(rtop.Local)) { valueAt = rbelow + rtop.Offset; readAt = definition; }
                    }
                    else if (value is FieldReference vf && Path(vf) is var (vtop, vbelow) && Root(vtop.Local)) valueAt = vbelow + vtop.Offset;
                }
                if (valueAt == at)
                {
                    // nothing between the piece and the whole copy writes W, touches O or calls
                    var quiet = true;
                    for (var k = p + 1; k < w && quiet; k++)
                    {
                        var x = block.Instructions[k];
                        if (x.IsCall || WritesRoot(x) || x.Operands.Any(o => Mentions(o, owner))) quiet = false;
                    }
                    // W unchanged from an earlier read to the piece (this block, or a chain of single predecessors)
                    if (quiet && readAt != null && homes.TryGetValue(readAt, out var readHome))
                    {
                        var current = block; var end = p;
                        for (var hop = 0; quiet; hop++)
                        {
                            var start = ReferenceEquals(current, readHome) ? current.Instructions.IndexOf(readAt) + 1 : 0;
                            for (var k = start; k < end && quiet; k++) if (WritesRoot(current.Instructions[k])) quiet = false;
                            if (ReferenceEquals(current, readHome)) break;
                            if (hop >= 8 || current.Predecessors is not [var only]) { quiet = false; break; }
                            current = only; end = current.Instructions.Count;
                        }
                    }
                    if (!quiet) continue;
                    piece.OpCode = OpCode.Nop; piece.SetOperands(); piece.NativeWriteSize = 0; piece.NativeReadSize = 0;
                    count++;
                    continue;
                }
                // another instruction that touches O or writes W ends the run of pieces
                if (piece.Operands.Any(o => Mentions(o, owner)) || WritesRoot(piece)) break;
            }
            // (gap-memory r20) the same pieces just AFTER the whole copy (BattleViewSystem.InitializeMember: `m_wazaParam =
            // BTLV_WAZA_EFF_PARAM.Factory()` then [this + A8] = w.m_damageAbout, [this + B0] = w.m_frame, ... - the copy's
            // own bytes stored again): each piece's value read from W directly at the same offset, nothing before it since the
            // whole copy calling, writing W or touching O but other such pieces
            for (var p = block.Instructions.IndexOf(whole) + 1; p < block.Instructions.Count; p++)
            {
                var piece = block.Instructions[p];
                if (piece.OpCode == OpCode.Nop) continue;
                if (piece.IsCall || WritesRoot(piece)) break;
                long at = -1; int width = 0;
                if (piece is { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable mb, Index: null } pm, _] } && ReferenceEquals(mb, owner) && piece.NativeWriteSize > 0)
                { at = pm.Addend - field.Offset; width = piece.NativeWriteSize; }
                else if (piece is { OpCode: OpCode.Move, Operands: [FieldReference { Parent: not null } pf, _] } && Path(pf) is var (top, below)
                    && ReferenceEquals(top.Local, owner) && ReferenceEquals(top.Field, field.Field))
                { at = below; width = piece.NativeWriteSize > 0 ? piece.NativeWriteSize : Width(pf.Field.FieldType); }
                if (at < 0 || width <= 0 || piece.Operands.Count < 2)
                {
                    if (piece.Operands.Any(o => Mentions(o, owner))) break;
                    continue;
                }
                // the value: W.f itself, or (the pair projection of a 9..16-byte return) a chain of single-definition integer
                // widenings of a local read once from W.f - then the bytes past f in the piece must be W's padding
                var pieceValue = piece.Operands[1];
                for (var hop = 0; hop < 4 && pieceValue is LocalVariable chained && defs.GetValueOrDefault(chained) is [var chainDef]; hop++)
                {
                    if (chainDef is { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext toType, TypeAnalysisContext fromType, var narrower] }
                        && TypeSizes.IsScalarValueType(toType) && TypeSizes.IsScalarValueType(fromType)
                        && toType.FullName is not ("System.Single" or "System.Double") && fromType.FullName is not ("System.Single" or "System.Double")
                        && fromType.FullName is "System.Byte" or "System.UInt16" or "System.UInt32" or "System.Boolean" or "System.Char"
                        && TypeSizes.UnboxedSize(toType, 8) >= TypeSizes.UnboxedSize(fromType, 8)) { pieceValue = narrower; continue; }
                    if (chainDef is { OpCode: OpCode.Move, Operands: [_, var moved] } && moved is LocalVariable or FieldReference) { pieceValue = moved; continue; }
                    break;
                }
                // (gap-memory r29) or a local read as [R + at] of the piece's width where W is a copy of the struct local R made in the
                // same block as that read, nothing between the two writing R (IlcaNetSession.UpdateDispatchWorkerTh: `ldp x9, x8, [sp,
                // #0x48]` - W = root whole, x8 = [root + 8] - then static Result = W and [static + off + 8] = x8): the piece is W's bytes
                if (at >= 0 && width > 0 && at + width <= size && pieceValue is LocalVariable rawLocal
                    && defs.GetValueOrDefault(rawLocal) is [{ OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: LocalVariable rawBase, Index: null } rawMemory] } rawDefinition]
                    && rawMemory.Addend == at && rawDefinition.NativeReadSize == width && rawBase.Type is { IsValueType: true }
                    && defs.GetValueOrDefault(source) is [{ OpCode: OpCode.Move, Operands: [_, LocalVariable copied] } sourceDefinition] && ReferenceEquals(copied, rawBase)
                    && homes.TryGetValue(rawDefinition, out var rawHome) && homes.TryGetValue(sourceDefinition, out var sourceHome) && ReferenceEquals(rawHome, sourceHome)
                    && rawHome.Instructions.IndexOf(rawDefinition) is var ra && rawHome.Instructions.IndexOf(sourceDefinition) is var sa
                    && !rawHome.Instructions.Skip(Math.Min(ra, sa) + 1).Take(Math.Abs(ra - sa) - 1).Any(x => x.IsCall || WritesW(x, rawBase)))
                {
                    piece.OpCode = OpCode.Nop; piece.SetOperands(); piece.NativeWriteSize = 0; piece.NativeReadSize = 0;
                    count++;
                    continue;
                }
                // (a direct W.f read stands for the native load of W's own bytes at that offset: no padding condition)
                var paddingOk = pieceValue is FieldReference pv && Width(pv.Field.FieldType) is var pw && pw > 0
                    && (ReferenceEquals(pieceValue, piece.Operands[1]) || pw >= width || ConstantStoreLaneRecovery.LeafRanges(field.Field.FieldType) is { } wLeaves
                        && !wLeaves.Any(l => l.Offset < at + width && at + pw < l.Offset + l.Size));
                if (at < 0 || width <= 0 || at + width > size || !paddingOk
                    || pieceValue is not FieldReference vf || Path(vf) is not var (vtop, vbelow) || !Root(vtop.Local)
                    || vbelow + vtop.Offset != at || Width(vf.Field.FieldType) is var vw && vw > width)
                {
                    if (piece.Operands.Any(o => Mentions(o, owner))) break;
                    continue;
                }
                piece.OpCode = OpCode.Nop; piece.SetOperands(); piece.NativeWriteSize = 0; piece.NativeReadSize = 0;
                count++;
            }
        }
        return count;
    }

    // (gap-memory r21, battle start: SequenceSystem.SetupEnvironmentParam) A struct built in a frame slot S (`new BTLV_ENVIRONMENT_PARAM(
    // global)` through &S) and copied out to an object's struct field F of its type in raw 8-byte pieces (ldp/stp of the frame):
    // `[O + off(F) + k] = slot(S + k)` - the value a frame-slot local at S's offset + k that nothing defines (S's bytes the ctor
    // wrote), a local defined once as S whole (its first piece), or S.f with f at k. When the pieces cover every leaf byte of the
    // type once, all stand in one block with no call, no other access to O and no write of S between the first and the last, the
    // last becomes `O.F = S` and the others go.
    private static int FrameSlotPieceCopies(MethodAnalysisContext method, ISILControlFlowGraph graph)
    {
        var count = 0;
        var defs = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.ToList());
        static long? Frame(LocalVariable l) => l.Register.Name is { } n && n.StartsWith("stack_", System.StringComparison.Ordinal)
            && long.TryParse(n.AsSpan(6).TrimStart('-'), System.Globalization.NumberStyles.HexNumber, null, out var m) ? (n[6] == '-' ? -m : m) : null;
        static long ChainOffset(FieldReference f) { long total = 0; for (var link = f; link != null; link = link.Parent) total += link.Offset; return total; }
        foreach (var block in graph.Blocks)
        {
            // candidate pieces: stores into an object, each with (owner, absolute offset, width, S, k)
            var pieces = new List<(Instruction Store, LocalVariable Owner, long At, int Width, LocalVariable S, long K)>();
            foreach (var store in block.Instructions)
            {
                if (store is not { OpCode: OpCode.Move, Operands: [var target, var storedValue] }) continue;
                LocalVariable? owner = null; long at = -1; int width = 0;
                if (target is MemoryOperand { Base: LocalVariable { Type: { IsValueType: false } } mb, Index: null } mt && store.NativeWriteSize > 0)
                { owner = mb; at = mt.Addend; width = store.NativeWriteSize; }
                else if (target is FieldReference tf && RootOf(tf) is { Type: { IsValueType: false } } fr)
                { owner = fr; at = ChainOffset(tf); width = store.NativeWriteSize > 0 ? store.NativeWriteSize : Width(tf.Field.FieldType); }
                if (owner == null || width <= 0) continue;
                LocalVariable? s = null; long k = -1;
                if (storedValue is FieldReference { Parent: null, Local: { Type: { IsValueType: true } } direct } directField && Frame(direct) != null)
                { pieces.Add((store, owner, at, width, direct, directField.Offset)); continue; }
                if (storedValue is not LocalVariable value) continue;
                if (defs.GetValueOrDefault(value) is [{ OpCode: OpCode.Move, Operands: [_, LocalVariable { Type: { IsValueType: true } } whole] }]
                    && Frame(whole) != null) { s = whole; k = 0; }
                else if (defs.GetValueOrDefault(value) is [{ OpCode: OpCode.Move, Operands: [_, FieldReference { Parent: null, Local: { Type: { IsValueType: true } } fs } ff] }]
                    && Frame(fs) != null) { s = fs; k = ff.Offset; }
                else if (!defs.ContainsKey(value) && Frame(value) is { } slot) { s = value; k = slot; }   // resolved below against S
                if (s == null) continue;
                pieces.Add((store, owner, at, width, s, k));
            }
            // group by owner; S = the struct-typed frame local among them
            foreach (var group in pieces.GroupBy(p => p.Owner))
            {
                var structs = group.Select(p => p.S).Where(l => l.Type is { IsValueType: true, IsEnumType: false } t && !TypeSizes.IsScalarValueType(t)).Distinct().ToList();
                if (structs is not [var s] || Frame(s) is not { } frameS || s.Type is not { } type || type.HasAnyGenericParameters() || type is GenericInstanceTypeAnalysisContext) continue;
                var size = TypeSizes.UnboxedSize(type, 8);
                var mine = new List<(Instruction Store, long At, int Width, long K)>();
                foreach (var p in group)
                {
                    var k = ReferenceEquals(p.S, s) ? p.K : Frame(p.S) is { } slot && p.S.Type is not { IsValueType: true, IsEnumType: false } ? slot - frameS : -1;
                    if (k < 0 || k + p.Width > size) continue;
                    mine.Add((p.Store, p.At, p.Width, k));
                }
                if (mine.Count < 2) continue;
                var bases = mine.Select(p => p.At - p.K).Distinct().ToList();
                if (bases is not [var fieldAt]) continue;
                FieldAnalysisContext? field = null;
                for (var t = group.Key.Type; t != null && field == null; t = t.BaseType)
                    field = t.Fields.FirstOrDefault(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0 && f.Offset == fieldAt
                        && TrivialConstructorRecovery.SameType(f.FieldType, type));
                if (field == null || ConstantStoreLaneRecovery.LeafRanges(type) is not { Count: > 0 } leaves) continue;
                var covered = new int[size];
                foreach (var p in mine) for (var b = p.K; b < p.K + p.Width; b++) covered[b]++;
                if (covered.Any(n => n > 1) || leaves.Any(l => Enumerable.Range((int)l.Offset, (int)l.Size).Any(b => b >= size || covered[b] == 0))) continue;
                var positions = mine.Select(p => block.Instructions.IndexOf(p.Store)).ToList();
                int first = positions.Min(), last = positions.Max();
                var quiet = true;
                for (var x = first; x <= last && quiet; x++)
                {
                    var i = block.Instructions[x];
                    if (mine.Any(p => ReferenceEquals(p.Store, i))) continue;
                    if (i.IsCall || i.OpCode is OpCode.IndirectCall or OpCode.Invalid or OpCode.NotImplemented
                        || i.Operands.Any(o => Mentions(o, group.Key)) || i.Destination != null && Mentions(i.Destination, s)
                        || i.Operands.Any(o => o is AddressOf a && Mentions(a.Target, s))) quiet = false;
                }
                // the frame-slot values: never defined (pure reads of S's bytes)
                if (!quiet) continue;
                var lastStore = block.Instructions[last];
                foreach (var p in mine)
                    if (!ReferenceEquals(p.Store, lastStore)) { p.Store.OpCode = OpCode.Nop; p.Store.SetOperands(); p.Store.NativeWriteSize = 0; p.Store.NativeReadSize = 0; }
                lastStore.SetOperands(new FieldReference(field, group.Key, field.Offset), s);
                lastStore.NativeWriteSize = 0; lastStore.NativeReadSize = 0;
                count++;
            }
        }
        if (count > 0) DeadCodeEliminator.Run(method);
        return count;
    }

    // (gap-battleui r2, BUISituationDetail.SetFieldStatus) a struct local D written by a raw piece `D = t` (t an 8-byte register piece
    // of S: `ldp x8, x10, [sp, #0x18]; stp x8, x10, [sp, #0x38]` of a 24-byte ValueTuple) and then, in the same block, written WHOLE
    // (`D = S`, the copy recovery made of the pieces) with nothing between reading D: the piece store is dead, and so is the piece
    // read t when nothing else reads t (an untyped piece of a struct is invalid IL: "stores V into a O local").
    private static int OverwrittenPieceStores(ISILControlFlowGraph graph)
    {
        var count = 0;
        foreach (var block in graph.Blocks)
        for (var k = 0; k < block.Instructions.Count; k++)
        {
            if (block.Instructions[k] is not { OpCode: OpCode.Move, NativeWriteSize: > 0 and var pieceWidth, Operands: [LocalVariable { Type: { IsValueType: true } dType } d, LocalVariable t] } piece
                || TypeSizes.IsScalarValueType(dType) || dType.IsEnumType) continue;
            var size = Width(dType) is var w and > 0 ? w : ClosedGenericValueLayout.LayoutFields(dType, 8)?.Size ?? 0;
            if (size <= 0 || pieceWidth >= size) continue;
            Instruction? whole = null;
            for (var j = k + 1; j < block.Instructions.Count; j++)
            {
                var x = block.Instructions[j];
                if (x.OpCode == OpCode.Nop) continue;
                if (x is { OpCode: OpCode.Move, NativeWriteSize: 0, Operands: [LocalVariable written, var source] } && ReferenceEquals(written, d) && !Mentions(source, d)) whole = x;
                else if (x is { OpCode: OpCode.Move, Operands: [LocalVariable other, var value] } && !ReferenceEquals(other, d) && !Mentions(value, d)) continue;
                break;
            }
            if (whole == null) continue;
            piece.OpCode = OpCode.Nop; piece.SetOperands(); piece.NativeReadSize = piece.NativeWriteSize = 0;
            count++;
            // the piece read, when this store was its only use
            if (!graph.Instructions.Any(i => i.Operands.Skip(i.Destination != null ? 1 : 0).Any(o => Mentions(o, t))))
                foreach (var read in graph.Instructions.Where(i => i is { OpCode: OpCode.Move } && ReferenceEquals(i.Destination, t)).ToList())
                { read.OpCode = OpCode.Nop; read.SetOperands(); read.NativeReadSize = read.NativeWriteSize = 0; }
        }
        return count;
    }

    private static LocalVariable RootOf(FieldReference f) { while (f.Parent != null) f = f.Parent; return f.Local; }

    // (gap-memory r18, e2e boot: AnimationPlayer.InitializePlayables) A struct returned in x0:x1 (AnimationLayerMixerPlayable.Create)
    // stored into a frame struct of its type with `stp x0, x1, [sp]`: the call's whole value W was named as the store of the slot's
    // first leaf (`D.m_Handle.m_Handle = W` - a 16-byte struct into an IntPtr) and the second register as (ulong)W.m_Handle.m_Version
    // into [D + 8]. When the first store writes W (typed exactly D's struct type) at D's offset 0 and every other byte of D is written,
    // in the same block, by pieces whose values are W's own fields at the same offsets (zero-extended: a leaf plus its padding), the
    // stores are `D = W`.
    private static int SplitWholeValueStores(ISILControlFlowGraph graph, Dictionary<LocalVariable, List<Instruction>> defs)
    {
        var count = 0;
        foreach (var block in graph.Blocks)
        foreach (var first in block.Instructions.ToArray())
        {
            if (first is not { OpCode: OpCode.Move, Operands: [FieldReference head, LocalVariable { Type: { IsValueType: true, IsEnumType: false } wholeType } whole] }
                || TypeSizes.IsScalarValueType(wholeType) || first.NativeWriteSize is not (4 or 8)) continue;
            // the struct the stores fill: a struct LOCAL of W's type (the chain's root local, the chain starting at its offset 0), or
            // a field of W's type directly on an object (this._layerClipPlayable - the chain starting at that field's offset 0)
            if (TrivialConstructorRecovery.SameType(head.Field.FieldType, wholeType)) continue;
            IOperand? destinationOperand = null; LocalVariable? pieceBase = null; long baseOffset = 0;
            long inside = 0;   // the head's offset inside the links walked so far
            for (var link = head; link != null; link = link.Parent)
            {
                if (!ReferenceEquals(link, head) && TrivialConstructorRecovery.SameType(link.Field.FieldType, wholeType))
                {
                    if (inside == 0 && link.Parent == null && !link.Field.IsStatic && link.Local.Type is { IsValueType: false })
                    { destinationOperand = link; pieceBase = link.Local; baseOffset = link.Offset; }
                    break;
                }
                inside += link.Offset;
                if (link.Parent == null && inside == 0 && link.Local.Type is { } dType && TrivialConstructorRecovery.SameType(dType, wholeType))
                { destinationOperand = link.Local; pieceBase = link.Local; baseOffset = 0; }
            }
            if (destinationOperand == null || pieceBase == null) continue;
            var destination = pieceBase;
            var size = wholeType is GenericInstanceTypeAnalysisContext ? ClosedGenericValueLayout.TryGet(wholeType, 8)?.Size ?? 0 : TypeSizes.UnboxedSize(wholeType, 8);
            if (size <= first.NativeWriteSize || size > 32) continue;
            var covered = new bool[size];
            for (var b = 0; b < first.NativeWriteSize; b++) covered[b] = true;
            var pieces = new List<Instruction>();
            foreach (var piece in block.Instructions)
            {
                if (ReferenceEquals(piece, first) || piece is not { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable b, Index: null } m, LocalVariable value] }
                    || !ReferenceEquals(b, destination) || piece.NativeWriteSize is not (1 or 2 or 4 or 8) || m.Addend - baseOffset < first.NativeWriteSize
                    || m.Addend - baseOffset + piece.NativeWriteSize > size) continue;
                // the value: W's field at that offset, possibly zero-extended (through NumericConverts of single definitions)
                var v = value; var hops = 0;
                Instruction? d = null;
                while (hops++ < 4 && defs.TryGetValue(v, out var vd) && vd is [var only])
                {
                    d = only;
                    if (only is { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext { FullName: "System.UInt64" or "System.UInt32" or "System.UInt16" }, _, LocalVariable inner] })
                    { v = inner; continue; }
                    break;
                }
                if (d is not { OpCode: OpCode.Move, Operands: [_, FieldReference leaf] }) continue;
                var leafRoot = leaf; long leafAt = 0;
                while (leafRoot.Parent != null) { leafAt += leafRoot.Offset; leafRoot = leafRoot.Parent; }
                leafAt += leafRoot.Offset;
                if (!ReferenceEquals(leafRoot.Local, whole) || leafAt != m.Addend - baseOffset) continue;
                for (var k = m.Addend - baseOffset; k < m.Addend - baseOffset + piece.NativeWriteSize; k++) covered[k] = true;
                pieces.Add(piece);
            }
            // every byte that holds a field (padding may stay uncovered)
            if (AddressedStackFieldStoreRecovery.Layout(wholeType) is not { } layout
                || layout.Leaves.Any(l => Enumerable.Range((int)l.Offset, (int)l.Size).Any(k => k >= size || !covered[k]))) continue;
            first.SetOperands(destinationOperand, whole);
            first.NativeWriteSize = 0;
            foreach (var piece in pieces) { piece.OpCode = OpCode.Nop; piece.SetOperands(); piece.NativeWriteSize = 0; }
            count++;
        }
        return count;
    }

    private static bool Mentions(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        MemoryOperand m => m.Base is { } b && Mentions(b, local) || m.Index is { } x && Mentions(x, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Mentions(f.Parent, local),
        AddressOf a => Mentions(a.Target, local),
        ArrayAccess a => ReferenceEquals(a.Array, local) || Mentions(a.Index, local),
        _ => false,
    };

    private static int Width(TypeAnalysisContext type)
        => !type.IsValueType ? 8 : (int)TypeSizes.UnboxedSize(type.IsEnumType ? type.EnumUnderlyingType ?? type : type, 8);

    // the read takes bytes [at, at + width) of field F of the same object
    private static bool SameBytes(Instruction read, FieldReference field, long at, int width)
    {
        if (read is { OpCode: OpCode.Move, Operands: [_, FieldReference { Parent: { } parent } inner] }
            && parent.Parent == null && ReferenceEquals(parent.Field, field.Field) && ReferenceEquals(parent.Local, field.Local)
            && inner.Offset == at && Width(inner.Field.FieldType) == width) return true;
        return read is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: LocalVariable b, Index: null } m] }
            && ReferenceEquals(b, field.Local) && m.Addend == field.Offset + at && read.NativeReadSize == width;
    }

    // nothing between the two reads writes memory, a field or calls
    private static bool Quiet(Block block, Instruction a, Instruction b)
    {
        int i = block.Instructions.IndexOf(a), j = block.Instructions.IndexOf(b);
        if (i < 0 || j < 0) return false;
        for (var k = System.Math.Min(i, j) + 1; k < System.Math.Max(i, j); k++)
        {
            var x = block.Instructions[k];
            if (x.IsCall || x.OpCode is OpCode.IndirectCall or OpCode.Invalid or OpCode.NotImplemented) return false;
            if (x.Operands.Count > 0 && x.Operands[0] is MemoryOperand or FieldReference or ArrayAccess && x.Destination == null) return false;
        }
        return true;
    }
}
