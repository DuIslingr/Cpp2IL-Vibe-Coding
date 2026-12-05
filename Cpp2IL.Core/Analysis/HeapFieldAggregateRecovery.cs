using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-e2e) Struct fields of an object written as raw bytes:
// 1. memset(&obj.f, 0, n) over whole fields (PlayerWork.Initialization: `_saveData.playerData = new PLAYER_DATA();
//    _saveData.zukanData = new ZUKAN_WORK();` is ONE 400-byte memset at this+0xA8): when [c, c+n) is exactly a run of whole
//    (possibly nested) value-type or scalar fields - padding between them aside - and the call's result is unused, each field in
//    turn is set to its default, in address order. A range cutting a field, a reference field outside a struct, a value
//    other than 0: left as it was ("Method not found").
// 2. A struct returned in a register pair stored into a struct field in pieces (`_saveData.topMenuData = TopMenuWork.Create()`:
//    str x0, [this, #0x240] (the reference first field, barriered) and str x1, [this, #0x248] (the rest)): the first store
//    is lifted as the whole struct local S written into its own offset-0 field, the second as a raw store of a lane read from
//    S.g (through widenings). When, in one block with no call between, the pieces cover every field of the parent and come
//    from that one S, unchanged between, they are `obj.parent = S`.
public static class HeapFieldAggregateRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var count = Memsets(method, graph) + PairStores(graph) + StackCopies(method, graph) + SoleFieldStores(graph);
        if (count > 0) DeadCodeEliminator.Run(graph);
        return count;
    }

    private static long Start(FieldReference field)
    {
        long start = 0;
        for (var level = field; level != null; level = level.Parent) start += level.Offset;
        return start;
    }

    private static IEnumerable<FieldReference> Chain(FieldReference f) { for (var l = f; l != null; l = l.Parent) yield return l; }

    private static long Size(TypeAnalysisContext type) => type.IsValueType ? TypeSizes.UnboxedSize(type, 8) : 8;

    private static bool ObjectRoot(LocalVariable local) => local.Type is { IsValueType: false } t
        && t is not (SzArrayTypeAnalysisContext or ByRefTypeAnalysisContext or PointerTypeAnalysisContext or RuntimeClassTypeAnalysisContext
            or StaticFieldStorageTypeAnalysisContext);

    // ---- 1. memset over whole fields ----

    private static int Memsets(MethodAnalysisContext method, Graphs.ISILControlFlowGraph graph)
    {
        var memsets = NativeImportRecovery.AddressesNamed("memset").ToHashSet();
        if (memsets.Count == 0) return 0;
        var all = graph.Instructions.ToList();
        var definitions = all.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.ToList());
        var count = 0;
        foreach (var block in graph.Blocks)
        foreach (var call in block.Instructions.ToArray())
        {
            if (call.OpCode is not (OpCode.Call or OpCode.CallVoid) || call.Operands.Count < 4 || call.Operands[0] is not Immediate target
                || !memsets.Contains(target.UnsignedValue)) continue;
            var first = call.OpCode == OpCode.Call ? 2 : 1;
            if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_ANALYSIS_RVAS")?.Contains(method.UnderlyingPointer.ToString("X")) == true)
                System.Console.Error.WriteLine($"HeapFieldMemset {call}: cover {(call.Operands[first] is LocalVariable a0 && definitions.TryGetValue(a0, out var ad) ? string.Join(";", ad) : "?")}");
            if (call.Operands.Count < first + 3 || call.Operands[first + 1] is not Immediate { Value: 0 }
                || call.Operands[first + 2] is not Immediate { Value: > 0 and <= 1 << 16 } bytes
                || call.Operands[first] is not LocalVariable address
                || !definitions.TryGetValue(address, out var addressDefinitions)
                || addressDefinitions is not [{ OpCode: OpCode.Add, Operands: [_, LocalVariable root, Immediate { Value: > 0 } at] }]
                || !ObjectRoot(root)
                || definitions.TryGetValue(root, out var rootDefinitions) && rootDefinitions.Count != 1 && !root.IsThis) continue;
            // the result (x0 = dst) unused
            if (call.OpCode == OpCode.Call && call.Operands[1] is LocalVariable result
                && all.Any(i => !ReferenceEquals(i, call) && i.Operands.Any(o => Mentions(o, result)))) continue;
            var fields = Cover(method, root.Type!, root, at.Value, at.Value + bytes.Value);
            if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_ANALYSIS_RVAS")?.Contains(method.UnderlyingPointer.ToString("X")) == true)
                System.Console.Error.WriteLine($"HeapFieldMemset cover: {(fields == null ? "null" : string.Join(", ", fields))}");
            if (fields is not { Count: > 0 }) continue;
            var stores = fields.Select(f => new Instruction(call.Index, OpCode.Move, f,
                    f.Field.FieldType.IsValueType && !TypeSizes.IsScalarValueType(f.Field.FieldType) ? new DefaultStructValue(f.Field.FieldType) : new Immediate(0))
                { NativeAddress = call.NativeAddress }).ToList();
            foreach (var store in stores.Where(s => s.Operands[1] is Immediate)) store.NativeWriteSize = (int)Size(((FieldReference)store.Operands[0]).Field.FieldType);
            var position = block.Instructions.IndexOf(call);
            block.Instructions.RemoveAt(position);
            block.Instructions.InsertRange(position, stores);
            foreach (var branch in graph.Instructions)
                for (var s = 0; s < branch.Operands.Count; s++)
                    if (ReferenceEquals(branch.Operands[s], call)) branch.SetOperand(s, stores[0]);
            block.CalculateBlockType();
            count++;
        }
        return count;
    }

    // the whole fields that exactly tile [start, end) of an object of `owner` (gaps only where no field lies), outermost first
    private static List<FieldReference>? Cover(MethodAnalysisContext method, TypeAnalysisContext owner, LocalVariable root, long start, long end)
    {
        var result = new List<FieldReference>();
        for (var p = start; p < end;)
        {
            FieldReference? leaf = null;
            foreach (var width in new[] { 1, 2, 4, 8 })
                if ((leaf = NestedFieldAccess.FindAddress(owner, root, p, width, method)) != null) break;
            if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_COVER") == "1")
                System.Console.Error.WriteLine($"  cover p={p:X} leaf={leaf} starts={(leaf == null ? "" : string.Join("|", Chain(leaf).Select(l => Start(l).ToString("X") + ":" + Size(l.Field.FieldType))))}");
            if (leaf == null)
            {
                // padding: no field may contain p (a field we could not name there refuses)
                if (Contains(owner, p)) return null;
                p++;
                continue;
            }
            FieldReference? chosen = null;
            for (var level = leaf; level != null; level = level.Parent)
                if (Start(level) == p && p + Size(level.Field.FieldType) <= end) chosen = level;
            if (chosen == null) return null;
            // a reference directly on the object: a null store, not a default struct - refused (rare; keep the proof small)
            if (!chosen.Field.FieldType.IsValueType) return null;
            result.Add(chosen);
            p += Size(chosen.Field.FieldType);
        }
        return result;
    }

    // whether any instance field of the class (or its bases) spans byte p
    private static bool Contains(TypeAnalysisContext owner, long p)
    {
        for (var type = owner; type != null; type = type.BaseType)
            if (type.Fields.Any(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0 && f.Offset >= 0
                    && f.Offset <= p && p < f.Offset + Size(f.FieldType)))
                return true;
        return false;
    }

    private static bool Mentions(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        MemoryOperand m => m.Base is LocalVariable b && ReferenceEquals(b, local) || m.Index is LocalVariable x && ReferenceEquals(x, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Mentions(f.Parent, local),
        AddressOf a => Mentions(a.Target, local),
        ArrayAccess a => ReferenceEquals(a.Array, local) || Mentions(a.Index, local),
        ArrayLength a => ReferenceEquals(a.Array, local),
        _ => false,
    };

    // ---- 3. a stack struct local copied into a struct field in native pieces ----
    // (`_saveData.player_save_data = new PLAYER_SAVE_DATA(0)`: the constructor fills the frame slot sp+0x60, then ldp/str pairs copy
    // its 0x7C bytes to this+0x2B0.. - the IR names some loads as split slot locals (stack_-A8), some as S's fields, one as a
    // forwarded stale zero). The proof is the NATIVE code: each store of the run writes a register that the nearest earlier
    // instruction writing it loaded from [sp + off] with the same width (no call, branch or sp store between), and off - (the
    // slot of S) equals the store's offset - the field's: together the stores cover every leaf byte of the field's type, which
    // is S's type. Then the run is `obj.f = S` at its last store. S is the one local of that struct type living in that slot.

    private static int StackCopies(MethodAnalysisContext method, Graphs.ISILControlFlowGraph graph)
    {
        var binary = method.AppContext.Binary;
        if (method.AppContext.InstructionSet is not InstructionSets.NewArmV8InstructionSet || method.UnderlyingPointer == 0) return 0;
        uint Word(ulong address) => binary.TryMapVirtualAddressToRaw(address, out _) ? unchecked((uint)binary.ReadPointerAtVirtualAddress(address)) : 0;
        if (FrameSize(Word, method.UnderlyingPointer) is not { } frame) return 0;
        // struct locals by frame slot (the slot name is the offset from the entry sp)
        var bySlot = method.Locals.Where(l => l.Type is { IsValueType: true, IsEnumType: false } t && !TypeSizes.IsScalarValueType(t)
                && !t.HasAnyGenericParameters() && t is not GenericInstanceTypeAnalysisContext
                && l.Register.Name.StartsWith("stack_-", System.StringComparison.Ordinal))
            .GroupBy(l => l.Register.Name).ToDictionary(g => g.Key, g => g.ToList());
        var count = 0;
        foreach (var block in graph.Blocks)
        {
            // native store -> (root, store offset, width, sp offset of the bytes it copies)
            var pieces = new List<(Instruction Store, LocalVariable Root, long At, int Width, long Sp)>();
            foreach (var store in block.Instructions)
            {
                if (store.OpCode != OpCode.Move || store.Operands.Count != 2 || store.NativeAddress == 0 || store.NativeWriteSize is not (1 or 2 or 4 or 8)) continue;
                LocalVariable? root = null; long at = 0;
                if (store.Operands[0] is MemoryOperand { Base: LocalVariable r, Index: null } m) { root = r; at = m.Addend; }
                else if (store.Operands[0] is FieldReference f && Chain(f).Last() is { } top && !top.Field.IsStatic) { root = top.Local; at = Start(f); }
                if (root == null || !ObjectRoot(root)) continue;
                // (gap-battlelogic) the second store of one native STP: the earlier piece of the block at the same address is its first
                var secondOfPair = pieces.Any(p => p.Store.NativeAddress == store.NativeAddress)
                    || block.Instructions.TakeWhile(i => !ReferenceEquals(i, store)).Any(i => i.NativeAddress == store.NativeAddress
                        && i.OpCode == OpCode.Move && i.Destination is not LocalVariable && i.NativeWriteSize == store.NativeWriteSize);
                if (NativeSlotCopy(Word, store.NativeAddress, store.NativeWriteSize, secondOfPair) is not { } sp) continue;
                pieces.Add((store, root, at, store.NativeWriteSize, sp));
            }
            if (pieces.Count < 2) continue;
            var firstPiece = pieces.Min(p => block.Instructions.IndexOf(p.Store));
            foreach (var (slotName, locals) in bySlot)
            {
                // (gap-battlelogic) the slot's value S: the local the block last defined in that slot before the pieces (a call's hidden
                // return buffer, a copy), else the slot's one local when something defines it (or takes its address) at all - a split
                // piece local of a wider buffer that nothing writes (stack_-D0 inside get_ugSaveData's buffer at stack_-120) is no S
                LocalVariable? local = null;
                for (var x = firstPiece - 1; x >= 0 && local == null; x--)
                    if (block.Instructions[x].Destination is LocalVariable written && written.Register.Name == slotName)
                    {
                        if (!locals.Contains(written)) goto nextSlot;
                        local = written;
                    }
                if (local == null)
                {
                    if (locals.Count != 1) continue;
                    var only = locals[0];
                    if (!graph.Instructions.Any(i => ReferenceEquals(i.Destination, only) || i.Operands.Any(o => o is AddressOf { Target: LocalVariable t } && ReferenceEquals(t, only))))
                        continue;
                    local = only;
                }
                var type = local.Type!;
                var size = TypeSizes.UnboxedSize(type, 8);
                if (size <= 8 || !long.TryParse(slotName.Substring("stack_-".Length), System.Globalization.NumberStyles.HexNumber, null, out var below)) continue;
                var slot = frame - below;
                var mine = pieces.Where(p => p.Sp >= slot && p.Sp + p.Width <= slot + size).ToList();
                if (mine.Count < 2) continue;
                // one destination: one root, one field start
                var d0s = mine.Select(p => (p.Root, D0: p.At - (p.Sp - slot))).Distinct().ToList();
                if (d0s.Count != 1) continue;
                var (root, d0) = d0s[0];
                // the copied value: S itself, or (gap-battlelogic) a struct field nested in S at R covering every piece
                // (`UgFieldManager.Instance.nowBaseModel = PlayerWork.ugSaveData.ugRecord.myBase`: get_ugSaveData's hidden return
                // buffer at sp+0x30, its 0x20-byte myBase at +0x50 copied to obj+0xA0 in four pieces - BattleProc.FinalizeCoroutine)
                IOperand source = local; var copied = type; long r = 0;
                if (NestedFieldAccess.FindAddress(root.Type!, root, d0, (int)size, method) is not { } target
                    || Start(target) != d0 || !TrivialConstructorRecovery.SameType(target.Field.FieldType, type))
                {
                    var minRel = mine.Min(p => p.Sp - slot); var endRel = mine.Max(p => p.Sp - slot + p.Width);
                    if (NestedFieldAccess.FindAddress(type, local, minRel, (int)(endRel - minRel), method) is not { } nested
                        || nested.Field.FieldType is not { IsValueType: true, IsEnumType: false } nestedType || TypeSizes.IsScalarValueType(nestedType)
                        || nestedType.HasAnyGenericParameters() || nestedType is GenericInstanceTypeAnalysisContext
                        || Start(nested) > minRel || Start(nested) + TypeSizes.UnboxedSize(nestedType, 8) < endRel) continue;
                    r = Start(nested);
                    if (NestedFieldAccess.FindAddress(root.Type!, root, d0 + r, (int)TypeSizes.UnboxedSize(nestedType, 8), method) is not { } nestedTarget
                        || Start(nestedTarget) != d0 + r || !TrivialConstructorRecovery.SameType(nestedTarget.Field.FieldType, nestedType)) continue;
                    target = nestedTarget; source = nested; copied = nestedType;
                }
                if (ConstantStoreLaneRecovery.LeafRanges(copied) is not { } leaves
                    || leaves.Any(l => !mine.Any(p => p.Sp - slot - r <= l.Offset && l.Offset + l.Size <= p.Sp - slot - r + p.Width))) continue;
                // (a nested copy: every piece inside that field)
                if (r != 0 || !ReferenceEquals(source, local))
                    if (mine.Any(p => p.Sp - slot < r || p.Sp - slot + p.Width > r + TypeSizes.UnboxedSize(copied, 8))) continue;
                // in IR order: nothing between the first and last piece calls, branches, writes the local or another piece of its slot,
                // or touches the destination other than the pieces
                var positions = mine.Select(p => block.Instructions.IndexOf(p.Store)).OrderBy(x => x).ToList();
                var set = mine.Select(p => p.Store).ToHashSet();
                var clean = true;
                for (var x = positions[0]; x <= positions[^1] && clean; x++)
                {
                    var i = block.Instructions[x];
                    if (set.Contains(i)) continue;
                    if (i.IsCall || i.OpCode is OpCode.Return or OpCode.Jump or OpCode.ConditionalJump) clean = false;
                    else if (i.Destination is LocalVariable d && (ReferenceEquals(d, local) || d.Register.Name.StartsWith("stack_-", System.StringComparison.Ordinal))) clean = false;
                    else if (i.Destination is { } dest && Mentions(dest, root)) clean = false;
                }
                if (!clean) continue;
                var last = block.Instructions[positions[^1]];
                foreach (var p in mine.Where(p => !ReferenceEquals(p.Store, last))) { p.Store.OpCode = OpCode.Nop; p.Store.SetOperands(); p.Store.NativeWriteSize = 0; }
                last.SetOperands(target, source);
                last.NativeWriteSize = 0;
                pieces.RemoveAll(p => set.Contains(p.Store));
                count++;
                nextSlot: ;
            }
        }
        return count;
    }

    // the frame below the entry sp after the prologue: `sub sp, sp, #n` and pre-indexed `stp/str ..., [sp, #-n]!` in the first instructions
    private static long? FrameSize(System.Func<ulong, uint> word, ulong entry)
    {
        long frame = 0;
        for (var n = 0; n < 6; n++)
        {
            var w = word(entry + (ulong)(4 * n));
            if ((w & 0xFF8003FF) == 0xD10003FF) frame += ((w >> 10) & 0xFFF) << (((w >> 22) & 1) == 1 ? 12 : 0);       // sub sp, sp, #imm
            else if ((w & 0x7FC003E0) == 0x298003E0 || (w & 0xFFC003E0) == 0xA98003E0 || (w & 0xFFC003E0) == 0x6D8003E0)  // stp ..., [sp, #-n]!
                frame -= SignExtend((w >> 15) & 0x7F, 7) * ((w & 0x80000000) != 0 ? 8 : 4);
            else if ((w & 0xFFE00FE0) == 0xF8000FE0 || (w & 0xFFE00FE0) == 0xFC000FE0)                                      // str x/d, [sp, #-n]!
                frame -= SignExtend((w >> 12) & 0x1FF, 9);
        }
        return frame > 0 ? frame : null;
    }

    private static long SignExtend(long value, int bits) => (value ^ (1L << (bits - 1))) - (1L << (bits - 1));

    // a store [Xn, #imm] of register Rt (not xzr), the nearest earlier write of which (within 24 instructions, no call / branch /
    // store to sp between) loads it from [sp, #off] with the same width: off
    private static long? NativeSlotCopy(System.Func<ulong, uint> word, ulong address, int width, bool secondOfPair = false)
    {
        var w = word(address);
        int rt; int size;
        if ((w & 0x3FC00000) == 0x39000000) { size = 1 << (int)(w >> 30); rt = (int)(w & 31); }          // STR(B/H/W/X) unsigned imm
        else if ((w & 0x3FE00C00) == 0x38000000) { size = 1 << (int)(w >> 30); rt = (int)(w & 31); }     // STUR
        // (gap-battlelogic) STR pre-index (str x11, [x19, #0xb0]!) and STP signed offset / pre-index of 32/64-bit registers (each
        // half its own piece: the first IR store of the pair is Rt, the second Rt2)
        else if ((w & 0x3FE00C00) == 0x38000C00 && ((w >> 5) & 31) != 31) { size = 1 << (int)(w >> 30); rt = (int)(w & 31); }
        else if ((w & 0x7FC00000) is 0x29000000 or 0x29800000 && ((w >> 5) & 31) != 31)
        { size = (w & 0x80000000) != 0 ? 8 : 4; rt = (int)(secondOfPair ? (w >> 10) & 31 : w & 31); }
        else return null;
        if (rt == 31 || size != width) return null;
        var spStores = new List<(long Offset, long Size)>();
        for (var n = 1; n <= 24; n++)
        {
            var at = address - (ulong)(4 * n);
            var v = word(at);
            if ((v & 0xFC000000) is 0x94000000 or 0x14000000 || (v & 0xFF000010) == 0x54000000 || (v & 0x7E000000) == 0x34000000
                || (v & 0x7E000000) == 0x36000000 || (v & 0xFFFFFC1F) == 0xD61F0000 || (v & 0xFFFFFC1F) == 0xD63F0000) return null;  // bl/b/b.cond/cbz/tbz/br/blr
            // a store with base sp between the load and the store: the slot may have changed - (gap-battlelogic) unless it is a plain
            // integer STR / STUR / STP at a known offset that does not touch the loaded bytes (checked once the load is found)
            if (((v & 0x3FC00000) == 0x39000000 || (v & 0x3FE00C00) == 0x38000000 || (v & 0x7FC00000) == 0x29000000 || (v & 0x7FC00000) == 0x29800000
                    || (v & 0xFFC00000) == 0xA9000000 || (v & 0xFFC00000) == 0xA9800000) && ((v >> 5) & 31) == 31)
            {
                if ((v & 0x3FC00000) == 0x39000000) spStores.Add((((v >> 10) & 0xFFF) << (int)(v >> 30), 1L << (int)(v >> 30)));
                else if ((v & 0x3FE00C00) == 0x38000000) spStores.Add((SignExtend((v >> 12) & 0x1FF, 9), 1L << (int)(v >> 30)));
                else if ((v & 0x7FC00000) == 0x29000000) { var ps = (v & 0x80000000) != 0 ? 8 : 4; spStores.Add((SignExtend((v >> 15) & 0x7F, 7) * ps, 2 * ps)); }
                else return null;   // a pre-indexed store moves sp
                continue;
            }
            bool Untouched(long offset) => !spStores.Any(st => st.Offset < offset + size && offset < st.Offset + st.Size);
            // LDR (unsigned imm) / LDUR of rt
            if (((v & 0x3FC00000) == 0x39400000 || (v & 0x3FE00C00) == 0x38400000) && (v & 31) == rt)
            {
                if (((v >> 5) & 31) != 31 || 1 << (int)(v >> 30) != size) return null;
                var loaded = (v & 0x3FC00000) == 0x39400000 ? ((v >> 10) & 0xFFF) * size : SignExtend((v >> 12) & 0x1FF, 9);
                return Untouched(loaded) ? loaded : null;
            }
            // LDP (signed offset) 32/64 with rt as either register
            if ((v & 0x7FC00000) == 0x29400000)
            {
                var pairSize = (v & 0x80000000) != 0 ? 8 : 4;
                var rt1 = (int)(v & 31); var rt2 = (int)((v >> 10) & 31);
                if (rt1 != rt && rt2 != rt) goto other;
                if (((v >> 5) & 31) != 31 || pairSize != size) return null;
                var offset = SignExtend((v >> 15) & 0x7F, 7) * pairSize;
                var loaded = rt == rt1 ? offset : offset + pairSize;
                return Untouched(loaded) ? loaded : null;
            }
            other:
            // any other instruction writing rt (data processing: Rd = bits 0-4 for most encodings) - refuse conservatively when the
            // low five bits name rt and it is not a store
            if ((v & 31) == rt && !((v & 0x3FC00000) == 0x39000000 || (v & 0x3FE00C00) == 0x38000000 || (v & 0x7FC00000) == 0x29000000)) return null;
        }
        return null;
    }

    // ---- 4. a store into a one-field struct of a value of its field's type ----
    // (`_saveData.fieldObj_Save.fldobj_sv = new FIELD_OBJ_SAVE_DATA[1000]`: _FIELDOBJ_SAVE has the one field fldobj_sv, as wide as
    // the struct, so the 8-byte store resolved to the struct and stored an array into it - verify: stores O into a V field)
    private static int SoleFieldStores(Graphs.ISILControlFlowGraph graph)
    {
        var count = 0;
        foreach (var store in graph.Instructions)
        {
            if (store is not { OpCode: OpCode.Move, Operands: [FieldReference { Field.FieldType: { IsValueType: true, IsEnumType: false } structType } target, LocalVariable { Type: { } valueType }] }
                || TypeSizes.IsScalarValueType(structType) || structType.HasAnyGenericParameters() || structType is GenericInstanceTypeAnalysisContext
                || TrivialConstructorRecovery.SameType(valueType, structType)) continue;
            var fields = structType.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0).ToList();
            if (fields is not [var only] || only.Offset != 0 || Size(only.FieldType) != TypeSizes.UnboxedSize(structType, 8)) continue;
            // the value is of the field's type: the same type, or a reference type stored into a reference field of a compatible
            // array / class type (exactly the same element type for arrays)
            if (!(TrivialConstructorRecovery.SameType(valueType, only.FieldType)
                  || !valueType.IsValueType && !only.FieldType.IsValueType && valueType is SzArrayTypeAnalysisContext va
                     && only.FieldType is SzArrayTypeAnalysisContext fa && TrivialConstructorRecovery.SameType(va.ElementType, fa.ElementType))) continue;
            store.SetOperand(0, new FieldReference(only, target.Local, 0) { Parent = target });
            count++;
        }
        return count;
    }

    // ---- 2. register-pair struct stored in pieces ----

    private static int PairStores(Graphs.ISILControlFlowGraph graph)
    {
        var all = graph.Instructions.ToList();
        var definitions = all.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.Count() == 1 ? g.Single() : null);
        var count = 0;
        foreach (var block in graph.Blocks)
        {
            var instructions = block.Instructions;
            for (var n = 0; n < instructions.Count; n++)
            {
                // piece A: parent.f0 = S, S a whole local of the parent's struct type, f0 at offset 0 of it
                if (instructions[n] is not { OpCode: OpCode.Move, Operands: [FieldReference { Parent: { } parent, Offset: 0 } firstField, LocalVariable { Type: { } st } source] } pieceA
                    || !TrivialConstructorRecovery.SameType(st, parent.Field.FieldType) || !st.IsValueType || TypeSizes.IsScalarValueType(st)
                    || !ObjectRoot(parent.Local) || st.HasAnyGenericParameters() || st is GenericInstanceTypeAnalysisContext) continue;
                var size = TypeSizes.UnboxedSize(st, 8);
                var baseOffset = Start(parent);
                var fields = st.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0).ToList();
                if (size is <= 8 or > 16 || fields.Count == 0) continue;
                var covered = new List<(long Start, long End)> { (0, 8) };
                var pieces = new List<Instruction> { pieceA };
                var reads = new List<Instruction>();
                var bad = false;
                // piece B (and more): raw stores [root + baseOffset + k], k in (0, size), each a lane of S.g at g's own offset
                for (var m = n + 1; m < instructions.Count && !bad; m++)
                {
                    var i = instructions[m];
                    if (i.IsCall || i.OpCode is OpCode.Return or OpCode.Jump or OpCode.ConditionalJump) break;
                    if (i is { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable b, Index: null } memory, LocalVariable lane] }
                        && ReferenceEquals(b, parent.Local) && memory.Addend - baseOffset is var k && k > 0 && k < size && i.NativeWriteSize > 0)
                    {
                        var (field, readDefinition) = Lane(lane, definitions, source);
                        if (field == null || readDefinition == null || field.Offset != k
                            || k + i.NativeWriteSize > size
                            // no other field inside the stored bytes (its value would not be this lane's)
                            || fields.Any(f => !ReferenceEquals(f, field) && f.Offset < k + i.NativeWriteSize && f.Offset + Size(f.FieldType) > k)) { bad = true; break; }
                        pieces.Add(i);
                        reads.AddRange(readDefinition);
                        covered.Add((k, k + i.NativeWriteSize));
                        continue;
                    }
                    // S or the parent's storage touched otherwise between the pieces: stop looking
                    if (i.Destination is LocalVariable d && ReferenceEquals(d, source)) break;
                }
                if (bad || pieces.Count < 2) continue;
                if (fields.Any(f => !covered.Any(r => r.Start <= f.Offset && f.Offset + Size(f.FieldType) <= r.End))) continue;
                // S of one definition (the call's result) reads the same everywhere; else the lane reads are in this block and S is not
                // written from the first of them to the last piece
                if (definitions.GetValueOrDefault(source) == null)
                {
                    var last = instructions.IndexOf(pieces[^1]);
                    if (reads.Any(r => !instructions.Contains(r))) continue;
                    var firstRead = reads.Select(r => instructions.IndexOf(r)).Append(n).Min();
                    if (Enumerable.Range(firstRead, last - firstRead + 1).Select(x => instructions[x])
                            .Any(x => x.Destination is LocalVariable d && ReferenceEquals(d, source) || x.IsCall)) continue;
                }
                pieceA.SetOperands(parent, source);
                pieceA.NativeWriteSize = 0;
                foreach (var piece in pieces.Skip(1)) { piece.OpCode = OpCode.Nop; piece.SetOperands(); }
                count++;
            }
        }
        return count;
    }

    // a lane stored raw: S.g read (one definition), through widening / same-width conversions; the instructions on the way
    private static (FieldAnalysisContext? Field, List<Instruction>? Reads) Lane(LocalVariable value, Dictionary<LocalVariable, Instruction?> definitions, LocalVariable source)
    {
        var chain = new List<Instruction>();
        for (var depth = 0; depth < 6; depth++)
        {
            switch (definitions.GetValueOrDefault(value))
            {
                case { OpCode: OpCode.Move, Operands: [_, FieldReference { Parent: null, Local: var s } read] } d when ReferenceEquals(s, source):
                    chain.Add(d);
                    return (read.Field, chain);
                case { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext to, TypeAnalysisContext from, LocalVariable inner] } d
                    when TypeSizes.IsScalarValueType(to) && TypeSizes.IsScalarValueType(from) && TypeSizes.UnboxedSize(to, 8) >= TypeSizes.UnboxedSize(from, 8)
                         && (to.IsEnumType ? to.EnumUnderlyingType : to)?.FullName is not ("System.Single" or "System.Double"):
                    chain.Add(d);
                    value = inner;
                    continue;
                default: return (null, null);
            }
        }
        return (null, null);
    }
}
