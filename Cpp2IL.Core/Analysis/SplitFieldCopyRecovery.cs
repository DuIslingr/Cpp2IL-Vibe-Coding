using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// (BDSP gap-classmeta r5) A struct field copied into another object's field of the same struct type in register-sized pieces
/// (`ldr x9, [x19, #0x30]; ldr w10, [x19, #0x38]; str x9, [x8, #0x40]; str w10, [x8, #0x48]`: msgWindowParam.wndAnchorPos =
/// this.wndAnchorPos for a 12-byte Nullable&lt;Vector2&gt;) was read as a copy of its first member plus an unmanaged 4-byte store
/// (refused), or worse, with the first piece typed as a store of the whole into its first field. When, in one block, the pieces
/// loaded from [src + F + k] are stored, each with its own width, to [dst + G + k] for every k of exactly F's size, F and G direct
/// instance fields of the two roots' types with the same value type, and nothing between the first load and the last store calls,
/// writes other memory or redefines a root, the copy is `dst.G = src.F`; the piece temporaries must have no other use.
/// </summary>
public static class SplitFieldCopyRecovery
{
    private sealed record Piece(Instruction Load, Instruction Store, LocalVariable Temp, LocalVariable SourceRoot, long SourceOffset,
        LocalVariable TargetRoot, long TargetOffset, int Width);

    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var count = 0;
        var slotPieces = SlotPieces(graph);
        foreach (var block in graph.Blocks)
        {
            var pieces = new List<Piece>();
            for (var i = 0; i < block.Instructions.Count; i++)
            {
                var store = block.Instructions[i];
                if (store is not { OpCode: OpCode.Move, NativeWriteSize: > 0, Operands: [var target, LocalVariable temp] }) continue;
                var (targetRoot, targetOffset) = Locate(target);
                if (targetRoot == null) continue;
                var load = block.Instructions.Take(i).LastOrDefault(x => ReferenceEquals(x.Destination, temp));
                // (gap-memory r15) the piece stored straight from a frame slot (its load coalesced away: `[param+48] = stack_-38`)
                if (load == null && (slotPieces.Inner.ContainsKey(temp) || slotPieces.Roots.Contains(temp)))
                {
                    var (directRoot, directOffset) = slotPieces.Inner.TryGetValue(temp, out var directInside) ? directInside
                        : StructLocal(temp) is { } directType && store.NativeWriteSize < ValueSize(directType) ? (temp, 0L) : (null!, 0L);
                    if (directRoot != null) pieces.Add(new(store, store, temp, directRoot, directOffset, targetRoot, targetOffset, store.NativeWriteSize));
                    continue;
                }
                if (load is not { OpCode: OpCode.Move, Operands: [_, var source] } || load.NativeReadSize != store.NativeWriteSize) continue;
                var (sourceRoot, sourceOffset) = Locate(source);
                // (gap-memory r15) a piece read straight from the frame: the struct local's own slot read narrower than the
                // struct (its bytes from 0), or a never-written slot inside it (stack_-38 = bytes 8..11 of the Nullable<Vector2>
                // at stack_-40 that its ctor wrote through &tmp: has_value + padding) - the copy below must still cover the
                // whole struct, so the slot's own type (none, or a bool lane read 4 bytes wide) never names a value
                if (sourceRoot == null && source is LocalVariable sourceSlot)
                {
                    if (StructLocal(sourceSlot) is { } narrowType && load.NativeReadSize > 0 && load.NativeReadSize < ValueSize(narrowType)
                        && slotPieces.Roots.Contains(sourceSlot))
                        (sourceRoot, sourceOffset) = (sourceSlot, 0);
                    else if (slotPieces.Inner.TryGetValue(sourceSlot, out var inside)) (sourceRoot, sourceOffset) = inside;
                }
                if (sourceRoot == null) continue;
                pieces.Add(new(load, store, temp, sourceRoot, sourceOffset, targetRoot, targetOffset, store.NativeWriteSize));
            }
            foreach (var group in pieces.GroupBy(p => (p.SourceRoot, p.TargetRoot)))
            {
                foreach (var first in group.OrderBy(p => p.SourceOffset).ToList())
                {
                    if (!block.Instructions.Contains(first.Store) || StructLocal(first.TargetRoot) != null) continue;
                    // (gap-memory r14) a struct LOCAL copied whole into the field (messageParam.wndAnchorPos = tmp, tmp a
                    // Nullable<Vector2> built by its ctor on the stack): the source is the local itself, from offset 0
                    if (StructLocal(first.SourceRoot) is { } localType)
                    {
                        if (first.SourceOffset != 0 || FieldAt(first.TargetRoot, first.TargetOffset) is not { } into
                            || !TrivialConstructorRecovery.SameType(into.FieldType, localType)) continue;
                        if (Copy(method, graph, block, group, first, ValueSize(localType), first.SourceRoot, into)) count++;
                        continue;
                    }
                    if (FieldAt(first.SourceRoot, first.SourceOffset) is not { } from || FieldAt(first.TargetRoot, first.TargetOffset) is not { } to
                        || !TrivialConstructorRecovery.SameType(from.FieldType, to.FieldType) || !from.FieldType.IsValueType
                        || from.FieldType.IsEnumType || TypeSizes.IsScalarValueType(from.FieldType)) continue;
                    var size = TypeSizes.UnboxedSize(from.FieldType, 8);
                    if (size <= 0 || size > 64) continue;
                    // the pieces of exactly [0, size), each once, at the same relative offset on both sides
                    var run = new List<Piece>(); long covered = 0;
                    foreach (var piece in group.Where(p => p.SourceOffset - first.SourceOffset == p.TargetOffset - first.TargetOffset)
                                 .OrderBy(p => p.SourceOffset))
                    {
                        if (piece.SourceOffset - first.SourceOffset != covered) continue;
                        run.Add(piece); covered += piece.Width;
                        if (covered >= size) break;
                    }
                    if (covered != size || run.Count < 2) continue;
                    var all = run.SelectMany(p => new[] { p.Load, p.Store }).ToHashSet();
                    var start = run.Min(p => block.Instructions.IndexOf(p.Load));
                    var end = run.Max(p => block.Instructions.IndexOf(p.Store));
                    var clean = true;
                    for (var k = start; k <= end && clean; k++)
                    {
                        var x = block.Instructions[k];
                        if (all.Contains(x)) continue;
                        if (x.IsCall || x.NativeWriteSize > 0 || x.Destination is FieldReference or MemoryOperand or ArrayAccess or PointerAccess
                            || ReferenceEquals(x.Destination, first.SourceRoot) || ReferenceEquals(x.Destination, first.TargetRoot)) clean = false;
                    }
                    // each temporary: defined once (its load) and read only by its store
                    if (!clean || run.Any(p => graph.Instructions.Count(x => ReferenceEquals(x.Destination, p.Temp)) != 1
                            || graph.Instructions.Count(x => !ReferenceEquals(x, p.Load) && x.Operands.Any(o => Mentions(o, p.Temp))) != 1)) continue;
                    var name = "field_copy_" + block.ID + "_" + start;
                    var whole = new LocalVariable(name, new Register(null, name), from.FieldType);
                    method.Locals.Add(whole);
                    var firstLoad = run.OrderBy(p => block.Instructions.IndexOf(p.Load)).First().Load;
                    var lastStore = run.OrderBy(p => block.Instructions.IndexOf(p.Store)).Last().Store;
                    firstLoad.SetOperands(whole, new FieldReference(from, first.SourceRoot, (int)from.Offset));
                    firstLoad.NativeReadSize = (int)size;
                    lastStore.SetOperands(new FieldReference(to, first.TargetRoot, (int)to.Offset), whole);
                    lastStore.NativeWriteSize = (int)size;
                    foreach (var piece in run)
                    {
                        if (!ReferenceEquals(piece.Load, firstLoad)) block.Instructions.Remove(piece.Load);
                        if (!ReferenceEquals(piece.Store, lastStore)) block.Instructions.Remove(piece.Store);
                    }
                    count++;
                }
            }
        }
        count += LeafPieceCopies(method, graph);
        return count;
    }

    // (gap-memory r22) A W-byte piece of a struct copied memory to memory through a register that no single field takes: the last
    // 8 bytes of a MsgOpenParam (EndType + PlayTextFeedSe + padding) loaded from the by-ref parameter and stored into the iterator's
    // msgparam (EvDataManager.OpenTalk: `ldp x10, x11, [x20, #0x20]` ... `stp x12, x11, [x21, #0x48]`). When the load [A + a] and the
    // store [B + b] (both in memory: a ref / class root) both lie at the same offset inside a value of the same struct type, the
    // value is used by that store only, and the struct's leaves in those bytes lie wholly inside them (the rest padding): one copy per
    // leaf - each read where the load was, written where the store was.
    private static int LeafPieceCopies(MethodAnalysisContext method, Graphs.ISILControlFlowGraph graph)
    {
        var count = 0;
        // (a struct parameter of more than 16 bytes arrives as the address of the caller's copy: [param + k] is its memory)
        TypeAnalysisContext? Owner(LocalVariable root) => root.Type switch
        {
            ByRefTypeAnalysisContext { ElementType: { IsValueType: true } referent } => referent,
            { IsValueType: true, IsEnumType: false } indirect when method.ParameterLocals.Contains(root) && !TypeSizes.IsScalarValueType(indirect)
                && NativeIndirectValueArgumentRecovery.IsIndirectAggregate(indirect) => indirect,
            { IsValueType: false } t and not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext) => t,
            _ => null,
        };
        // the leaf starting at `at` in memory: its container struct (the innermost value type holding it) and its offset there
        // (a leaf of the root struct itself has no parent link: the root's type is its container)
        (FieldReference Leaf, TypeAnalysisContext Container)? LeafAt(TypeAnalysisContext owner, LocalVariable root, long at)
        {
            foreach (var width in new[] { 8, 4, 2, 1 })
                if (NestedFieldAccess.FindInMemory(owner, root, at, width, method) is { } leaf
                    && (leaf.Parent?.Field.FieldType ?? (owner.IsValueType ? owner : null)) is { IsValueType: true } container) return (leaf, container);
            return null;
        }
        foreach (var block in graph.Blocks)
        foreach (var store in block.Instructions.ToArray())
        {
            if (store is not { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable targetRoot, Index: null } target, LocalVariable value], NativeWriteSize: 2 or 4 or 8 }
                || Owner(targetRoot) is not { } targetOwner) continue;
            var width = store.NativeWriteSize;
            var definitions = graph.Instructions.Where(i => ReferenceEquals(i.Destination, value)).ToList();
            if (definitions is not [{ OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: LocalVariable sourceRoot, Index: null } source] } load]
                || load.NativeReadSize != width || Owner(sourceRoot) is not { } sourceOwner
                || graph.Instructions.Count(i => i.Operands.Any(o => Mentions(o, value))) != 2) continue;
            var loadBlock = graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(load));
            if (loadBlock == null || LeafAt(sourceOwner, sourceRoot, source.Addend) is not var (firstSource, container)
                || LeafAt(targetOwner, targetRoot, target.Addend) is not var (firstTarget, targetContainer)) continue;
            var inner = (long)firstSource.Offset;
            if (!TrivialConstructorRecovery.SameType(container, targetContainer) || firstTarget.Offset != inner
                || container.IsEnumType || TypeSizes.IsScalarValueType(container) || container is GenericInstanceTypeAnalysisContext
                || inner + width > TypeSizes.UnboxedSize(container, 8)
                || ConstantStoreLaneRecovery.LeafRanges(container) is not { } ranges) continue;
            var inside = ranges.Where(r => r.Offset < inner + width && r.Offset + r.Size > inner).OrderBy(r => r.Offset).ToList();
            if (inside.Count == 0 || inside.Any(r => r.Offset < inner || r.Offset + r.Size > inner + width)) continue;
            var reads = new List<Instruction>(); var writes = new List<Instruction>(); var ok = true;
            foreach (var (offset, size) in inside)
            {
                var from = NestedFieldAccess.FindInMemory(sourceOwner, sourceRoot, source.Addend + offset - inner, (int)size, method);
                var to = NestedFieldAccess.FindInMemory(targetOwner, targetRoot, target.Addend + offset - inner, (int)size, method);
                if (from == null || to == null || !TrivialConstructorRecovery.SameType(from.Field.FieldType, to.Field.FieldType)
                    || (from.Parent?.Field.FieldType ?? sourceOwner) is not { } fc || !TrivialConstructorRecovery.SameType(fc, container)
                    || (to.Parent?.Field.FieldType ?? targetOwner) is not { } tc || !TrivialConstructorRecovery.SameType(tc, container)) { ok = false; break; }
                var name = "leaf_copy_" + load.Index + "_" + offset;
                var piece = new LocalVariable(name, new Register(null, name), from.Field.FieldType);
                method.Locals.Add(piece);
                reads.Add(new Instruction(load.Index, OpCode.Move, piece, from) { NativeAddress = load.NativeAddress });
                writes.Add(new Instruction(store.Index, OpCode.Move, to, piece) { NativeAddress = store.NativeAddress });
            }
            if (!ok) continue;
            var at = loadBlock.Instructions.IndexOf(load);
            loadBlock.Instructions.RemoveAt(at);
            loadBlock.Instructions.InsertRange(at, reads);
            var storeAt = block.Instructions.IndexOf(store);
            block.Instructions.RemoveAt(storeAt);
            block.Instructions.InsertRange(storeAt, writes);
            foreach (var branch in graph.Instructions)
            for (var k = 0; k < branch.Operands.Count; k++)
            {
                if (ReferenceEquals(branch.Operands[k], load)) branch.SetOperand(k, reads[0]);
                if (ReferenceEquals(branch.Operands[k], store)) branch.SetOperand(k, writes[0]);
            }
            count++;
        }
        return count;
    }

    // (gap-memory r15) struct locals living in frame slots (one local per slot: not split into webs) and the never-written,
    // never address-taken frame slots lying strictly inside exactly one of them: StackAnalyzer's separate registers for bytes
    // of the struct that only the struct's own writes (whole stores, a callee through its address) define
    private static (HashSet<LocalVariable> Roots, Dictionary<LocalVariable, (LocalVariable Root, long Offset)> Inner) SlotPieces(Graphs.ISILControlFlowGraph graph)
    {
        var roots = new HashSet<LocalVariable>();
        var inner = new Dictionary<LocalVariable, (LocalVariable, long)>();
        var locals = graph.Instructions.SelectMany(i => i.Operands).SelectMany(Locals).Distinct().ToList();
        var byName = locals.GroupBy(l => l.Register.Name).ToDictionary(g => g.Key, g => g.ToList());
        var written = graph.Instructions.Select(i => i.Destination).OfType<LocalVariable>().ToHashSet();
        var addressed = graph.Instructions.SelectMany(i => i.Operands).OfType<AddressOf>().Select(a => a.Target).OfType<LocalVariable>().ToHashSet();
        var structs = new List<(LocalVariable Local, long Start, long Size)>();
        foreach (var local in locals)
        {
            if (StructLocal(local) is not { } type || FrameOffset(local) is not { } start || byName[local.Register.Name].Count != 1) continue;
            var size = ValueSize(type);
            if (size <= 0 || size > 64) continue;
            // no other frame local written over any byte of it (a piece store of its own would change bytes the struct does not see)
            if (graph.Instructions.Any(i => i.Destination is LocalVariable w && !ReferenceEquals(w, local) && FrameOffset(w) is { } wStart
                    && wStart < start + size && start < wStart + System.Math.Max(8, System.Math.Max(i.NativeWriteSize,
                        w.Type is { IsValueType: true } wt ? TypeSizes.UnboxedSize(wt, 8) : 8)))) continue;
            roots.Add(local);
            structs.Add((local, start, size));
        }
        foreach (var local in locals)
        {
            if (written.Contains(local) || addressed.Contains(local) || byName[local.Register.Name].Count != 1 || roots.Contains(local)
                || FrameOffset(local) is not { } at) continue;
            // (any other struct local overlapping it - a slot reused for another value - is not provable)
            var containing = structs.Where(s => at > s.Start && at < s.Start + s.Size).ToList();
            if (containing.Count != 1 || locals.Any(l => !ReferenceEquals(l, containing[0].Local) && !ReferenceEquals(l, local)
                    && l.Type is { IsValueType: true } t && !TypeSizes.IsScalarValueType(t) && !t.IsEnumType
                    && FrameOffset(l) is { } other && other <= at && at < other + TypeSizes.UnboxedSize(t, 8))) continue;
            inner[local] = (containing[0].Local, at - containing[0].Start);
        }
        return (roots, inner);
    }

    private static IEnumerable<LocalVariable> Locals(IOperand operand) => operand switch
    {
        LocalVariable l => [l],
        AddressOf a => Locals(a.Target),
        MemoryOperand m => (m.Base != null ? Locals(m.Base) : []).Concat(m.Index != null ? Locals(m.Index) : []),
        FieldReference f => f.Parent != null ? Locals(f.Parent).Append(f.Local) : [f.Local],
        ArrayAccess a => Locals(a.Array).Concat(Locals(a.Index)),
        _ => []
    };

    private static long? FrameOffset(LocalVariable local)
        => local.Register.Name is { } name && name.StartsWith("stack_", System.StringComparison.Ordinal) && long.TryParse(name.AsSpan(6).TrimStart('-'),
            System.Globalization.NumberStyles.HexNumber, null, out var magnitude) ? (name[6] == '-' ? -magnitude : magnitude) : null;

    private static TypeAnalysisContext? StructLocal(LocalVariable root)
        => root.Type is { IsValueType: true, IsEnumType: false } type && !TypeSizes.IsScalarValueType(type) && !type.HasAnyGenericParameters()
            && type is not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext) ? type : null;

    private static long ValueSize(TypeAnalysisContext type)
        => type is GenericInstanceTypeAnalysisContext ? ClosedGenericValueLayout.LayoutFields(type, 8)?.Size ?? 0 : TypeSizes.UnboxedSize(type, 8);

    // the run of pieces covering [0, size) of the source local at the same relative offsets, then `dst.into = local`
    private static bool Copy(MethodAnalysisContext method, Graphs.ISILControlFlowGraph graph, Graphs.Block block, IEnumerable<Piece> group,
        Piece first, long size, LocalVariable local, FieldAnalysisContext into)
    {
        if (size <= 0 || size > 64) return false;
        var run = new List<Piece>(); long covered = 0;
        foreach (var piece in group.Where(p => p.SourceOffset - first.SourceOffset == p.TargetOffset - first.TargetOffset).OrderBy(p => p.SourceOffset))
        {
            if (piece.SourceOffset != covered) continue;
            run.Add(piece); covered += piece.Width;
            if (covered >= size) break;
        }
        if (covered != size || run.Count < 2) return false;
        var all = run.SelectMany(p => new[] { p.Load, p.Store }).ToHashSet();
        var start = run.Min(p => block.Instructions.IndexOf(p.Load));
        var end = run.Max(p => block.Instructions.IndexOf(p.Store));
        for (var k = start; k <= end; k++)
        {
            var x = block.Instructions[k];
            if (all.Contains(x)) continue;
            if (x.IsCall || x.NativeWriteSize > 0 || x.Destination is FieldReference or MemoryOperand or ArrayAccess or PointerAccess
                || ReferenceEquals(x.Destination, local) || ReferenceEquals(x.Destination, first.TargetRoot)
                || x.Operands.Any(o => o is AddressOf { Target: LocalVariable a } && ReferenceEquals(a, local))) return false;
        }
        // (a piece stored straight from a frame slot has no temporary of its own)
        if (run.Any(p => !ReferenceEquals(p.Load, p.Store) && (graph.Instructions.Count(x => ReferenceEquals(x.Destination, p.Temp)) != 1
                || graph.Instructions.Count(x => !ReferenceEquals(x, p.Load) && x.Operands.Any(o => Mentions(o, p.Temp))) != 1))) return false;
        var name = "field_copy_" + block.ID + "_" + start;
        var whole = new LocalVariable(name, new Register(null, name), local.Type);
        var firstLoad = run.OrderBy(p => block.Instructions.IndexOf(p.Load)).First().Load;
        var lastStore = run.OrderBy(p => block.Instructions.IndexOf(p.Store)).Last().Store;
        if (ReferenceEquals(firstLoad, lastStore))
        {
            lastStore.SetOperands(new FieldReference(into, first.TargetRoot, (int)into.Offset), local);
            lastStore.NativeReadSize = 0; lastStore.NativeWriteSize = (int)size;
            foreach (var piece in run)
                if (!ReferenceEquals(piece.Load, lastStore)) { block.Instructions.Remove(piece.Load); block.Instructions.Remove(piece.Store); }
            return true;
        }
        method.Locals.Add(whole);
        firstLoad.SetOperands(whole, local);
        firstLoad.NativeReadSize = 0; firstLoad.NativeWriteSize = 0;
        lastStore.SetOperands(new FieldReference(into, first.TargetRoot, (int)into.Offset), whole);
        lastStore.NativeWriteSize = (int)size;
        foreach (var piece in run)
        {
            if (!ReferenceEquals(piece.Load, firstLoad) && !ReferenceEquals(piece.Load, lastStore)) block.Instructions.Remove(piece.Load);
            if (!ReferenceEquals(piece.Store, lastStore) && !ReferenceEquals(piece.Store, firstLoad)) block.Instructions.Remove(piece.Store);
        }
        return true;
    }

    // the root local and the absolute byte offset an access reaches: [root + c] or a field chain root.F.f... (offsets summed)
    private static (LocalVariable? Root, long Offset) Locate(IOperand operand)
    {
        switch (operand)
        {
            case MemoryOperand { Base: LocalVariable root, Index: null, Scale: 0 } memory when root.Type is { IsValueType: false } and not
                (StaticFieldStorageTypeAnalysisContext or PointerTypeAnalysisContext or ByRefTypeAnalysisContext or RuntimeClassTypeAnalysisContext):
                return (root, memory.Addend);
            // (gap-memory r14) a piece of a struct local: [local + c] or local.f... (the copy's source side only)
            case MemoryOperand { Base: LocalVariable structLocal, Index: null, Scale: 0 } piece when StructLocal(structLocal) != null:
                return (structLocal, piece.Addend);
            case FieldReference field when !field.Field.IsStatic:
            {
                long offset = 0; var current = field;
                for (var depth = 0; current != null && depth < 8; depth++)
                {
                    if (current.Field.IsStatic) return (null, 0);
                    offset += current.Offset;
                    if (current.Parent == null) break;
                    current = current.Parent;
                }
                if (current?.Local is { } structRoot && StructLocal(structRoot) != null) return (structRoot, offset);
                return current?.Local is { Type: { IsValueType: false } and not (StaticFieldStorageTypeAnalysisContext or PointerTypeAnalysisContext
                    or ByRefTypeAnalysisContext or RuntimeClassTypeAnalysisContext) } root ? (root, offset) : (null, 0);
            }
            default:
                return (null, 0);
        }
    }

    // the direct instance field of the root's class (or a base class) starting exactly at the offset, of a struct type
    private static FieldAnalysisContext? FieldAt(LocalVariable root, long offset)
    {
        for (var type = root.Type; type != null; type = type.BaseType)
        {
            if (type is GenericInstanceTypeAnalysisContext) return null;
            var hits = type.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0 && f.Offset == offset).ToArray();
            if (hits.Length > 0) return hits is [var only] && only.FieldType.IsValueType ? only : null;
        }
        return null;
    }

    private static bool Mentions(IOperand? operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        MemoryOperand m => Mentions(m.Base, local) || Mentions(m.Index, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Mentions(f.Parent, local),
        ArrayAccess a => ReferenceEquals(a.Array, local) || Mentions(a.Index, local),
        AddressOf a => Mentions(a.Target, local),
        _ => false
    };
}
