using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-memory r17, e2e boot: NexInitParam.GetNexInitParam) Fields built in a frame slot with field-sized stores and copied out in
// one register-sized piece: `str w0, [sp,#0x30]; strb w9, [sp,#0x34]; strb w9, [sp,#0x35]; ldp x8, x9, [sp,#0x28];
// stp x8, x9, [x19,#0x20]` - MixedWidthStackLoadRecovery composes the 8-byte read as v | (b1 << 32) | (b2 << 40) and the copy
// stays a raw store `[buffer + 0x28] = that` (its or-tree typed by its first operand, Int32, although shifted by 32 and 40).
// When a raw store of w bytes at [R + o] (R a struct value / ref / object local whose layout names the bytes) stores an or-tree
// (intermediates used only inside it) of lanes - a local x, or x << 8k - where each lane's scalar type is exactly as wide as
// the field starting at o + k (integral, bool or enum, never float), the lanes do not overlap, and every byte of [o, o + w) no
// lane covers is padding or a whole scalar field (written 0, as the native bytes are), the store is those field stores.
// Anything else (a mask, a constant lane, a lane cutting a field, a wider or narrower lane) is left as it was.
public static class PackedLaneFieldStoreRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var definitions = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.Count() == 1 ? g.Single() : null);
        var uses = new Dictionary<LocalVariable, int>();
        foreach (var i in graph.Instructions)
            for (var k = 0; k < i.Operands.Count; k++)
                if (!(k == 0 && i.Destination != null && ReferenceEquals(i.Operands[0], i.Destination)))
                    foreach (var l in Locals(i.Operands[k])) uses[l] = uses.GetValueOrDefault(l) + 1;
        var count = 0;
        var trace = System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_PACKEDLANE") == method.UnderlyingPointer.ToString("X");
        foreach (var block in graph.Blocks)
        for (var n = 0; n < block.Instructions.Count; n++)
        {
            var store = block.Instructions[n];
            var width = store.NativeWriteSize;
            if (trace && store.Operands is [MemoryOperand, LocalVariable tv])
                System.Console.Error.WriteLine($"PACKEDLANE {store} w={width} def={definitions.GetValueOrDefault(tv)}");
            if (width is not (2 or 4 or 8) || store is not { OpCode: OpCode.Move,
                    Operands: [MemoryOperand { Base: LocalVariable root, Index: null, Addend: >= 0 and var o }, LocalVariable value] }
                || Owner(root) is not { } owner || definitions.GetValueOrDefault(value) is not { OpCode: OpCode.Or }) continue;
            // the lanes: (byte offset in the stored value, lane local)
            var lanes = new List<(long K, LocalVariable X)>();
            bool Collect(LocalVariable v, bool top, int depth)
            {
                if (depth > 12 || !top && uses.GetValueOrDefault(v) != 1) return false;
                switch (definitions.GetValueOrDefault(v))
                {
                    case { OpCode: OpCode.Or, Operands: [_, LocalVariable a, LocalVariable b] }:
                        return Part(a, depth + 1) && Part(b, depth + 1);
                    default:
                        return false;
                }
            }
            bool Part(LocalVariable v, int depth)
            {
                if (definitions.GetValueOrDefault(v) is { OpCode: OpCode.Or }) return Collect(v, false, depth);
                if (definitions.GetValueOrDefault(v) is { OpCode: OpCode.ShiftLeft, Operands: [_, LocalVariable x, Immediate { Value: var s }] }
                    && uses.GetValueOrDefault(v) == 1 && s is > 0 and < 64 && s % 8 == 0)
                {
                    lanes.Add((s / 8, x));
                    return true;
                }
                lanes.Add((0, v));
                return true;
            }
            if (!Collect(value, true, 0) || lanes.Count < 2) { if (trace) System.Console.Error.WriteLine($"PACKEDLANE lanes {lanes.Count}"); continue; }
            if (ConstantStoreLaneRecovery.LeafRanges(owner) is not { } leaves) continue;
            var covered = new bool[width];
            var zeros = new Dictionary<FieldReference, IOperand>(ReferenceEqualityComparer.Instance);
            var plan = new List<(FieldReference Field, LocalVariable X)>();
            var ok = true;
            foreach (var (k, x) in lanes)
            {
                var type = x.Type is { IsEnumType: true } e ? e.EnumUnderlyingType : x.Type;
                if (type == null || !TypeSizes.IsScalarValueType(type) || type.FullName is "System.Single" or "System.Double" or "System.IntPtr" or "System.UIntPtr")
                { ok = false; break; }
                var size = TypeSizes.UnboxedSize(type, 8);
                if (size <= 0 || k + size > width || leaves.Where(l => l.Offset == o + k).ToList() is not [var leaf] || leaf.Size != size
                    || NestedFieldAccess.FindInMemory(owner, root, o + k, (int)size, method) is not { } field
                    || FieldStorage(field.Field.FieldType) is not { } fieldType || TypeSizes.UnboxedSize(fieldType, 8) != size
                    || fieldType.FullName is "System.Single" or "System.Double")
                { ok = false; break; }
                for (var b = k; b < k + size; b++) { if (covered[b]) ok = false; covered[b] = true; }
                plan.Add((field, x));
            }
            if (!ok) { if (trace) System.Console.Error.WriteLine($"PACKEDLANE lane refused {string.Join(",", lanes)}"); continue; }
            // the bytes no lane names: padding, or whole scalar leaves (zero); a leaf sticking out of the store refuses
            foreach (var leaf in leaves)
            {
                if (leaf.Offset + leaf.Size <= o || leaf.Offset >= o + width) continue;
                if (leaf.Offset < o || leaf.Offset + leaf.Size > o + width) { ok = false; break; }
                var first = leaf.Offset - o;
                var any = Enumerable.Range((int)first, (int)leaf.Size).Select(b => covered[b]).ToList();
                if (any.All(c => c)) continue;
                if (any.Any(c => c)) { ok = false; break; }
                if (NestedFieldAccess.FindInMemory(owner, root, leaf.Offset, (int)leaf.Size, method) is not { } zeroField
                    || FieldStorage(zeroField.Field.FieldType) is not { } zeroType || !TypeSizes.IsScalarValueType(zeroType)
                    || zeroType.FullName is "System.IntPtr" or "System.UIntPtr") { ok = false; break; }
                IOperand zero = zeroType.FullName switch { "System.Single" => new FloatLiteral(0), "System.Double" => new DoubleLiteral(0), _ => new Immediate(0) };
                plan.Add((zeroField, null!));
                zeros[zeroField] = zero;
            }
            if (!ok) { if (trace) System.Console.Error.WriteLine("PACKEDLANE gap refused"); continue; }
            var replacement = plan.Select(p => new Instruction(store.Index, OpCode.Move, p.Field, p.X != null ? p.X : zeros[p.Field])
                { NativeAddress = store.NativeAddress, NativeWriteSize = (int)TypeSizes.UnboxedSize(FieldStorage(p.Field.Field.FieldType)!, 8) }).ToList();
            block.Instructions.RemoveAt(n);
            block.Instructions.InsertRange(n, replacement);
            n += replacement.Count - 1;
            count++;
        }
        count += SplitIntegralStores(method, graph);
        count += SplitComposedHalves(method, graph);
        count += SplitPartialZeroStores(method, graph);
        count += SplitStructPrefixCopies(method, graph);
        if (count > 0) DeadCodeEliminator.Run(graph);
        RefuseWidenedFloats(graph);
        return count;
    }

    // (gap-memory r21, battle: BTL_CLIENT.canUseBall / is_unselectable_waza) a raw 2/4/8-byte store of an integer into an OBJECT
    // whose bytes are two or more integral / bool / enum fields lying wholly inside them (the rest padding): BTLV_STRPARAM.Setup
    // inlined as `str w8, [x19, #0x10]` of strID | wait << 16 | strType << 24, the value a phi of a constant and `id | 0x01000000`).
    // Little-endian, the store is exactly each field = (narrow)((unsigned)v >> 8 * (field offset - o)).
    private static int SplitIntegralStores(MethodAnalysisContext method, Cpp2IL.Core.Graphs.ISILControlFlowGraph graph)
    {
        var system = method.AppContext.SystemTypes;
        var count = 0;
        var serial = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        foreach (var block in graph.Blocks)
        for (var n = 0; n < block.Instructions.Count; n++)
        {
            var store = block.Instructions[n];
            var width = store.NativeWriteSize;
            // (gap-verify r5) the same store already resolved to the WHOLE struct field it starts (a w-byte store narrower than the
            // field: FieldObjectMoveCode.SubStart `this._subWork = v` of an 8-byte 1 | 2): the raw store at the field's offset again,
            // the value - typed the struct by that store alone, defined only by integer constants / integers - the integer it is
            if (width is 2 or 4 or 8 && store is { OpCode: OpCode.Move, Operands: [FieldReference { Parent: null, Local: { Type: { IsValueType: false } } fieldRoot,
                    Field.FieldType: { IsValueType: true, IsEnumType: false } wholeType } wholeField, LocalVariable wholeValue] }
                && !TypeSizes.IsScalarValueType(wholeType) && wholeType is not GenericInstanceTypeAnalysisContext && TypeSizes.UnboxedSize(wholeType, 8) > width
                && wholeField.Offset > 0 && (IntegerDefined(graph, wholeValue, wholeType) || IntegerOfWidth(wholeValue, width)) && Owner(fieldRoot) is { } fieldOwner
                && NativeStructCopyRecovery.Leaves(fieldOwner, fieldRoot, wholeField.Offset, width, method) is { Length: >= 2 } wholeLeaves
                && wholeLeaves.All(l => FieldStorage(l.Type) is { } ls && TypeSizes.IsScalarValueType(ls)
                    && ls.FullName is not ("System.Single" or "System.Double" or "System.IntPtr" or "System.UIntPtr")
                    // (the split below must succeed: each leaf named, never through a closed generic / framework struct)
                    && NestedFieldAccess.Find(fieldOwner, fieldRoot, wholeField.Offset + l.Offset, l.Width, method) is { } lr && !ThroughGeneric(lr)))
            {
                if (!IntegerOfWidth(wholeValue, width))
                    wholeValue.Type = width == 8 ? system.SystemUInt64Type : width == 4 ? system.SystemUInt32Type : system.SystemUInt16Type;
                store.SetOperand(0, new MemoryOperand(fieldRoot, addend: wholeField.Offset));
            }
            if (width is not (2 or 4 or 8) || store is not { OpCode: OpCode.Move,
                    Operands: [MemoryOperand { Base: LocalVariable { Type: { } rootType } root, Index: null, Addend: >= 0 and var o }, LocalVariable value] }
                // (gap-memory r22) or into the memory of a struct of more than 16 bytes - the hidden return buffer / an indirect
                // parameter (BattleViewSystem.GetBallInfo: ballId | isStrangeBall << 16 stored as the first 8 bytes of the result)
                || Owner(root) is not { } owner
                // (gap-memory r23) or through a `ref` to a struct (Dpr.Rendering.RadialBlur.Build: `resultRT = rt` copied as 8-byte pieces,
                // m_MipLevel | m_CubeFace << 32 at +0x18)
                || (rootType is ByRefTypeAnalysisContext { ElementType: { IsValueType: true, IsEnumType: false } referenced }
                    ? !(owner.IsValueType && ReferenceEquals(owner, referenced) && !TypeSizes.IsScalarValueType(owner))
                    : rootType.IsValueType ? !(owner.IsValueType && ReferenceEquals(owner, rootType) && (NativeIndirectValueArgumentRecovery.IsIndirectAggregate(owner)
                        // (gap-verify r8) or a struct local of the frame (KinomiWork.PlantKinomi: `str x1, [sp, #8]` - GetGrow's second
                        // return half, minutes | _wet << 32 | _selfPlant << 40 | ... - into the 16-byte grow)
                        || FrameLocal(root)))
                    : o <= 0 || owner.IsValueType)
                || value.Type is { } vt && vt.FullName is not ("System.Int16" or "System.UInt16" or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64")) continue;
            var fields = new List<(FieldAnalysisContext Field, long Offset, TypeAnalysisContext Storage)>();
            var ok = true;
            for (var t = owner; t != null && ok; t = t.IsValueType ? null : t.BaseType)
                foreach (var f in t.Fields)
                {
                    if (f.IsStatic || (f.Attributes & System.Reflection.FieldAttributes.Literal) != 0 || f.Offset < 0) continue;
                    var size = f.FieldType.IsValueType ? TypeSizes.UnboxedSize(FieldStorage(f.FieldType) ?? f.FieldType, 8) : 8;
                    if (f.Offset + size <= o || f.Offset >= o + width) continue;
                    if (f.Offset < o || f.Offset + size > o + width || FieldStorage(f.FieldType) is not { } storage || !TypeSizes.IsScalarValueType(storage)
                        || storage.FullName is "System.Single" or "System.Double" or "System.IntPtr" or "System.UIntPtr") { ok = false; break; }
                    fields.Add((f, f.Offset, storage));
                }
            // (gap-verify r5) or the bytes lie inside a struct FIELD of the object, two or more of its integral leaves (FieldObjectMoveCode
            // .SubStart: `str x8, [x0, #0x198]` of 1 or 2 = this._subWork.check_seq_no = 1|2 and move_seq_no = 0)
            List<FieldReference>? nested = null;
            if (!ok || fields.Count < 2)
            {
                if (NativeStructCopyRecovery.Leaves(owner, root, o, width, method) is not { Length: >= 2 } leaves
                    || leaves.Any(l => FieldStorage(l.Type) is not { } ls || !TypeSizes.IsScalarValueType(ls)
                        || ls.FullName is "System.Single" or "System.Double" or "System.IntPtr" or "System.UIntPtr")) continue;
                nested = [];
                fields.Clear();
                foreach (var leaf in leaves)
                {
                    if (NestedFieldAccess.Find(owner, root, o + leaf.Offset, leaf.Width, method) is not { } leafRef || ThroughGeneric(leafRef)) { nested = null; break; }
                    nested.Add(leafRef);
                    fields.Add((leafRef.Field, o + leaf.Offset, FieldStorage(leaf.Type)!));
                }
                if (nested == null) continue;
            }
            var wide = width == 8 ? system.SystemUInt64Type : width == 4 ? system.SystemUInt32Type : system.SystemUInt16Type;
            LocalVariable Temp(TypeAnalysisContext type) { var name = "split_store_" + serial; var l = new LocalVariable(name, new Register(null, name), type); method.Locals.Add(l); return l; }
            var replacement = new List<Instruction>();
            var bits = Temp(wide);
            replacement.Add(new Instruction(serial++, OpCode.NumericConvert, bits, wide, value.Type ?? wide, value));
            var ordered = fields.Select((f, i) => (f.Field, f.Offset, f.Storage, Ref: nested?[i])).OrderBy(f => f.Offset).ToList();
            foreach (var (field, offset, storage, leafRef) in ordered)
            {
                IOperand part = bits;
                if (offset > o)
                {
                    var shifted = Temp(wide);
                    replacement.Add(new Instruction(serial++, OpCode.ShiftRightUnsigned, shifted, bits, new Immediate(8 * (offset - o))));
                    part = shifted;
                }
                // (gap-memory r22) a bool lane is its byte (IL stores the small integer into the bool field as it is)
                var target = storage.FullName == "System.Boolean" ? system.SystemByteType : storage;
                var narrow = Temp(target);
                replacement.Add(new Instruction(serial++, OpCode.NumericConvert, narrow, target, wide, part));
                replacement.Add(new Instruction(store.Index, OpCode.Move, leafRef ?? new FieldReference(field, root, (int)offset), narrow) { NativeAddress = store.NativeAddress });
            }
            block.Instructions.RemoveAt(n);
            block.Instructions.InsertRange(n, replacement);
            n += replacement.Count - 1;
            count++;
        }
        return count;
    }

    // (gap-memory r23) a run Composed zero-extended that typing found to be a float (its bits came through an X register): the
    // numeric conv.u8 would change it - wherever no field split took the composition, the body is refused
    private static void RefuseWidenedFloats(Cpp2IL.Core.Graphs.ISILControlFlowGraph graph)
    {
        foreach (var i in graph.Instructions)
            if (i is { OpCode: OpCode.NumericConvert, Destination: LocalVariable { Name: var name }, Operands: [_, TypeAnalysisContext { FullName: "System.UInt64" },
                    TypeAnalysisContext { FullName: "System.UInt32" }, LocalVariable { Type.FullName: "System.Single" or "System.Double" }] }
                && name.StartsWith("mixed_wide_"))
            {
                i.OpCode = OpCode.NotImplemented;
                i.SetOperands(new StringLiteral("Composed frame load: a float run zero-extended as an integer"));
            }
    }

    private static int SplitComposedHalves(MethodAnalysisContext method, Cpp2IL.Core.Graphs.ISILControlFlowGraph graph)
    {
        // (r4) any composition the byte lanes take apart (since MixedWidthStackLoadRecovery widens and masks each lane:
        // (ulong)(uint)lo | (ulong)(hi & 0xff) << 32), each leaf exactly one value of its type or constant bytes
        var count = 0;
        ByteLanes? lanes = null;
        var retype = new List<(LocalVariable Local, List<Instruction> Stores)>();
        foreach (var block in graph.Blocks)
        for (var n = 0; n < block.Instructions.Count; n++)
        {
            var store = block.Instructions[n];
            if (store is not { OpCode: OpCode.Move, NativeWriteSize: var width, Operands: [MemoryOperand { Base: LocalVariable root, Index: null, Addend: >= 0 and var o }, LocalVariable value] } || width is not (8 or 4)
                || Owner(root) is not { } owner) continue;
            lanes ??= new ByteLanes(method);
            var stores = new List<Instruction>();
            if (!lanes.Assign(owner, root, o, width, value, store, stores) || stores.Count < 2) continue;
            block.Instructions.RemoveAt(n);
            block.Instructions.InsertRange(n, stores);
            n += stores.Count - 1;
            foreach (var added in stores)
                if (added.Operands[1] is LocalVariable taken && lanes.LoadedAs.ContainsKey(taken)) retype.Add((taken, stores));
            count++;
        }
        lanes?.Retype(retype);
        return count;
    }

    // (gap-battleui r4) the first w bytes of a struct local copied into the first w bytes of a wider struct field, as one raw piece
    // (CameraFilePlayable..ctor: ShakeParam.Factory inlined - Strength built in a Vector3 on the frame, `ldur x8, [x29, #-0x20]; str
    // x8, [x19, #0xb0]` = Strength.x/y, then z alone): resolved as `v = s` (the field's struct type) and `this._shakeParam = v`. When
    // the two prefixes have the same leaves (offsets, widths, types), one move per leaf; the piece local goes if nothing else reads it
    private static int SplitStructPrefixCopies(MethodAnalysisContext method, Cpp2IL.Core.Graphs.ISILControlFlowGraph graph)
    {
        var count = 0;
        foreach (var block in graph.Blocks)
        for (var n = 0; n < block.Instructions.Count; n++)
        {
            var store = block.Instructions[n];
            if (store is not { OpCode: OpCode.Move, NativeWriteSize: > 0 and var width, Operands: [FieldReference { Field.FieldType: { IsValueType: true, IsEnumType: false } fieldType } field, LocalVariable piece] }
                || TypeSizes.IsScalarValueType(fieldType) || fieldType is GenericInstanceTypeAnalysisContext || TypeSizes.UnboxedSize(fieldType, 8) <= width
                || Root(field) is not { } root || Owner(root) is not { } owner) continue;
            var defs = graph.Instructions.Where(i => ReferenceEquals(i.Destination, piece)).ToList();
            if (defs is not [{ OpCode: OpCode.Move, Operands: [_, LocalVariable { Type: { IsValueType: true, IsEnumType: false } sourceType } source] } def]
                || def.NativeReadSize != width || TypeSizes.IsScalarValueType(sourceType) || TypeSizes.UnboxedSize(sourceType, 8) < width) continue;
            var start = ChainOffset(field);
            if (NativeStructCopyRecovery.Leaves(owner, root, start, width, method) is not { Length: > 0 } to
                || NativeStructCopyRecovery.Leaves(sourceType, source, 0, width, method) is not { } from || from.Length != to.Length) continue;
            var replacement = new List<Instruction>();
            for (var k = 0; k < to.Length && replacement != null; k++)
            {
                if (to[k].Offset != from[k].Offset || to[k].Width != from[k].Width || to[k].Type.FullName != from[k].Type.FullName
                    || NestedFieldAccess.Find(owner, root, start + to[k].Offset, to[k].Width, method) is not { } target || ThroughGeneric(target)
                    || NestedFieldAccess.Find(sourceType, source, from[k].Offset, from[k].Width, method) is not { } value || ThroughGeneric(value)) { replacement = null; break; }
                replacement.Add(new Instruction(store.Index, OpCode.Move, target, value) { NativeAddress = store.NativeAddress, NativeWriteSize = to[k].Width });
            }
            if (replacement == null || replacement.Count == 0) continue;
            // the source is not written between the piece's read and the store
            var defBlock = graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(def));
            if (!ReferenceEquals(defBlock, block) || block.Instructions.IndexOf(def) > n
                || block.Instructions.Skip(block.Instructions.IndexOf(def) + 1).Take(n - block.Instructions.IndexOf(def) - 1)
                    .Any(i => ReferenceEquals(i.Destination, source) || i.Operands.Any(o => o is AddressOf { Target: var t } && ReferenceEquals(t, source)))) continue;
            block.Instructions.RemoveAt(n);
            block.Instructions.InsertRange(n, replacement);
            n += replacement.Count - 1;
            if (!graph.Instructions.Any(i => !ReferenceEquals(i, def) && i.Operands.Skip(i.Destination != null ? 1 : 0).Any(o => ReferenceEquals(o, piece)
                    || o is FieldReference fr && ReferenceEquals(fr.Local, piece) || o is MemoryOperand { Base: var mb } && ReferenceEquals(mb, piece))))
            {
                block.Instructions.Remove(def);
                n--;
            }
            count++;
        }
        return count;

        static LocalVariable? Root(FieldReference f) { while (f.Parent != null) f = f.Parent; return f.Local; }
        static long ChainOffset(FieldReference f) { long total = 0; for (var link = f; link != null; link = link.Parent) total += link.Offset; return total; }
    }

    // (gap-battleui r4, CameraData.Factory: dofParam = default as `stp xzr, xzr`, resolved to `this.dofParam = 0` of 8 bytes, the
    // other 8 bytes as leaf stores) a zero narrower than the struct field it starts: a zero into each scalar leaf of those bytes
    private static int SplitPartialZeroStores(MethodAnalysisContext method, Cpp2IL.Core.Graphs.ISILControlFlowGraph graph)
    {
        var count = 0;
        foreach (var block in graph.Blocks)
        for (var n = 0; n < block.Instructions.Count; n++)
        {
            var store = block.Instructions[n];
            if (store is not { OpCode: OpCode.Move, NativeWriteSize: > 0 and var width, Operands: [FieldReference { Field.FieldType: { IsValueType: true, IsEnumType: false } fieldType } field, Immediate { Value: 0 }] }
                || TypeSizes.IsScalarValueType(fieldType) || fieldType is GenericInstanceTypeAnalysisContext || TypeSizes.UnboxedSize(fieldType, 8) is var size && size <= width
                || Root(field) is not { } root || Owner(root) is not { } owner) continue;
            var start = ChainOffset(field);
            if (NativeStructCopyRecovery.Leaves(owner, root, start, width, method) is not { } leaves) continue;
            var replacement = new List<Instruction>();
            foreach (var leaf in leaves)
            {
                if (NestedFieldAccess.Find(owner, root, start + leaf.Offset, leaf.Width, method) is not { } target || ThroughGeneric(target)) { replacement = null; break; }
                IOperand zero = (FieldStorage(leaf.Type) ?? leaf.Type).FullName switch { "System.Single" => new FloatLiteral(0), "System.Double" => new DoubleLiteral(0), _ => new Immediate(0) };
                replacement.Add(new Instruction(store.Index, OpCode.Move, target, zero) { NativeAddress = store.NativeAddress, NativeWriteSize = leaf.Width });
            }
            if (replacement == null || replacement.Count == 0) continue;
            block.Instructions.RemoveAt(n);
            block.Instructions.InsertRange(n, replacement);
            n += replacement.Count - 1;
            count++;
        }
        return count;

        static LocalVariable? Root(FieldReference f) { while (f.Parent != null) f = f.Parent; return f.Local; }
        static long ChainOffset(FieldReference f) { long total = 0; for (var link = f; link != null; link = link.Parent) total += link.Offset; return total; }
    }

    // every definition of `value` (out of SSA) a move of an integer constant or of an integer-typed local, its type the struct
    // only (or unset)
    // (gap-verify r8) or the value is an integer exactly as wide as the store (UgPokeLottery.PokeSlot..ctor: TypeAndSize's ctor
    // inlined as `str x10, [x19, #0x18]` of size | (type & 0xff) << 32 - the first 8 bytes of the 12-byte ts, its bit-insert
    // web typed UInt64): the bytes of that integer, little-endian, are the leaves the store covers
    private static bool IntegerOfWidth(LocalVariable value, int width) => (value.Type?.FullName, width) is
        ("System.Int64" or "System.UInt64", 8) or ("System.Int32" or "System.UInt32", 4) or ("System.Int16" or "System.UInt16", 2);

    private static bool IntegerDefined(Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, LocalVariable value, TypeAnalysisContext structType)
    {
        if (value.Type != null && !TrivialConstructorRecovery.SameType(value.Type, structType)) return false;
        var defs = graph.Instructions.Where(i => ReferenceEquals(i.Destination, value)).ToList();
        return defs.Count > 0 && defs.All(d => d is { OpCode: OpCode.Move, Operands: [_, Immediate] }
            || d is { OpCode: OpCode.Move, Operands: [_, LocalVariable { Type.FullName: "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" }] });
    }

    // a leaf reached through a closed generic struct (Nullable<T>, ValueTuple...): its per-instantiation layout and private fields
    // are not this rule's (SetWarp's Nullable<LOCATION_WORK> stayed whole)
    private static bool ThroughGeneric(FieldReference leaf)
    {
        for (var link = leaf; link != null; link = link.Parent)
            if (link.Field.FieldType is GenericInstanceTypeAnalysisContext || link.Field.DeclaringType is GenericInstanceTypeAnalysisContext
                || link.Field.DeclaringType is { } d && AddressedStackFieldStoreRecovery.PrivateFrameworkLayout(d)) return true;
        return false;
    }

    // a struct local living in the frame (not a parameter, the return buffer or `this`)
    private static bool FrameLocal(LocalVariable local) => local is { ParameterIndex: < 0, IsReturnBuffer: false, IsThis: false }
        && local.Register.Name is { } name && name.StartsWith("stack_", System.StringComparison.Ordinal);

    private static TypeAnalysisContext? FieldStorage(TypeAnalysisContext type)
        => type.IsEnumType ? type.EnumUnderlyingType : type.IsValueType ? type : null;

    // the type whose layout the root's bytes are: a struct value / ref, or an object (not arrays, statics, pointers)
    private static TypeAnalysisContext? Owner(LocalVariable root) => root.Type switch
    {
        ByRefTypeAnalysisContext { ElementType: { IsValueType: true, IsEnumType: false } e } when !TypeSizes.IsScalarValueType(e) && !e.HasAnyGenericParameters() => e,
        { IsValueType: true, IsEnumType: false } v when !TypeSizes.IsScalarValueType(v) && !v.HasAnyGenericParameters() && v is not GenericInstanceTypeAnalysisContext => v,
        { IsValueType: false } c when c is not (SzArrayTypeAnalysisContext or PointerTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext
            or RuntimeClassTypeAnalysisContext or GenericInstanceTypeAnalysisContext) && !c.HasAnyGenericParameters() => c,
        _ => null
    };

    private static IEnumerable<LocalVariable> Locals(IOperand operand) => operand switch
    {
        LocalVariable l => [l],
        AddressOf a => Locals(a.Target),
        MemoryOperand m => (m.Base != null ? Locals(m.Base) : []).Concat(m.Index != null ? Locals(m.Index) : []),
        FieldReference f => f.Parent != null ? Locals(f.Parent).Append(f.Local) : [f.Local],
        ArrayAccess a => Locals(a.Array).Concat(Locals(a.Index)),
        _ => []
    };
}
