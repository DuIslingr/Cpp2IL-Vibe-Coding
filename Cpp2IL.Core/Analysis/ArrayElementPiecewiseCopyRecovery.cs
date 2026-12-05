using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) `arr[0] = info` for a struct element is compiled as pieces: the reference field through the element's address (for
// the write barrier), the rest as raw stores - `str x8, [x20, #0x20]` of the first 8 bytes of the stack value (ballId + two bools,
// lifted as the whole local with a native width of 8) and `strb w9, [x20, #0x30]` of info.sealCnt. Each piece alone is a partial
// write the array model cannot name. When, in one block with no call between, the pieces written to one constant element come
// from one struct local S - its first bytes, S.f at f's own offset, or a value read from S.f - and together cover every instance
// field of the element, they are the whole copy: the last piece becomes arr[k] = S, the others go. Anything else that touches the
// element or S between the pieces, or a piece from another source, leaves them as they were (refused downstream).
public static class ArrayElementPiecewiseCopyRecovery
{
    private sealed class Group
    {
        public readonly List<Instruction> Pieces = [];
        public readonly List<(long Start, long End)> Bytes = [];
        public readonly HashSet<FieldAnalysisContext> Fields = [];
        public readonly List<Instruction> Reads = [];
        public bool Packed;
        public LocalVariable? Source;
        // (BDSP fork) or a struct-typed field read whole (this.worldPosition): S is that field
        public FieldReference? FieldSource;
        public bool Bad;
    }

    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var all = graph.Instructions.ToList();
        var definitions = all.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.Count() == 1 ? g.Single() : null);
        var count = 0;
        foreach (var block in graph.Blocks)
        {
            // (array, index local or null, constant index)
            var groups = new Dictionary<(LocalVariable Array, LocalVariable? IndexLocal, long Index), Group>();
            // element address locals defined in this block: E = &arr[k]
            var elementAddresses = new Dictionary<LocalVariable, (LocalVariable Array, LocalVariable? IndexLocal, long Index)>();
            foreach (var instruction in block.Instructions)
            {
                if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable e, AddressOf { Target: ArrayAccess { Array: var a, Index: var at } }] }
                    && definitions.GetValueOrDefault(e) != null)
                {
                    if (at is Immediate k) elementAddresses[e] = (a, null, k.Value);
                    else if (at is LocalVariable atLocal) elementAddresses[e] = (a, Canonical(atLocal, definitions), 0);
                }
                if (instruction.OpCode != OpCode.Move || instruction.Operands.Count != 2) continue;
                // a raw store into a constant element of a struct array, or into arr[i] through arr + i*size (madd x8, x9, x10, x8)
                if (instruction.Operands[0] is MemoryOperand { Index: null } memory && instruction.NativeWriteSize > 0
                    && ElementOf(memory, definitions, method) is var (array, indexLocal, index, offset, element, stride) && array != null)
                {
                    var width = instruction.NativeWriteSize;
                    if (!groups.TryGetValue((array, indexLocal, index), out var group)) groups[(array, indexLocal, index)] = group = new Group();
                    group.Pieces.Add(instruction);
                    // (BDSP fork) a register packed from S's fields (the struct argument's x1: Count | VanishNew << 32 | ...)
                    if (instruction.Operands[1] is LocalVariable packed && Packed(packed, definitions, offset, width, element) is var (packedSource, packedFields)
                        && packedSource != null)
                    {
                        Bind(group, packedSource);
                        group.Packed = true;
                        foreach (var f in packedFields!) group.Fields.Add(f);
                        group.Bytes.Add((offset, offset + width));
                        continue;
                    }
                    // (BDSP fork) bytes read through a `ref T` at the same offset (new Vector3[] { goalPos }: ldr x8, [x19];
                    // str x8, [x0, #0x20] - the source is *ref)
                    if (instruction.Operands[1] is LocalVariable refRead
                        && definitions.GetValueOrDefault(refRead) is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: LocalVariable { Type: ByRefTypeAnalysisContext { ElementType: { } rt } } viaRef, Index: null } rm] } refDefinition
                        && TrivialConstructorRecovery.SameType(rt, element) && rm.Addend == offset && refDefinition.NativeReadSize == width)
                    {
                        Bind(group, viaRef);
                        group.Bytes.Add((offset, offset + width));
                        group.Reads.Add(refDefinition);
                        continue;
                    }
                    // (BDSP fork) the first bytes of a struct FIELD read whole into a register (logPosition[0] = worldPosition:
                    // ldr x9, [x0, #worldPosition] -> [arr + 0x20])
                    if (instruction.Operands[1] is LocalVariable fieldRead && offset == 0 && width <= stride
                        && definitions.GetValueOrDefault(fieldRead) is { OpCode: OpCode.Move, Operands: [_, FieldReference { Parent: null } wholeField] } fieldDefinition
                        && !wholeField.Field.IsStatic && TrivialConstructorRecovery.SameType(wholeField.Field.FieldType, element))
                    {
                        BindField(group, wholeField);
                        group.Bytes.Add((0, width));
                        group.Reads.Add(fieldDefinition);
                        continue;
                    }
                    // (gap-memory r29) bytes of a wrapper struct local W whose instance field at offset 0 is of the element's type
                    // (capsuleDatas[i] = capsuleComm.capsule: `ldp x8, x10, [sp, #0x20]; ldr x9, [sp, #0x30]` - W read whole for its
                    // first 8 bytes, [W + 8], and W.capsule.AffixSealDatas): the source is the field W.f, copied by FieldSourceCopy
                    if (instruction.Operands[1] is LocalVariable wrapperRead && offset + width <= stride
                        && WrapperBytes(wrapperRead, definitions, element, offset, width) is var (wrapperField, wrapperDefinition) && wrapperField != null)
                    {
                        BindField(group, wrapperField);
                        group.Bytes.Add((offset, offset + width));
                        group.Reads.Add(wrapperDefinition!);
                        continue;
                    }
                    switch (instruction.Operands[1])
                    {
                        // the first bytes of the whole value
                        case LocalVariable whole when offset == 0 && WholeValue(whole, definitions, element) is { } wholeSource && width <= stride:
                            Bind(group, wholeSource);
                            // the copy reads S: S must be unchanged from there to the pieces
                            if (!ReferenceEquals(wholeSource, whole)) group.Reads.Add(definitions[whole]!);
                            group.Bytes.Add((0, width));
                            break;
                        // S.f at its own offset, exactly its width
                        // (a wider native copy from there: the field and the padding after it - str x9 of the slot at sealCnt)
                        case FieldReference { Parent: null, Local: { } s } f when !f.Field.IsStatic
                                && StructElementLayout.Of(element) is { } sourceLayout && StructElementLayout.Find(sourceLayout.Fields, f.Field) is { } leaf
                                && leaf.Offset == offset && TrivialConstructorRecovery.SameType(s.Type!, element) && leaf.Width <= width && offset + width <= stride:
                            Bind(group, s);
                            group.Fields.Add(StructElementLayout.Definition(f.Field));
                            group.Bytes.Add((offset, offset + width));
                            break;
                        default:
                            group.Bad = true;
                            break;
                    }
                    continue;
                }
                // a store through the element's address: E.f = S.f (or a value read from S.f)
                if (instruction.Operands[0] is FieldReference { Parent: null, Local: { } target } stored && !stored.Field.IsStatic
                    && elementAddresses.TryGetValue(target, out var key))
                {
                    if (!groups.TryGetValue(key, out var group)) groups[key] = group = new Group();
                    group.Pieces.Add(instruction);
                    var value = instruction.Operands[1];
                    if (value is LocalVariable read && definitions.GetValueOrDefault(read) is { OpCode: OpCode.Move, Operands: [_, FieldReference readField] } readDefinition)
                    {
                        value = readField;
                        group.Reads.Add(readDefinition);
                    }
                    // (BDSP fork) or through conversions that keep at least the field's bits ((ulong)(uint)s.TotalCount into an int field)
                    else if (value is LocalVariable converted && Unconverted(converted, definitions, FieldWidth(stored.Field)) is var (origin, originDefinition)
                        && origin != null)
                    {
                        value = origin;
                        group.Reads.Add(originDefinition!);
                        group.Packed = true;
                    }
                    if (value is FieldReference { Parent: null, Local: { } s } f && StructElementLayout.SameField(f.Field, stored.Field))
                    {
                        Bind(group, s);
                        group.Fields.Add(StructElementLayout.Definition(f.Field));
                    }
                    // (BDSP fork) F.f of a struct field F (this.worldPosition.z)
                    else if (value is FieldReference { Parent: { Parent: null } parentField } nf && ReferenceEquals(nf.Field, stored.Field)
                             && !parentField.Field.IsStatic && TrivialConstructorRecovery.SameType(parentField.Field.FieldType, stored.Field.DeclaringType))
                    {
                        BindField(group, parentField);
                        group.Fields.Add(nf.Field);
                    }
                    else group.Bad = true;
                }
            }
            foreach (var ((array, indexLocal, index), group) in groups)
            {
                // only where a raw piece is left (field-by-field copies already through the element are fine as they are)
                if (group.FieldSource != null) { if (!group.Bad) count += FieldSourceCopy(block, group, array, indexLocal, index, elementAddresses); continue; }
                if (group.Bad || group.Source is not { } source || group.Pieces.Count < 2
                    || !group.Pieces.Any(p => p.Operands[0] is MemoryOperand)) continue;
                var element = ((SzArrayTypeAnalysisContext)array.Type!).ElementType;
                if (StructElementLayout.Of(element) is not { } layout) continue;
                var fields = layout.Fields;
                if (fields.Count == 0 || fields.Any(f => !group.Fields.Contains(StructElementLayout.Definition(f.Field))
                        && !group.Bytes.Any(r => r.Start <= f.Offset && f.Offset + f.Width <= r.End))) continue;
                // between the first and the last piece: no call, nothing else that names the array or S, no other write to S
                var first = block.Instructions.IndexOf(group.Pieces[0]);
                var last = block.Instructions.IndexOf(group.Pieces[^1]);
                if (first < 0 || last < 0) continue;
                // a field value read from S beforehand: in this block, and S unchanged from that read on
                // (S never written at all - checked below for packed groups - lets the reads be anywhere before)
                if (group.Reads.Select(r => block.Instructions.IndexOf(r)).ToList() is var reads && reads.Any(r => r < 0) && !group.Packed) continue;
                first = reads.Where(r => r >= 0).Append(first).Min();
                var addresses = elementAddresses.Where(p => p.Value == (array, indexLocal, index)).Select(p => p.Key).ToList();
                var clean = true;
                for (var n = first; n <= last && clean; n++)
                {
                    var i = block.Instructions[n];
                    if (group.Pieces.Contains(i) || group.Reads.Contains(i)) continue;
                    if (addresses.Any(e => i.Operands.Any(o => Names(o, e))) && !(i.Destination is LocalVariable ed && addresses.Contains(ed))) { clean = false; continue; }
                    if (i.IsCall || i.OpCode is OpCode.Return or OpCode.Jump or OpCode.ConditionalJump) clean = false;
                    else if (i.Destination is { } d && (Names(d, source) || Names(d, array))) clean = false;
                    else if (i.Operands.Any(o => Names(o, array))
                             && !(i is { OpCode: OpCode.Move, Operands: [LocalVariable e, AddressOf] } && elementAddresses.ContainsKey(e))
                             && !(i is { OpCode: OpCode.Add, Destination: LocalVariable }))
                        clean = false;
                }
                // the field values read from S before the pieces: S not written from the read to the pieces
                if (!clean) continue;
                // packed registers were read from S anywhere before: S is never written nor its address taken in the method
                if (group.Packed && all.Any(i => i.Destination is { } pd && Names(pd, source)
                        || i.Operands.Any(o => o is AddressOf ao && Names(ao, source)))) continue;
                var copy = group.Pieces[^1];
                // (a `ref T` source: no other store between, it could be the referent)
                if (source.Type is ByRefTypeAnalysisContext
                    && block.Instructions.Skip(first).Take(last - first + 1).Any(i => !group.Pieces.Contains(i) && !group.Reads.Contains(i)
                        && (i.Destination is not (null or LocalVariable) || i.Operands.Count > 0 && i.Operands[0] is MemoryOperand or FieldReference or ArrayAccess && i.OpCode == OpCode.Move
                            && i.Destination is not LocalVariable))) continue;
                copy.SetOperands(new ArrayAccess(array, indexLocal != null ? indexLocal : new Immediate(index)),
                    source.Type is ByRefTypeAnalysisContext ? new MemoryOperand(source, null, 0, 0) : source);
                copy.NativeWriteSize = 0;
                foreach (var piece in group.Pieces.Take(group.Pieces.Count - 1)) { piece.OpCode = OpCode.Nop; piece.SetOperands(); }
                count++;
            }
        }
        count += ToStorage(method, graph, definitions);
        count += ToReference(graph, definitions);
        count += FromReference(graph, definitions);
        // (BDSP fork) a by-value struct parameter over 16 bytes arrives as a pointer to the caller's copy (AAPCS64): a whole read
        // through that pointer ([sourceRT], all of RenderTargetIdentifier's bytes) is the parameter's value
        var traceParameters = Environment.GetEnvironmentVariable("CPP2IL_TRACE_BYVALUE") == method.UnderlyingPointer.ToString("X");
        foreach (var read in graph.Instructions)
        {
            if (traceParameters && read is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: LocalVariable tb }] } && method.ParameterLocals.Contains(tb))
                Console.Error.WriteLine($"byvalue {read} read={read.NativeReadSize} defined={definitions.ContainsKey(tb)} size={(tb.Type == null ? -1 : TypeSizes.UnboxedSize(tb.Type, 8))}");
            if (read is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: LocalVariable { Type: { IsValueType: true, IsEnumType: false } pt } parameter, Index: null, Addend: 0 }] }
                && method.ParameterLocals.Contains(parameter) && !definitions.ContainsKey(parameter) && !TypeSizes.IsScalarValueType(pt)
                && !pt.HasAnyGenericParameters() && pt is not GenericInstanceTypeAnalysisContext
                && TypeSizes.UnboxedSize(pt, 8) is var psize and > 16 && read.NativeReadSize is var r && (r == 0 || r == psize)
                && read.Operands[0] is LocalVariable destination && (destination.Type == null || TrivialConstructorRecovery.SameType(destination.Type, pt)))
            {
                destination.Type ??= pt;
                read.SetOperand(1, parameter);
                read.NativeReadSize = 0;
                count++;
            }
        }
        if (count > 0) DeadCodeEliminator.Run(graph);
        return count;

        static void BindField(Group group, FieldReference source)
        {
            if (group.Source != null) group.Bad = true;
            else if (group.FieldSource == null) group.FieldSource = source;
            else if (!ReferenceEquals(group.FieldSource.Field, source.Field) || !ReferenceEquals(group.FieldSource.Local, source.Local)) group.Bad = true;
        }

        static void Bind(Group group, LocalVariable source)
        {
            if (group.FieldSource != null) { group.Bad = true; return; }
            if (group.Source == null) group.Source = source;
            else if (!ReferenceEquals(group.Source, source)) group.Bad = true;
        }
    }

    // (BDSP fork) the other direction: `return arr[i]` into the hidden return buffer (or s = arr[i] into a struct local) copied in
    // pieces - ldr x9, [x8, #0x20]; str x9, [x19]; ldp x9, x10, [x8, #0x28]; stp ... (FieldObjWork.Get, a 68-byte element): every
    // store [D + c] takes the element's bytes at c (directly, or through a temp read only there), the pieces cover every field, one
    // block, no call or other store between the first read and the last store -> D = arr[i]
    private static int ToStorage(MethodAnalysisContext method, Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, Dictionary<LocalVariable, Instruction?> definitions)
    {
        var count = 0;
        var uses = new Dictionary<LocalVariable, int>();
        foreach (var i in graph.Instructions)
            for (var k = 0; k < i.Operands.Count; k++)
                if (!(k == 0 && i.Destination != null && ReferenceEquals(i.Operands[0], i.Destination)))
                    foreach (var l in Locals(i.Operands[k])) uses[l] = uses.GetValueOrDefault(l) + 1;
        foreach (var block in graph.Blocks)
        {
            var groups = new Dictionary<(LocalVariable Storage, LocalVariable Array, LocalVariable? IndexLocal, long Index), List<(Instruction Store, Instruction? Load, long Start, int Width)>>();
            var elementAddresses = new Dictionary<LocalVariable, (LocalVariable Array, LocalVariable? IndexLocal, long Index)>();
            foreach (var store in block.Instructions)
            {
                if (store is { OpCode: OpCode.Move, Operands: [LocalVariable e, AddressOf { Target: ArrayAccess { Array: var ea, Index: var at } }] }
                    && definitions.GetValueOrDefault(e) != null)
                {
                    if (at is Immediate ek) elementAddresses[e] = (ea, null, ek.Value);
                    else if (at is LocalVariable atLocal) elementAddresses[e] = (ea, Canonical(atLocal, definitions), 0);
                }
                // a field already resolved on both sides: s.f = (&arr[i]).f
                if (store is { OpCode: OpCode.Move, Operands: [FieldReference { Parent: null, Local: { } fieldStorage } to, FieldReference { Parent: null, Local: { } fromElement } from] }
                    && ReferenceEquals(to.Field, from.Field) && !to.Field.IsStatic && elementAddresses.TryGetValue(fromElement, out var fieldKey)
                    && fieldStorage.Type is { IsValueType: true })
                {
                    var key0 = (fieldStorage, fieldKey.Array, fieldKey.IndexLocal, fieldKey.Index);
                    if (!groups.TryGetValue(key0, out var list0)) groups[key0] = list0 = [];
                    list0.Add((store, null, to.Field.Offset, (int)FieldWidth(to.Field)));
                    continue;
                }
                if (store is not { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable storage, Index: null } target, var value] }
                    || store.NativeWriteSize <= 0 || storage.Type is not { IsValueType: true, IsEnumType: false } storageType
                    || TypeSizes.IsScalarValueType(storageType)) continue;
                Instruction? load = null; MemoryOperand source;
                if (value is MemoryOperand direct) source = direct;
                else if (value is LocalVariable temp && uses.GetValueOrDefault(temp) == 1
                         && definitions.GetValueOrDefault(temp) is { OpCode: OpCode.Move, Operands: [_, MemoryOperand read] } readDefinition
                         && block.Instructions.Contains(readDefinition) && readDefinition.NativeReadSize == store.NativeWriteSize)
                { source = read; load = readDefinition; }
                else continue;
                if (source.Index != null) continue;
                var (array, indexLocal, index, component, element, _) = ElementOf(source, definitions, method);
                if (array == null || component != target.Addend || !TrivialConstructorRecovery.SameType(storageType, element)) continue;
                var key = (storage, array, indexLocal, index);
                if (!groups.TryGetValue(key, out var pieces)) groups[key] = pieces = [];
                pieces.Add((store, load, component, store.NativeWriteSize));
            }
            foreach (var ((storage, array, indexLocal, index), pieces) in groups)
            {
                var element = ((SzArrayTypeAnalysisContext)array.Type!).ElementType;
                var fields = element.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0).ToList();
                if (pieces.Count < 2 || fields.Count == 0
                    || fields.Any(f => !pieces.Any(p => p.Start <= f.Offset && f.Offset + FieldWidth(f) <= p.Start + p.Width))) continue;
                var positions = pieces.SelectMany(p => p.Load == null ? new[] { p.Store } : new[] { p.Store, p.Load }).Select(i => block.Instructions.IndexOf(i)).ToList();
                var first = positions.Min(); var last = block.Instructions.IndexOf(pieces.Select(p => p.Store).OrderBy(i => block.Instructions.IndexOf(i)).Last());
                var members = new HashSet<Instruction>(pieces.SelectMany(p => p.Load == null ? new[] { p.Store } : new[] { p.Store, p.Load }));
                var clean = true;
                for (var n = first; n <= last && clean; n++)
                {
                    var i = block.Instructions[n];
                    if (members.Contains(i) || i.OpCode == OpCode.Nop) continue;
                    // another call, branch, store to memory or mention of the storage between: no
                    if (i.IsCall || i.OpCode is OpCode.Return or OpCode.Jump or OpCode.ConditionalJump
                        || i.Operands.Count > 0 && i.Operands[0] is MemoryOperand or FieldReference or ArrayAccess && i.Destination == null
                        || i.Destination is not null and not LocalVariable
                        || i.Operands.Any(o => Names(o, storage))) clean = false;
                }
                if (!clean) continue;
                var copy = block.Instructions[last];
                copy.SetOperands(storage, new ArrayAccess(array, indexLocal != null ? indexLocal : new Immediate(index)));
                copy.NativeWriteSize = 0; copy.NativeReadSize = 0;
                foreach (var member in members.Where(m => !ReferenceEquals(m, copy))) { member.OpCode = OpCode.Nop; member.SetOperands(); }
                count++;
            }
        }
        return count;
    }

    // (BDSP fork) `*ref = s` written in pieces through a `ref T` (resultRT = rt: [ref] = first 8 bytes of rt, ref.m_InstanceID =
    // rt.m_InstanceID, ..., [ref + 0x18] = rt.m_MipLevel and the field after it): every piece from one struct local S (S whole at
    // byte 0, S.f at its own offset, or a register read from one of them), together covering every field of T, one block, no call,
    // branch, other mention of the reference or write to S between -> one stobj of S
    private static int ToReference(Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, Dictionary<LocalVariable, Instruction?> definitions)
    {
        var count = 0;
        foreach (var block in graph.Blocks)
        {
            var groups = new Dictionary<LocalVariable, (List<Instruction> Pieces, List<Instruction> Reads, HashSet<FieldAnalysisContext> Fields, List<(long, long)> Bytes, LocalVariable? Source, bool Bad)>();
            foreach (var store in block.Instructions)
            {
                if (store.OpCode != OpCode.Move || store.Operands.Count != 2) continue;
                LocalVariable? reference = null; long offset = 0; int width = 0; FieldAnalysisContext? storedField = null;
                if (store.Operands[0] is MemoryOperand { Base: LocalVariable { Type: ByRefTypeAnalysisContext } b, Index: null } m && store.NativeWriteSize > 0)
                { reference = b; offset = m.Addend; width = store.NativeWriteSize; }
                else if (store.Operands[0] is FieldReference { Parent: null, Local: { Type: ByRefTypeAnalysisContext } fb } fr && !fr.Field.IsStatic)
                { reference = fb; storedField = fr.Field; offset = fr.Field.Offset; width = (int)FieldWidth(fr.Field); }
                if (reference == null || ((ByRefTypeAnalysisContext)reference.Type!).ElementType is not { IsValueType: true, IsEnumType: false } referent
                    || TypeSizes.IsScalarValueType(referent) || referent.HasAnyGenericParameters() || referent is GenericInstanceTypeAnalysisContext) continue;
                if (!groups.TryGetValue(reference, out var g)) g = ([], [], [], [], null, false);
                g.Pieces.Add(store);
                var value = store.Operands[1];
                Instruction? read = null;
                if (value is LocalVariable temp && definitions.GetValueOrDefault(temp) is { OpCode: OpCode.Move, Operands: [_, LocalVariable or FieldReference] } copy
                    && !(temp.Type != null && TrivialConstructorRecovery.SameType(temp.Type, referent) && copy.Operands[1] is FieldReference))
                { read = copy; value = copy.Operands[1]; }
                else if (value is LocalVariable converted && Unconverted(converted, definitions, width) is var (origin, originRead) && origin != null)
                { read = originRead; value = origin; }
                LocalVariable? source = null;
                if (value is LocalVariable { Type: { } st } whole && TrivialConstructorRecovery.SameType(st, referent) && offset == 0 && storedField == null)
                { source = whole; g.Bytes.Add((0, width)); }
                else if (value is FieldReference { Parent: null, Local: { Type: { } fst } sl } f && !f.Field.IsStatic && TrivialConstructorRecovery.SameType(fst, referent)
                         && f.Field.Offset == offset && (storedField == null ? FieldWidth(f.Field) <= width : ReferenceEquals(storedField, f.Field)))
                { source = sl; g.Fields.Add(f.Field); g.Bytes.Add((offset, offset + Math.Max(width, FieldWidth(f.Field)))); }
                if (source == null || g.Source != null && !ReferenceEquals(g.Source, source)) g.Bad = true;
                else g.Source = source;
                if (read != null) g.Reads.Add(read);
                groups[reference] = g;
            }
            foreach (var (reference, g) in groups)
            {
                if (g.Bad || g.Source is not { } source || g.Pieces.Count < 2 || !g.Pieces.Any(p => p.Operands[0] is MemoryOperand)) continue;
                var referent = ((ByRefTypeAnalysisContext)reference.Type!).ElementType;
                var size = TypeSizes.UnboxedSize(referent, 8);
                var fields = referent.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0).ToList();
                if (fields.Count == 0 || g.Bytes.Any(r => r.Item2 > size)
                    || fields.Any(f => !g.Fields.Contains(f) && !g.Bytes.Any(r => r.Item1 <= f.Offset && f.Offset + FieldWidth(f) <= r.Item2))) continue;
                var positions = g.Pieces.Concat(g.Reads).Select(i => block.Instructions.IndexOf(i)).ToList();
                if (positions.Any(p => p < 0)) continue;
                var first = positions.Min(); var last = g.Pieces.Select(i => block.Instructions.IndexOf(i)).Max();
                var members = new HashSet<Instruction>(g.Pieces.Concat(g.Reads));
                var clean = true;
                for (var n = first; n <= last && clean; n++)
                {
                    var i = block.Instructions[n];
                    if (members.Contains(i) || i.OpCode == OpCode.Nop) continue;
                    if (i.IsCall || i.OpCode is OpCode.Return or OpCode.Jump or OpCode.ConditionalJump
                        || i.Operands.Any(o => Names(o, reference))
                        || i.Destination is { } d && Names(d, source)
                        || i.Operands.Count > 0 && i.Operands[0] is MemoryOperand or FieldReference && Names(i.Operands[0], source)) clean = false;
                }
                if (!clean) continue;
                var copy = block.Instructions[last];
                copy.SetOperands(new MemoryOperand(reference, null, 0, 0), source);
                copy.NativeWriteSize = 0; copy.NativeReadSize = 0;
                foreach (var piece in g.Pieces.Where(p => !ReferenceEquals(p, copy))) { piece.OpCode = OpCode.Nop; piece.SetOperands(); }
                count++;
            }
        }
        return count;
    }

    // (gap-memory r11) the reverse: `D = *ref` read in pieces, D a struct field O.F or the referent of another `ref T`
    // (FieldObjectMoveCode.MoveCodeUpdate: playerPosition = pWorld is `ldr x8, [x22]; ldr w9, [x22, #8]; stur x8, [x19, #0x34];
    // str w9, [x19, #0x3c]` - lifted as this.playerPosition = (8 bytes of *pWorld) and this.playerPosition.z = pWorld.z, the
    // 8-byte read of a 12-byte referent a partial managed-byref load the IL cannot express; CalcRockClimbingTargetPosition:
    // standPos = climbEnd the same way between two refs). Every piece a store into D (its first bytes, or one of its leaves) of
    // a value read from the same `ref T` R at the same offset (its first bytes, or the same leaf), together covering every field
    // of T, one block, no call or branch between the first read and the last store, no other store except into R's own leaves
    // whose bytes no earlier piece read covers (climbEnd.z = v before standPos.z = climbEnd.z: the copy at the end sees it too),
    // no redefinition of R or D's root -> D = *R, the reads gone when nothing else uses them.
    private static int FromReference(Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, Dictionary<LocalVariable, Instruction?> definitions)
    {
        var count = 0;
        static TypeAnalysisContext? Referent(LocalVariable l) => l.Type is ByRefTypeAnalysisContext { ElementType: { } e } ? e : null;
        // (gap-battlelogic r4) the destination may also be a typed pointer to the struct (`RAIDBOSS_CAPTURE_RESULT_Copy(ref *m_sendData_CoopCapResult,
        // data)` inlined into ServerRequestGenerator.SetSendData_RaidBossCaptureResult: two 16-byte pieces into the pointer)
        static TypeAnalysisContext? Target(LocalVariable l) => Referent(l) ?? (l.Type is PointerTypeAnalysisContext { ElementType: { IsValueType: true } pe } ? pe : null);
        foreach (var block in graph.Blocks)
        {
            // key: (root local, field or null for a ref destination)
            var groups = new Dictionary<(LocalVariable, FieldAnalysisContext?), (IOperand Target, TypeAnalysisContext Type, List<Instruction> Pieces, List<Instruction> Reads, List<(long, long)> Bytes, LocalVariable? Reference, bool Bad)>();
            foreach (var store in block.Instructions)
            {
                if (store is not { OpCode: OpCode.Move, Operands: [var destination, LocalVariable value] }) continue;
                (LocalVariable, FieldAnalysisContext?) key; IOperand target; TypeAnalysisContext? type; long offset; long width; FieldAnalysisContext? leaf = null;
                switch (destination)
                {
                    case FieldReference { Parent: null, Local: { } o } root when !root.Field.IsStatic && Referent(o) == null:
                        key = (o, root.Field); target = root; type = root.Field.FieldType; offset = 0; width = store.NativeWriteSize; break;
                    case FieldReference { Parent: { Parent: null, Local: { } o } root } child when !root.Field.IsStatic && Referent(o) == null:
                        key = (o, root.Field); target = root; type = root.Field.FieldType; leaf = child.Field; offset = child.Offset; width = FieldWidth(child.Field); break;
                    // (any offset: `*dest = src` as ldp/stp pairs at +0, +0x10 - ServerSendData.RAIDBOSS_CAPTURE_RESULT_Copy)
                    case MemoryOperand { Base: LocalVariable r2, Index: null } m2 when Target(r2) != null && m2.Addend >= 0:
                        key = (r2, null); type = Target(r2); offset = m2.Addend; width = store.NativeWriteSize;
                        target = r2.Type is PointerTypeAnalysisContext ? new PointerAccess(r2, null, 0, 0, type!) : new MemoryOperand(r2, null, 0, 0); break;
                    case FieldReference { Parent: null, Local: { } r2 } f2 when Referent(r2) != null && !f2.Field.IsStatic:
                        key = (r2, null); target = new MemoryOperand(r2, null, 0, 0); type = Referent(r2); leaf = f2.Field; offset = f2.Offset; width = FieldWidth(f2.Field); break;
                    default: continue;
                }
                if (type is not { IsValueType: true, IsEnumType: false } || TypeSizes.IsScalarValueType(type) || type.HasAnyGenericParameters()
                    || type is GenericInstanceTypeAnalysisContext || width <= 0) continue;
                if (!groups.TryGetValue(key, out var g)) g = (target, type, [], [], [], null, false);
                g.Pieces.Add(store);
                LocalVariable? reference = null;
                var read = definitions.GetValueOrDefault(value);
                if (leaf == null
                    && read is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: LocalVariable r, Index: null } rm] } && rm.Addend == offset
                    && Referent(r) is { } rt && TrivialConstructorRecovery.SameType(rt, type) && read.NativeReadSize == width)
                    reference = r;
                else if (leaf != null && read is { OpCode: OpCode.Move, Operands: [_, FieldReference { Parent: null, Local: { } lr } source] }
                    && Referent(lr) is { } lt && TrivialConstructorRecovery.SameType(lt, type) && source.Field.Name == leaf.Name && source.Offset == offset)
                    reference = lr;
                if (reference == null || g.Reference != null && !ReferenceEquals(g.Reference, reference)) g.Bad = true;
                else { g.Reference = reference; g.Reads.Add(read!); g.Bytes.Add((offset, offset + width)); }
                groups[key] = g;
            }
            foreach (var ((owner, _), g) in groups)
            {
                if (g.Bad || g.Reference is not { } reference || g.Pieces.Count < 2 || ReferenceEquals(reference, owner)) continue;
                var size = TypeSizes.UnboxedSize(g.Type, 8);
                var fields = g.Type.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0).ToList();
                // every field's bytes covered by the union of the pieces (a fixed buffer spans two 8-byte pieces)
                var covered = new bool[Math.Max(0, size)];
                if (fields.Count == 0 || size <= 0 || g.Bytes.Any(r => r.Item1 < 0 || r.Item2 > size)) continue;
                foreach (var (lo, hi) in g.Bytes) for (var b = lo; b < hi; b++) covered[b] = true;
                if (fields.Any(f => FieldWidth(f) <= 0 || Enumerable.Range((int)f.Offset, (int)FieldWidth(f)).Any(b => b >= size || !covered[b]))) continue;
                var positions = g.Pieces.Concat(g.Reads).Select(i => block.Instructions.IndexOf(i)).ToList();
                if (positions.Any(p => p < 0)) continue;
                var first = positions.Min(); var last = g.Pieces.Select(i => block.Instructions.IndexOf(i)).Max();
                if (g.Reads.Any(r => block.Instructions.IndexOf(r) > last)) continue;
                var members = new HashSet<Instruction>(g.Pieces.Concat(g.Reads));
                var clean = true;
                for (var n = first; n <= last && clean; n++)
                {
                    var i = block.Instructions[n];
                    if (members.Contains(i) || i.OpCode == OpCode.Nop) continue;
                    if (i.IsCall || i.OpCode is OpCode.Return or OpCode.Jump or OpCode.ConditionalJump or OpCode.IndirectCall
                        || i.Destination is { } d && (Names(d, reference) || Names(d, owner))) { clean = false; break; }
                    if (i.Operands.Count == 0 || i.Operands[0] is not (MemoryOperand or FieldReference or ArrayAccess)) continue;
                    // a store into one of R's own leaves: fine when no piece read before it covers its bytes
                    if (i.Operands[0] is FieldReference { Parent: null, Local: { } sl } sf && ReferenceEquals(sl, reference) && !sf.Field.IsStatic)
                    {
                        var (lo, hi) = (sf.Offset, sf.Offset + FieldWidth(sf.Field));
                        var at = n;
                        if (g.Reads.Any(r => block.Instructions.IndexOf(r) < at && r.Operands[1] switch
                            {
                                MemoryOperand rmo => rmo.Addend < hi && lo < rmo.Addend + r.NativeReadSize,
                                FieldReference rf => rf.Offset < hi && lo < rf.Offset + FieldWidth(rf.Field),
                                _ => true
                            })) clean = false;
                        continue;
                    }
                    clean = false;
                }
                if (!clean) continue;
                var values = new HashSet<LocalVariable>(g.Reads.Select(r => (LocalVariable)r.Operands[0]));
                if (graph.Instructions.Any(i => !members.Contains(i) && i.Operands.Any(o => o is LocalVariable l && values.Contains(l)))) continue;
                var copy = block.Instructions[last];
                var target = g.Target is FieldReference root ? new FieldReference(root.Field, root.Local, root.Offset) : g.Target;
                copy.SetOperands(target, new MemoryOperand(reference, null, 0, 0));
                copy.NativeWriteSize = 0; copy.NativeReadSize = 0;
                foreach (var dead in members.Where(p => !ReferenceEquals(p, copy))) { dead.OpCode = OpCode.Nop; dead.SetOperands(); }
                count++;
            }
        }
        return count;
    }

    private static IEnumerable<LocalVariable> Locals(IOperand operand)
    {
        switch (operand)
        {
            case LocalVariable l: yield return l; break;
            case MemoryOperand m:
                if (m.Base is LocalVariable b) yield return b;
                if (m.Index is LocalVariable x) yield return x;
                break;
            case FieldReference f:
                yield return f.Local;
                if (f.Parent != null) foreach (var p in Locals(f.Parent)) yield return p;
                break;
            case AddressOf a: foreach (var t in Locals(a.Target)) yield return t; break;
            case ArrayAccess a:
                yield return a.Array;
                foreach (var t in Locals(a.Index)) yield return t;
                break;
            case ArrayLength l: yield return l.Array; break;
        }
    }

    // the element a raw store writes: [arr + 0x20 + k*size + c] (constant k), or [B + 0x20 + c] with B = arr + i*size (one definition
    // each; i an integer local of one definition or a parameter)
    internal static (LocalVariable? Array, LocalVariable? IndexLocal, long Index, long Offset, TypeAnalysisContext Element, long Stride) ElementOf(
        MemoryOperand memory, Dictionary<LocalVariable, Instruction?> definitions, MethodAnalysisContext method)
    {
        // (gap-e2e) closed generic value types too (ValueTuple`3<int, int, int>[]), laid out per instantiation
        static bool StructElement(TypeAnalysisContext? e) => StructElementLayout.Of(e) != null;
        static long ElementSize(TypeAnalysisContext e) => StructElementLayout.Of(e)?.Size ?? 0;
        if (memory.Base is LocalVariable { Type: SzArrayTypeAnalysisContext { ElementType: var element } } array && StructElement(element)
            && ElementSize(element) is var stride and > 0 && memory.Addend >= 0x20)
            return (array, null, (memory.Addend - 0x20) / stride, (memory.Addend - 0x20) % stride, element, stride);
        if (memory.Base is LocalVariable sum && definitions.GetValueOrDefault(sum) is { OpCode: OpCode.Add, Operands: [_, LocalVariable x, LocalVariable y] })
        {
            var (a, t) = x.Type is SzArrayTypeAnalysisContext ? (x, y) : (y, x);
            if (a.Type is SzArrayTypeAnalysisContext { ElementType: var e } && StructElement(e) && ElementSize(e) is var size and > 0
                && definitions.GetValueOrDefault(t) is { } scale && memory.Addend >= 0x20 && memory.Addend - 0x20 < size
                && (scale is { OpCode: OpCode.Multiply, Operands: [_, LocalVariable i1, Immediate { Value: var m }] } && m == size ? i1
                    : scale is { OpCode: OpCode.ShiftLeft, Operands: [_, LocalVariable i2, Immediate { Value: >= 0 and < 16 } sh] } && 1L << (int)sh.Value == size ? i2
                    : null) is { Type.FullName: "System.Int32" or "System.Int64" or "System.UInt32" or "System.UInt64" } i
                && (method.ParameterLocals.Contains(i) ? !definitions.ContainsKey(i) : definitions.GetValueOrDefault(i) != null)
                && (method.ParameterLocals.Contains(a) ? !definitions.ContainsKey(a) : definitions.GetValueOrDefault(a) != null))
                return (a, Canonical(i, definitions), 0, memory.Addend - 0x20, e, size);
        }
        return (null, null, 0, 0, null!, 0);
    }

    // a value packed little-endian from fields of one struct local S: Or / ShiftLeft (bytes) / widening conversions of S.f reads,
    // each field at the byte its shift names, and every field of the element inside [offset, offset + width) among them
    private static (LocalVariable? Source, List<FieldAnalysisContext>? Fields) Packed(LocalVariable value, Dictionary<LocalVariable, Instruction?> definitions,
        long offset, int width, TypeAnalysisContext element)
    {
        var leaves = new List<(FieldReference Field, long Shift)>();
        bool Walk(IOperand operand, long shift, int depth)
        {
            if (depth > 40) return false;
            if (operand is FieldReference { Parent: null } read) { leaves.Add((read, shift)); return true; }
            if (operand is not LocalVariable local || definitions.GetValueOrDefault(local) is not { } d) return false;
            switch (d)
            {
                case { OpCode: OpCode.Or, Operands: [_, var a, var b] }: return Walk(a, shift, depth + 1) && Walk(b, shift, depth + 1);
                case { OpCode: OpCode.ShiftLeft, Operands: [_, var x, Immediate { Value: var k }] } when k % 8 == 0 && k is >= 0 and < 64:
                    return Walk(x, shift + k, depth + 1);
                case { OpCode: OpCode.Move, Operands: [_, var x] }: return Walk(x, shift, depth + 1);
                // a conversion keeping all the bits it is given (never narrower than its source)
                case { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext to, TypeAnalysisContext from, var x] }
                    when TypeSizes.IsScalarValueType(to) && TypeSizes.IsScalarValueType(from)
                         && TypeSizes.UnboxedSize(to, 8) >= TypeSizes.UnboxedSize(from, 8)
                         && (to.IsEnumType ? to.EnumUnderlyingType : to)?.FullName is not ("System.Single" or "System.Double")
                         && (from.IsEnumType ? from.EnumUnderlyingType : from)?.FullName is not ("System.Single" or "System.Double"):
                    // a widening that sign-extends would set the bytes above the field: only zero-extension from unsigned
                    return (TypeSizes.UnboxedSize(to, 8) == TypeSizes.UnboxedSize(from, 8) || IsUnsigned(from)) && Walk(x, shift, depth + 1);
                default: return false;
            }
        }
        if (!Walk(value, 0, 0) || leaves.Count < 2) return (null, null);
        var sources = leaves.Select(l => l.Field.Local).Distinct().ToList();
        if (sources is not [{ Type: { } st } source] || !TrivialConstructorRecovery.SameType(st, element)) return (null, null);
        if (StructElementLayout.Of(element) is not { } layout) return (null, null);
        foreach (var (field, shift) in leaves)
            if (field.Field.IsStatic || StructElementLayout.Find(layout.Fields, field.Field) is not { } leaf
                || leaf.Offset != offset + shift / 8 || leaf.Offset + leaf.Width > offset + width) return (null, null);
        var inside = layout.Fields.Where(f => f.Offset < offset + width && f.Offset + f.Width > offset).ToList();
        if (inside.Any(f => !leaves.Any(l => StructElementLayout.SameField(l.Field.Field, f.Field)))) return (null, null);
        return (source, leaves.Select(l => StructElementLayout.Definition(l.Field.Field)).ToList());
    }

    // (gap-e2e) the struct local whose first bytes a raw store writes: S itself, or an untyped local of one definition that copies S
    // whole (`Move x9, S` then `str x9, [arr + 0x20]`: the 8-byte half of a 12-byte ValueTuple`3 element, Item3 stored apart)
    private static LocalVariable? WholeValue(LocalVariable value, Dictionary<LocalVariable, Instruction?> definitions, TypeAnalysisContext element)
    {
        if (value.Type is { } t) return TrivialConstructorRecovery.SameType(t, element) ? value : null;
        return definitions.GetValueOrDefault(value) is { OpCode: OpCode.Move, Operands: [_, LocalVariable { Type: { } st } s] }
            && TrivialConstructorRecovery.SameType(st, element) ? s : null;
    }

    // an index through its widenings ((long)i is i): the narrowest local of one definition that carries it
    internal static LocalVariable Canonical(LocalVariable index, Dictionary<LocalVariable, Instruction?> definitions)
    {
        for (var depth = 0; depth < 6; depth++)
        {
            if (definitions.GetValueOrDefault(index) is { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext { FullName: "System.Int64" },
                    TypeAnalysisContext { FullName: "System.Int32" }, LocalVariable { Type.FullName: "System.Int32" } narrow] }
                && definitions.GetValueOrDefault(narrow) != null)
                index = narrow;
            else break;
        }
        return index;
    }

    private static (FieldReference? Field, Instruction? Read) Unconverted(LocalVariable value, Dictionary<LocalVariable, Instruction?> definitions, long width)
    {
        for (var depth = 0; depth < 6; depth++)
        {
            switch (definitions.GetValueOrDefault(value))
            {
                case { OpCode: OpCode.Move, Operands: [_, FieldReference { Parent: null } field] } read: return (field, read);
                case { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext to, TypeAnalysisContext, LocalVariable source] }
                    when TypeSizes.IsScalarValueType(to) && TypeSizes.UnboxedSize(to, 8) >= width
                         && (to.IsEnumType ? to.EnumUnderlyingType : to)?.FullName is not ("System.Single" or "System.Double"):
                    value = source;
                    continue;
                default: return (null, null);
            }
        }
        return (null, null);
    }

    private static bool IsUnsigned(TypeAnalysisContext type) => (type.IsEnumType ? type.EnumUnderlyingType ?? type : type).FullName
        is "System.Byte" or "System.UInt16" or "System.UInt32" or "System.UInt64" or "System.Boolean" or "System.Char";

    // arr[k] = F for a struct field F copied in pieces: every field covered, one block, no call / branch / store other than the pieces
    // between the first read and the last piece (any store could be F's storage)
    private static int FieldSourceCopy(Cpp2IL.Core.Graphs.Block block, Group group, LocalVariable array, LocalVariable? indexLocal, long index,
        Dictionary<LocalVariable, (LocalVariable Array, LocalVariable? IndexLocal, long Index)> elementAddresses)
    {
        var source = group.FieldSource!;
        if (group.Pieces.Count < 2 || !group.Pieces.Any(p => p.Operands[0] is MemoryOperand)) return 0;
        var element = ((SzArrayTypeAnalysisContext)array.Type!).ElementType;
        var fields = element.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0).ToList();
        if (fields.Count == 0 || fields.Any(f => !group.Fields.Contains(f)
                && !group.Bytes.Any(r => r.Start <= f.Offset && f.Offset + FieldWidth(f) <= r.End))) return 0;
        var positions = group.Pieces.Concat(group.Reads).Select(i => block.Instructions.IndexOf(i)).ToList();
        // (gap-memory r29) reads in the sole predecessor, ending in the array's bounds check (ldr w8, [arr, #0x18]; cmp; b.hs throw):
        // nothing there from the first read on writes memory, calls or writes the source
        var outside = group.Reads.Where(i => block.Instructions.IndexOf(i) < 0).ToList();
        if (outside.Count > 0 && !ReadsInGuardPredecessor(block, outside, source.Local)) return 0;
        if (group.Pieces.Any(i => block.Instructions.IndexOf(i) < 0)) return 0;
        positions = positions.Where(p => p >= 0).ToList();
        var first = outside.Count > 0 ? 0 : positions.Min();
        var last = group.Pieces.Select(i => block.Instructions.IndexOf(i)).Max();
        var addresses = elementAddresses.Where(p => p.Value == (array, indexLocal, index)).Select(p => p.Key).ToHashSet();
        for (var n = first; n <= last; n++)
        {
            var i = block.Instructions[n];
            if (group.Pieces.Contains(i) || group.Reads.Contains(i) || i.OpCode == OpCode.Nop) continue;
            if (i.IsCall || i.OpCode is OpCode.Return or OpCode.Jump or OpCode.ConditionalJump) return 0;
            if (i.Destination is not (null or LocalVariable)) return 0;
            if (i.Operands.Count > 0 && i.Operands[0] is MemoryOperand or FieldReference or ArrayAccess && i.OpCode == OpCode.Move) return 0;
            if (addresses.Any(e => i.Operands.Any(o => Names(o, e))) && !(i.Destination is LocalVariable ed && addresses.Contains(ed))) return 0;
            if (i.Destination is LocalVariable dl && (ReferenceEquals(dl, array) || ReferenceEquals(dl, source.Local))) return 0;
        }
        var copy = block.Instructions[last];
        copy.SetOperands(new ArrayAccess(array, indexLocal != null ? indexLocal : new Immediate(index)), source);
        copy.NativeWriteSize = 0;
        foreach (var piece in group.Pieces.Where(p => !ReferenceEquals(p, copy))) { piece.OpCode = OpCode.Nop; piece.SetOperands(); }
        return 1;
    }

    // (gap-memory r29) `value` holds the bytes [offset, offset + width) of W.f, f the instance field at offset 0 of the struct local W's type
    // whose type is the element's: value = W (offset 0, the whole local read narrower) or value = [W + offset] of exactly width bytes
    private static (FieldReference? Field, Instruction? Definition) WrapperBytes(LocalVariable value, Dictionary<LocalVariable, Instruction?> definitions,
        TypeAnalysisContext element, long offset, int width)
    {
        if (definitions.GetValueOrDefault(value) is not { OpCode: OpCode.Move, Operands: [_, var read] } definition) return (null, null);
        LocalVariable? wrapper = read switch
        {
            LocalVariable w when offset == 0 => w,
            MemoryOperand { Base: LocalVariable w, Index: null } m when m.Addend == offset && definition.NativeReadSize == width => w,
            _ => null,
        };
        if (wrapper?.Type is not { IsValueType: true, IsEnumType: false } wrapperType || wrapperType is ByRefTypeAnalysisContext
            || TrivialConstructorRecovery.SameType(wrapperType, element)) return (null, null);
        var leading = wrapperType.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0 && f.Offset == 0
            && TrivialConstructorRecovery.SameType(f.FieldType, element)).ToList();
        if (leading is not [var field] || offset + width > TypeSizes.UnboxedSize(element, 8)) return (null, null);
        return (new FieldReference(field, wrapper, 0), definition);
    }

    // (gap-memory r29) every read sits in the block's sole predecessor, which falls into it through a final conditional jump (the
    // bounds check's throw edge leaves); from the first read to the end nothing calls, stores to memory or writes the source local
    private static bool ReadsInGuardPredecessor(Cpp2IL.Core.Graphs.Block block, List<Instruction> reads, LocalVariable source)
    {
        if (block.Predecessors is not [var predecessor] || predecessor.Instructions.Count == 0) return false;
        var at = reads.Select(r => predecessor.Instructions.IndexOf(r)).ToList();
        if (at.Any(p => p < 0)) return false;
        for (var n = at.Min(); n < predecessor.Instructions.Count; n++)
        {
            var i = predecessor.Instructions[n];
            if (reads.Contains(i) || i.OpCode == OpCode.Nop) continue;
            if (i.OpCode == OpCode.ConditionalJump && n == predecessor.Instructions.Count - 1) continue;
            if (i.IsCall || i.OpCode is OpCode.Return or OpCode.Jump or OpCode.ConditionalJump) return false;
            if (i.Destination is not (null or LocalVariable)) return false;
            if (i.Operands.Count > 0 && i.Operands[0] is MemoryOperand or FieldReference or ArrayAccess && i.OpCode == OpCode.Move) return false;
            if (i.Destination is LocalVariable d && ReferenceEquals(d, source)) return false;
        }
        return true;
    }

    private static long FieldWidth(FieldAnalysisContext field)
        => field.FieldType.IsValueType ? TypeSizes.UnboxedSize(field.FieldType, 8) : 8;

    private static bool Names(IOperand? operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        MemoryOperand m => Names(m.Base, local) || Names(m.Index, local),
        FieldReference f => ReferenceEquals(f.Local, local) || Names(f.Parent, local),
        AddressOf a => Names(a.Target, local),
        ArrayAccess a => ReferenceEquals(a.Array, local) || Names(a.Index, local),
        ArrayLength l => ReferenceEquals(l.Array, local),
        _ => false,
    };
}
