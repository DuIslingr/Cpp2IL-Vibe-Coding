using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) A loop whose array index clang strength-reduced into a byte offset: `for (i..) arr[i] = 150` became
// `off = 0x20; loop: strb w, [arr, off]; off += 1`. Out of SSA, off is a local whose definitions are one constant start
// I0 and `off = off + S` steps (one S). An access [arr + off*k + A] of exactly the element's width, with S*k equal to the
// element size, is arr[(off - I0)/S + (I0*k + A - 0x20)/size] - computed into a fresh Int32 index before the access.
public static class InductionArrayAccessRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var system = method.AppContext.SystemTypes;
        var defs = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.ToList());
        // induction variables: (start, step)
        var inductions = new Dictionary<LocalVariable, (long Start, long Step)>();
        foreach (var (local, list) in defs)
        {
            long? start = null, step = null; var ok = list.Count >= 2;
            var multiples = new List<long>();
            foreach (var d in list)
            {
                if (d is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: >= 0 and < 1 << 20 } init] })
                { if (start != null && start != init.Value) { ok = false; break; } start = init.Value; }
                else if (d is { OpCode: OpCode.Add, Operands: [_, LocalVariable self, Immediate { Value: > 0 and <= 4096 } by] } && ReferenceEquals(self, local))
                { if (step != null && step != by.Value) { ok = false; break; } step = by.Value; }
                // (gap-dispatch) the step through a temporary (`add x8, x26, #1; ...; mov x26, x8`)
                else if (d is { OpCode: OpCode.Move, Operands: [_, LocalVariable via] } && StepThrough(graph, d, via, local, defs) is { } viaStep)
                { if (step != null && step != viaStep) { ok = false; break; } step = viaStep; }
                // (gap-memory r26) a start computed as a multiple of a local (SecretBaseSaveDataWork.Save's second loop carries on
                // from count: `add x8, x21, x21, lsl #2; lsl x23, x8, #2` = count * 20 over 20-byte elements)
                else if (d is { OpCode: OpCode.Move, Operands: [_, LocalVariable from] } && StartMultiple(graph, d, from, defs) is { } factor)
                    multiples.Add(factor);
                else { ok = false; break; }
            }
            // every value then a multiple of the step: start 0 for the index arithmetic (only without a constant start)
            if (ok && start == null && step != null && multiples.Count > 0 && multiples.All(f => f % step.Value == 0)) start = 0;
            else if (multiples.Count > 0) ok = false;
            if (ok && start != null && step != null) inductions[local] = (start.Value, step.Value);
        }
        Classes(defs, inductions);
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        var count = Pointers(method, defs, ref nextIndex);
        count += ScaledBaseAccesses(method, ref nextIndex);
        if (count > 0) defs = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.ToList());
        // (r5c gap-typetail + gap-dispatch) no scalar induction: the biased-index accesses still apply, and the address arithmetic
        // the pointer / scaled-base / biased rewrites left unused goes too (dead `arr + off` IL - "arithmetic on O and I4")
        if (inductions.Count == 0)
        {
            var biasedOnly = BiasedIndexAccesses(method, ref nextIndex);
            // (gap-battlelogic r2) offsets stepped beside a counter without a constant start: proven by relations, last
            biasedOnly += RelationalOffsetAccessRecovery.Run(method, ref nextIndex);
            if (count > 0 || biasedOnly > 0) DeadCodeEliminator.Run(method);
            return count + biasedOnly;
        }
        var copied = ElementPieceCopies(method, defs, inductions, ref nextIndex);
        if (copied > 0) defs = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.ToList());
        // (gap-memory r27) and the copies between an element and a struct local
        copied += LocalPieceCopies(method, defs, inductions, ref nextIndex);
        if (copied > 0)
        {
            count += copied;
            defs = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
                .ToDictionary(g => g.Key, g => g.ToList());
        }
        foreach (var block in graph.Blocks)
        foreach (var access in block.Instructions.ToArray())
        {
            // (BDSP fork) `return [P + A]` too (ldr x0, [x8, #0x28]; ret): the read is as wide as the return register, so a
            // reference-typed result reads a pointer and a scalar result its own size
            var returned = access is { OpCode: OpCode.Return, Operands: [MemoryOperand] } ? ReturnWidth(method) : 0;
            if (returned == 0 && (access.OpCode != OpCode.Move || access.Operands.Count != 2)) continue;
            for (var slot = returned != 0 ? 1 : 0; slot < 2; slot++)
            {
                var operandSlot = returned != 0 ? 0 : slot;
                var width = returned != 0 ? returned : slot == 0 ? access.NativeWriteSize : access.NativeReadSize;
                if (width <= 0 || access.Operands[operandSlot] is not MemoryOperand memory0) continue;
                // [arr + off + A], or [P + A] with P = arr + off (one definition)
                LocalVariable? array = null, offset = null;
                Instruction? addressDefinition = null;
                // (gap-battlelogic r2) the induction may stand first, [i + Q] (storePokeSelResult's odd-count tail `ldr x9, [x11, x9]`)
                if (memory0 is { Base: LocalVariable swappedInduction, Index: LocalVariable swappedQ, Scale: 0 or 1 } && swappedQ.Type == null
                    && swappedInduction.Type is not SzArrayTypeAnalysisContext && inductions.ContainsKey(swappedInduction) && !inductions.ContainsKey(swappedQ))
                    memory0 = new MemoryOperand(swappedQ, swappedInduction, memory0.Addend, 1);
                if (memory0 is { Base: LocalVariable { Type: SzArrayTypeAnalysisContext } b1, Index: LocalVariable i1 }) { array = b1; offset = i1; }
                // (gap-memory r22) [Q + i*k + A] with Q = arr + c (one definition; the array defined at most once): [arr + i*k + c + A]
                // (ServerCommandQueue.Read's args[i + 1] = ..: `add x9, x19, #0x24` before the loop, `str w11, [x9, x10, lsl #2]`)
                else if (memory0 is { Base: LocalVariable q0, Index: LocalVariable qi } && q0.Type is null or { IsValueType: true }
                    && defs.TryGetValue(q0, out var q0Defs) && q0Defs is [{ OpCode: OpCode.Add, Operands: [_, LocalVariable { Type: SzArrayTypeAnalysisContext } qArray, Immediate { Value: >= 0 and < 1 << 20 } qOffset] }]
                    && (defs.GetValueOrDefault(qArray) is not { } qArrayDefs || qArrayDefs.Count <= 1 || NotRedefinedAfter(graph, q0Defs, qArrayDefs))
                    && inductions.ContainsKey(qi))
                {
                    array = qArray; offset = qi;
                    memory0 = new MemoryOperand(qArray, qi, memory0.Addend + qOffset.Value, memory0.Scale);
                }
                // (gap-battlelogic r2) ... or [P + A] with P = Q + i / i + Q (one definition), and the array may be defined several times
                // when no definition of it is reachable from Q's (BTL_CLIENT.storePokeSelResult's inlined storeActionSelectSendData:
                // `add x9, x9, #0x20` before an unrolled copy loop, `add x13, x9, x11; ldr x14, [x13]; ...; ldr x13, [x13, #8]`)
                else if (memory0 is { Base: LocalVariable pq, Index: null, Scale: 0 } && pq.Type == null
                    && defs.TryGetValue(pq, out var pqDefs) && pqDefs is [{ OpCode: OpCode.Add, Operands: [_, LocalVariable pqLeft, LocalVariable pqRight] } pqDef]
                    && (inductions.ContainsKey(pqRight) ? (pqLeft, pqRight) : inductions.ContainsKey(pqLeft) ? (pqRight, pqLeft) : (null, null)) is ({ } q1, { } i2)
                    && q1.Type == null && !ReferenceEquals(q1, pq)
                    && defs.TryGetValue(q1, out var q1Defs) && q1Defs is [{ OpCode: OpCode.Add, Operands: [_, LocalVariable { Type: SzArrayTypeAnalysisContext } q1Array, Immediate { Value: >= 0 and < 1 << 20 } q1Offset] } q1Def]
                    && (defs.GetValueOrDefault(q1Array) is not { } q1ArrayDefs || q1ArrayDefs.Count <= 1 || NotRedefinedAfter(graph, [q1Def], q1ArrayDefs)))
                {
                    array = q1Array; offset = i2; addressDefinition = pqDef;
                    memory0 = new MemoryOperand(q1Array, i2, memory0.Addend + q1Offset.Value, 1);
                }
                else if (memory0 is { Base: LocalVariable p0, Index: null, Scale: 0 } && defs.TryGetValue(p0, out var p0Defs)
                    && ConstantStep(p0Defs, defs, ref memory0) is { } pDefs
                    && pDefs is [{ OpCode: OpCode.Add, Operands: [_, LocalVariable x, LocalVariable y] } pDef])
                {
                    addressDefinition = pDef;
                    if (x.Type is SzArrayTypeAnalysisContext && inductions.ContainsKey(y)) { array = x; offset = y; }
                    else if (y.Type is SzArrayTypeAnalysisContext && inductions.ContainsKey(x)) { array = y; offset = x; }
                }
                // (gap-dispatch) a counter biased by the header (`j = i + 8; ldr w, [arr, j << 2]`): the index register is the
                // induction scaled by a constant, computed in this block before the access with the induction not stepped between
                long scaledBy = 1; Instruction? readAt = null;
                if (array != null && offset != null && !inductions.ContainsKey(offset) && addressDefinition == null
                    && ScaledInduction(block, block.Instructions.IndexOf(access), offset, inductions) is var (scaledRoot, factor, scaledRead))
                { offset = scaledRoot; scaledBy = factor; readAt = scaledRead; }
                if (array == null || offset == null || !inductions.TryGetValue(offset, out var induction)) continue;
                var arrayType = (SzArrayTypeAnalysisContext)array.Type!;
                var memory = memory0.Index == null ? new MemoryOperand(array, offset, memory0.Addend, 1) : memory0;
                if (scaledBy != 1) memory = new MemoryOperand(array, offset, memory0.Addend, (int)((memory0.Scale == 0 ? 1 : memory0.Scale) * scaledBy));
                var element = arrayType.ElementType;
                var scalar = element.IsEnumType ? element.EnumUnderlyingType : element;
                var k = memory.Scale == 0 ? 1 : memory.Scale;
                // (BDSP fork) a field inside a struct element: [arr + off + A] with (I0*k + A - 0x20) = e*size + fieldOffset
                // -> ref T elem = ref arr[i + e]; elem.field (exactly one instance field there, of exactly this width)
                FieldAnalysisContext? structField = null; long fieldOffset = 0;
                // (gap-typetail) a constant store no single field takes (padding, two fields at once: str xzr over two ints)
                // goes through the element's address, [ref elem + k] - ConstantStoreLaneRecovery splits it into its fields later
                var laneStore = false;
                // (gap-typetail) a leaf inside a NESTED struct (FromToPair<Vector3>[i].from.y), closed generic elements included
                // (laid out for memory addressing even when all-float): the full field path from the element's address
                LocalVariable? nestedRef = null; FieldReference? nested = null;
                List<FieldAnalysisContext>? prefixFields = null;
                var genericElement = element is GenericInstanceTypeAnalysisContext;
                long size; long? unrolledDivisor = null;
                if (scalar != null && element.IsValueType && !element.IsEnumType && !TypeSizes.IsScalarValueType(scalar)
                    && !element.HasAnyGenericParameters())
                {
                    size = genericElement ? ClosedGenericValueLayout.LayoutFields(element, 8)?.Size ?? 0 : TypeSizes.UnboxedSize(element, 8);
                    var rel = induction.Start * k + memory.Addend - 0x20;
                    if (size <= 0 || rel < 0) continue;
                    // (gap-battlelogic r2) an unrolled loop: the offset steps several elements
                    if (induction.Step * k != size)
                    {
                        if ((induction.Step * k) % size != 0 || size % k != 0 || genericElement) continue;
                        unrolledDivisor = size / k;
                    }
                    fieldOffset = rel % size;
                    var candidates = genericElement ? [] : element.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0
                        && f.Offset == fieldOffset).ToList();
                    var ft = candidates is [var only0] ? only0.FieldType.IsEnumType ? only0.FieldType.EnumUnderlyingType : only0.FieldType : null;
                    // (gap-misc r2) the WHOLE element, one access of exactly its size (FrameBufferPieceCopyRecovery's `tmp = [P]` /
                    // `[P] = tmp` of a struct element copied through the frame): arr[i] itself
                    // The other side must BE an element: the stored value of the element's type, or a load into an untyped local or
                    // one of that type - a one-field struct's whole width is also its field's (RECORD { uint[] record }: the 8-byte
                    // store of the array is `.record = a`, not the element); an untyped load only when no single field takes it
                    // (gap-memory r22) a padded store whose value is an untyped raw read of the same leaf + padding of another value of
                    // the element type (the static BtlvBallInfo.Default's sealCnt + padding read as `ldr x9, [storage, #0x10]` and stored
                    // at element + 0x10: BattleViewSystem.SetComTargetReset's m_effectBallInfo[i] = BtlvBallInfo.Default): that read is
                    // the leaf itself (typed here, so the padded-field rule below takes the store)
                    if (returned == 0 && slot == 0 && candidates is [var copiedLeaf] && !genericElement)
                        PaddedLeafCopy(method, defs, access, element, copiedLeaf, fieldOffset, width, size);
                    bool? whole = false;
                    if (returned == 0 && fieldOffset == 0 && width == size && !genericElement
                        && access.Operands[1 - slot] is LocalVariable { Type: var otherType })
                        whole = otherType == null ? slot == 1 ? null : false : TrivialConstructorRecovery.SameType(otherType, element);
                    if (whole == true) { }
                    else if (candidates is [var only] && ft != null && (TypeSizes.IsScalarValueType(ft) || !only.FieldType.IsValueType)
                        && (only.FieldType.IsValueType ? TypeSizes.UnboxedSize(ft, 8) : 8) == width
                        && (returned == 0 || only.FieldType.IsValueType == method.ReturnType.IsValueType))
                        structField = only;
                    // (gap-memory r21) a scalar field written / read together with the padding after it (BattleObjectEntity
                    // .InitializeRendererInfos: `str x8, [x0, #8]` of RendererInfo's MaterialCount + 4 padding bytes, the second
                    // half of an ldp copy of a frame RendererInfo): no other leaf of the element in those bytes - the field alone
                    // (the same rule as the r18 pointer-walk one)
                    else if (returned == 0 && candidates is [var padded] && ft != null && padded.FieldType.IsValueType && TypeSizes.IsScalarValueType(ft)
                        && ft.FullName is not ("System.Single" or "System.Double") && TypeSizes.UnboxedSize(ft, 8) is var paddedSize
                        && paddedSize < width && fieldOffset + width <= size && !genericElement
                        && ConstantStoreLaneRecovery.LeafRanges(element) is { } elementLeaves
                        && elementLeaves.Where(l => l.Offset < fieldOffset + width && l.Offset + l.Size > fieldOffset).ToList() is [var paddedLeaf]
                        && paddedLeaf.Offset == fieldOffset && paddedLeaf.Size == paddedSize
                        && (slot == 1 ? access.Operands[0] is LocalVariable { Type: { } paddedRead } && TrivialConstructorRecovery.SameType(paddedRead, ft)
                            : access.Operands[1] is Immediate { Value: 0 } || access.Operands[1] is LocalVariable { Type: { } paddedValue } && (TrivialConstructorRecovery.SameType(paddedValue, ft) || TrivialConstructorRecovery.SameType(paddedValue, padded.FieldType))))
                        structField = padded;
                    else if (returned == 0 && NestedLeaf(method, element, fieldOffset, width, ref nextIndex) is var (leafRef, leaf))
                    { nestedRef = leafRef; nested = leaf; }
                    // (gap-memory r22) the first W bytes of a value of the element type stored at the element's start, crossing
                    // several fields (`str x10, [x0]` of BtlvBallInfo.Default's ballId / hasCapsule / isStrangeBall + padding,
                    // BattleViewSystem.SetComTargetReset): one copy per field wholly inside those bytes, read from the value
                    else if (returned == 0 && slot == 0 && fieldOffset == 0 && width < size && !genericElement
                        && PrefixFields(defs, access, element, width) is { } prefixLeaves)
                        prefixFields = prefixLeaves;
                    else if (whole == null) { }
                    else if (returned == 0 && !genericElement && slot == 0 && access.Operands[1] is Immediate && fieldOffset + width <= size) laneStore = true;
                    else continue;
                }
                else
                {
                    if (scalar == null || !(TypeSizes.IsScalarValueType(scalar) || !element.IsValueType)) continue;
                    if (returned != 0 && element.IsValueType != method.ReturnType.IsValueType) continue;
                    size = element.IsValueType ? TypeSizes.UnboxedSize(scalar, 8) : 8;
                    // (gap-battlelogic r2) or a loop unrolled m times (`add x11, x11, #0x10` over 8-byte elements read at +0 and +8:
                    // BTL_CLIENT.storePokeSelResult's inlined storeActionSelectSendData): the offset steps m elements, (off - I0)*k/size
                    if (width != size || induction.Step * k != size && ((induction.Step * k) % size != 0 || size % k != 0)) continue;
                    if (induction.Step * k != size) unrolledDivisor = size / k;
                }
                var bias = induction.Start * k + memory.Addend - 0x20 - fieldOffset;
                // (gap-e2e) a reference / scalar element BEFORE the induction's own (arr[i - 44] with i the loop counter the offset
                // steps with: [arr + off - 0x160]): the index is still (off - I0)/S + bias/size; the original indexed array access
                // is bounds-checked before the native read, so the element the address names is the one the source read
                if (bias % size != 0 || bias < 0 && (structField != null || laneStore || nested != null || prefixFields != null)) continue;
                if (readAt != null && (structField != null || laneStore || nested != null || prefixFields != null)) continue;
                var prefix = new List<Instruction>();
                LocalVariable Temp(TypeAnalysisContext type) { var n = "induction_" + nextIndex; var l = new LocalVariable(n, new Register(null, n), type); method.Locals.Add(l); return l; }
                if (offset.Type == null) offset.Type = system.SystemInt64Type;
                // (BDSP fork) [P + A] with P = arr + off: the address is fixed where P is computed (clang steps off between
                // `add x11, x11, x8` and the store through x11), so the element index - and the array - are taken THERE
                if (addressDefinition != null)
                {
                    var snapshot = Temp(array.Type!);
                    prefix.Add(new Instruction(nextIndex++, OpCode.Move, snapshot, array));
                    array = snapshot;
                }
                IOperand value = offset;
                if (induction.Start != 0)
                {
                    var t = Temp(system.SystemInt64Type);
                    prefix.Add(new Instruction(nextIndex++, OpCode.Subtract, t, value, new Immediate(induction.Start)));
                    value = t;
                }
                if ((unrolledDivisor ?? induction.Step) != 1)
                {
                    var t = Temp(system.SystemInt64Type);
                    prefix.Add(new Instruction(nextIndex++, OpCode.Divide, t, value, new Immediate(unrolledDivisor ?? induction.Step)));
                    value = t;
                }
                var index = Temp(system.SystemInt32Type);
                prefix.Add(new Instruction(nextIndex++, OpCode.NumericConvert, index, system.SystemInt32Type, system.SystemInt64Type, value));
                IOperand final = index;
                if (bias != 0)
                {
                    var t = Temp(system.SystemInt32Type);
                    prefix.Add(new Instruction(nextIndex++, OpCode.Add, t, index, new Immediate(bias / size)));
                    final = t;
                }
                IOperand replacement = new ArrayAccess(array, final);
                var atAccess = new List<Instruction>();
                if (structField != null || laneStore || nested != null || prefixFields != null)
                {
                    var elementRef = nestedRef ?? Temp(new ByRefTypeAnalysisContext(element));
                    atAccess.Add(new Instruction(nextIndex++, OpCode.Move, elementRef, new AddressOf(new ArrayAccess(array, final))));
                    replacement = nested != null ? nested : laneStore ? new MemoryOperand(elementRef, null, fieldOffset, 0)
                        : prefixFields != null ? new FieldReference(prefixFields[^1], elementRef, prefixFields[^1].Offset)
                        : new FieldReference(structField!, elementRef, (int)fieldOffset);
                    if (prefixFields != null)
                    {
                        var source = (LocalVariable)access.Operands[1];
                        foreach (var prefixField in prefixFields)
                        {
                            var piece = Temp(prefixField.FieldType);
                            atAccess.Add(new Instruction(nextIndex++, OpCode.Move, piece, new FieldReference(prefixField, source, prefixField.Offset)));
                            if (ReferenceEquals(prefixField, prefixFields[^1])) access.SetOperand(1, piece);
                            else atAccess.Add(new Instruction(nextIndex++, OpCode.Move, new FieldReference(prefixField, elementRef, prefixField.Offset), piece));
                        }
                    }
                }
                if (addressDefinition != null)
                {
                    var home = graph.Blocks.First(b => b.Instructions.Contains(addressDefinition));
                    home.Instructions.InsertRange(home.Instructions.IndexOf(addressDefinition), prefix);
                    foreach (var branch in graph.Instructions)
                    for (var s = 0; s < branch.Operands.Count; s++)
                        if (ReferenceEquals(branch.Operands[s], addressDefinition)) branch.SetOperand(s, prefix[0]);
                    prefix = atAccess;
                }
                else prefix.AddRange(atAccess);
                if (readAt != null && prefix.Count > 0)
                {
                    // the index from the counter's value where the scaled chain read it (before the step)
                    block.Instructions.InsertRange(block.Instructions.IndexOf(readAt), prefix);
                    foreach (var branch in graph.Instructions)
                    for (var s = 0; s < branch.Operands.Count; s++)
                        if (ReferenceEquals(branch.Operands[s], readAt)) branch.SetOperand(s, prefix[0]);
                    prefix = [];
                }
                if (prefix.Count > 0) block.Instructions.InsertRange(block.Instructions.IndexOf(access), prefix);
                access.SetOperand(operandSlot, replacement);
                if (laneStore) { }
                else if (slot == 0) access.NativeWriteSize = 0; else access.NativeReadSize = 0;
                // (BDSP fork) this runs after the type fixpoint: a loaded value's only definition takes the element/field type
                if (returned == 0 && slot == 1 && access.Operands[0] is LocalVariable { Type: null } loaded
                    && defs.GetValueOrDefault(loaded)?.Count == 1 && !method.ParameterLocals.Contains(loaded))
                { loaded.Type = nested?.Field.FieldType ?? structField?.FieldType ?? element; LateTyped(method, loaded); }
                if (prefix.Count > 0)
                    foreach (var branch in graph.Instructions)
                    for (var s = 0; s < branch.Operands.Count; s++)
                        if (ReferenceEquals(branch.Operands[s], access)) branch.SetOperand(s, prefix[0]);
                count++;
                // (gap-dispatch) a copy coalesced into one memory-to-memory move (`a[i] = b[i]`): the read side is an access too
                if (slot == 0 && returned == 0 && access.Operands[1] is MemoryOperand) continue;
                break;
            }
        }
        count += ElementPieceStores(method, defs, inductions, ref nextIndex);
        count += ElementAddresses(method, defs, inductions, ref nextIndex);
        count += BiasedIndexAccesses(method, ref nextIndex);
        // (gap-battlelogic r2) offsets stepped beside a counter without a constant start (PokeSet.Remove): proven by relations, last
        count += RelationalOffsetAccessRecovery.Run(method, ref nextIndex);
        if (count > 0) DeadCodeEliminator.Run(method);
        return count;
    }

    // (gap-memory r19) `arr[i] = s` of a struct element stored in raw pieces that cut its fields (KinomiWork.UpdateGrowTime: the
    // 16-byte KinomiGrow written back as `stp x19, x28, [x8]` with x8 = arr + off - the first 8 bytes lifted as the whole local s,
    // the second as s.minutes standing for bytes 8..16). P = arr + off (off an induction over the element array, one definition)
    // used only by stores [P + c] in P's block; each store's value is bytes c.. of ONE struct local S of the element type (S whole
    // at c = 0, S.f with f at c, or a local defined once by one of those with S not written on any path from that definition to
    // the store); together they cover every field byte without overlapping; between the first and the last store no call, no other
    // memory access, no write of S, the array or the offset. The last store becomes arr[(off - I0)/S + bias] = S, the others go.
    private static int ElementPieceStores(MethodAnalysisContext method, Dictionary<LocalVariable, List<Instruction>> defs,
        Dictionary<LocalVariable, (long Start, long Step)> inductions, ref int nextIndex)
    {
        var graph = method.ControlFlowGraph!;
        var system = method.AppContext.SystemTypes;
        var count = 0;
        defs = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.ToList());
        foreach (var block in graph.Blocks)
        foreach (var add in block.Instructions.ToArray())
        {
            if (add is not { OpCode: OpCode.Add, Operands: [LocalVariable address, LocalVariable x, LocalVariable y] }
                || defs.GetValueOrDefault(address)?.Count != 1) continue;
            var (array, offset) = x.Type is SzArrayTypeAnalysisContext ? (x, y) : y.Type is SzArrayTypeAnalysisContext ? (y, x) : (null, null);
            if (array == null || offset == null || !inductions.TryGetValue(offset, out var induction)) continue;
            var element = ((SzArrayTypeAnalysisContext)array.Type!).ElementType;
            if (!element.IsValueType || element.IsEnumType || TypeSizes.IsScalarValueType(element) || element.HasAnyGenericParameters()
                || element is GenericInstanceTypeAnalysisContext) continue;
            var size = TypeSizes.UnboxedSize(element, 8);
            var bias = induction.Start - 0x20;
            if (size <= 8 || induction.Step != size || bias < 0 || bias % size != 0) continue;
            var uses = graph.Instructions.Where(i => !ReferenceEquals(i, add) && i.Operands.Any(o => Mentions(o, address))).ToList();
            var at = block.Instructions.IndexOf(add);
            var pieces = new List<(Instruction Store, long Inner, int Width, LocalVariable Source, Instruction? ReadAt)>();
            foreach (var use in uses)
            {
                if (use is not { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable b, Index: null, Addend: var c } target, var value] }
                    || !ReferenceEquals(b, address) || use.NativeWriteSize is not (1 or 2 or 4 or 8) || c < 0 || c + use.NativeWriteSize > size
                    || Mentions(value, address) || block.Instructions.IndexOf(use) <= at) { pieces.Clear(); break; }
                if (PieceOf(value, element, defs) is not var (source, inner, readAt) || inner != c) { pieces.Clear(); break; }
                pieces.Add((use, c, use.NativeWriteSize, source, readAt));
            }
            if (pieces.Count < 2 || pieces.Select(p => p.Source).Distinct().Count() != 1) continue;
            var s = pieces[0].Source;
            var covered = new int[size];
            foreach (var p in pieces) for (var k = p.Inner; k < p.Inner + p.Width; k++) covered[k]++;
            if (covered.Any(n => n > 1)) continue;
            var fieldBytes = element.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0 && f.Offset >= 0)
                .SelectMany(f => Enumerable.Range(f.Offset, (int)(f.FieldType.IsValueType ? TypeSizes.UnboxedSize(f.FieldType.IsEnumType ? f.FieldType.EnumUnderlyingType! : f.FieldType, 8) : 8)));
            if (fieldBytes.Any(k => k >= size || covered[k] == 0)) continue;
            var positions = pieces.Select(p => block.Instructions.IndexOf(p.Store)).ToList();
            int first = positions.Min(), last = positions.Max();
            var ok = true;
            for (var k = at + 1; k <= last && ok; k++)
            {
                var i = block.Instructions[k];
                if (i.Destination is LocalVariable d && (ReferenceEquals(d, array) || ReferenceEquals(d, offset))) ok = false;
                if (k < first || pieces.Any(p => ReferenceEquals(p.Store, i))) continue;
                if (i.IsCall || i.Operands.Any(o => o is MemoryOperand or ArrayAccess) || WritesLocal(i, s)) ok = false;
            }
            // a piece's value read earlier through a copy: S unchanged on every path from that read to the store
            foreach (var p in pieces.Where(p => p.ReadAt != null))
            {
                if (!ok) break;
                var after = Reach(graph, p.ReadAt!, p.ReadAt!, true);
                var before = Reach(graph, p.Store, p.ReadAt!, false);
                if (after.Where(before.Contains).Any(i => WritesLocal(i, s))) ok = false;
            }
            if (!ok) continue;
            var prefix = new List<Instruction>();
            var serial = nextIndex;
            LocalVariable Temp(TypeAnalysisContext type) { var n = "induction_" + serial++; var l = new LocalVariable(n, new Register(null, n), type); method.Locals.Add(l); return l; }
            if (offset.Type == null) offset.Type = system.SystemInt64Type;
            IOperand indexValue = offset;
            if (induction.Start != 0) { var t = Temp(system.SystemInt64Type); prefix.Add(new Instruction(nextIndex++, OpCode.Subtract, t, indexValue, new Immediate(induction.Start))); indexValue = t; }
            if (induction.Step != 1) { var t = Temp(system.SystemInt64Type); prefix.Add(new Instruction(nextIndex++, OpCode.Divide, t, indexValue, new Immediate(induction.Step))); indexValue = t; }
            var index = Temp(system.SystemInt32Type);
            prefix.Add(new Instruction(nextIndex++, OpCode.NumericConvert, index, system.SystemInt32Type, system.SystemInt64Type, indexValue));
            IOperand final = index;
            if (bias != 0) { var t = Temp(system.SystemInt32Type); prefix.Add(new Instruction(nextIndex++, OpCode.Add, t, index, new Immediate(bias / size))); final = t; }
            nextIndex = System.Math.Max(nextIndex, serial) + 1;
            var lastStore = block.Instructions[last];
            foreach (var p in pieces)
                if (!ReferenceEquals(p.Store, lastStore)) { p.Store.OpCode = OpCode.Nop; p.Store.SetOperands(); p.Store.NativeWriteSize = 0; }
            lastStore.SetOperands(new ArrayAccess(array, final), s);
            lastStore.NativeWriteSize = 0;
            block.Instructions.InsertRange(at, prefix);
            foreach (var branch in graph.Instructions)
            for (var k = 0; k < branch.Operands.Count; k++)
                if (ReferenceEquals(branch.Operands[k], add)) branch.SetOperand(k, prefix[0]);
            count++;
        }
        return count;
    }

    // a store value standing for bytes `Inner..` of one struct local S of the element type: S whole (from byte 0), S.f (from f's
    // offset), or a local defined once by a move of one of those (ReadAt = that definition)
    private static (LocalVariable Source, long Inner, Instruction? ReadAt)? PieceOf(IOperand value, TypeAnalysisContext element,
        Dictionary<LocalVariable, List<Instruction>> defs)
    {
        static (LocalVariable, long)? Direct(IOperand v, TypeAnalysisContext element) => v switch
        {
            LocalVariable { Type: { } t } s when TrivialConstructorRecovery.SameType(t, element) => (s, 0),
            FieldReference { Parent: null, Local: { Type: { } t } s, Offset: >= 0 } f when TrivialConstructorRecovery.SameType(t, element) => (s, f.Offset),
            _ => null,
        };
        if (Direct(value, element) is var (source, inner)) return (source, inner, null);
        if (value is LocalVariable copy && defs.GetValueOrDefault(copy) is [{ OpCode: OpCode.Move, Operands: [_, var from] } definition]
            && Direct(from, element) is var (viaSource, viaInner)) return (viaSource, viaInner, definition);
        return null;
    }

    // (gap-memory r22) store [P] = v (width W < the element's size), v a local of the element type every definition of which copies
    // a whole value of that type (a local or a field of the element type) read from its start: the element's fields wholly inside
    // [0, W) (none may cross W; the rest is padding), in offset order
    private static List<FieldAnalysisContext>? PrefixFields(Dictionary<LocalVariable, List<Instruction>> defs, Instruction store,
        TypeAnalysisContext element, int width)
    {
        if (store.Operands is not [_, LocalVariable { Type: { } valueType } value] || !TrivialConstructorRecovery.SameType(valueType, element)
            || !defs.TryGetValue(value, out var valueDefs) || valueDefs.Count == 0
            || !valueDefs.All(d => d.OpCode == OpCode.Move && d.Operands.Count == 2 && (d.NativeReadSize == width || d.NativeReadSize == 0)
                && d.Operands[1] switch
                {
                    LocalVariable { Type: { } t } => TrivialConstructorRecovery.SameType(t, element),
                    FieldReference f => TrivialConstructorRecovery.SameType(f.Field.FieldType, element),
                    _ => false,
                })) return null;
        var fields = element.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0 && f.Offset >= 0)
            .Select(f => (Field: f, Size: f.FieldType.IsValueType ? TypeSizes.UnboxedSize(f.FieldType.IsEnumType ? f.FieldType.EnumUnderlyingType! : f.FieldType, 8) : 8))
            .Where(f => f.Field.Offset < width).OrderBy(f => f.Field.Offset).ToList();
        if (fields.Count == 0 || fields.Any(f => f.Size <= 0 || f.Field.Offset + f.Size > width)) return null;
        return fields.Select(f => f.Field).ToList();
    }

    // (gap-memory r22) store [P + c] = v (width W) over the element's scalar leaf L at c and padding up to c + W; v untyped, defined
    // once by a raw W-byte read [R + d] and used only by this store; [R + d] is the same leaf L of another value of the element
    // type (R static storage: inside a static struct field; R a ref / class: nested fields): that read becomes the leaf, v its type
    private static void PaddedLeafCopy(MethodAnalysisContext method, Dictionary<LocalVariable, List<Instruction>> defs, Instruction store,
        TypeAnalysisContext element, FieldAnalysisContext leaf, long inner, int width, long size)
    {
        if (store.Operands is not [_, LocalVariable { Type: null } value] || method.ParameterLocals.Contains(value)
            || !defs.TryGetValue(value, out var valueDefs) || valueDefs is not [{ OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: LocalVariable root, Index: null } read] } definition]
            || definition.NativeReadSize != width || root.Type == null) return;
        var leafType = leaf.FieldType.IsEnumType ? leaf.FieldType.EnumUnderlyingType : leaf.FieldType;
        if (leafType == null || !leaf.FieldType.IsValueType || !TypeSizes.IsScalarValueType(leafType) || leafType.FullName is "System.Single" or "System.Double") return;
        var leafSize = TypeSizes.UnboxedSize(leafType, 8);
        if (leafSize <= 0 || leafSize >= width || inner + width > size
            || ConstantStoreLaneRecovery.LeafRanges(element) is not { } leaves
            || leaves.Where(l => l.Offset < inner + width && l.Offset + l.Size > inner).ToList() is not [var only]
            || only.Offset != inner || only.Size != leafSize) return;
        if (method.ControlFlowGraph!.Instructions.Count(i => i.Operands.Any(o => Mentions(o, value))) != 2) return;
        FieldReference? found = root.Type switch
        {
            StaticFieldStorageTypeAnalysisContext { OwnerType: { } owner } when owner.GenericParameters.Count == 0
                => MetadataResolver.StaticStructInterior(owner, root, read.Addend, (int)leafSize, method),
            ByRefTypeAnalysisContext { ElementType: { IsValueType: true } referent } => NestedFieldAccess.FindInMemory(referent, root, read.Addend, (int)leafSize, method),
            { IsValueType: false } and not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext) => NestedFieldAccess.FindInMemory(root.Type, root, read.Addend, (int)leafSize, method),
            _ => null,
        };
        // the same leaf of a value of the element type: its padding is the element's
        if (found is not { Parent.Field.FieldType: { } container } || !ReferenceEquals(found.Field, leaf) || found.Offset != inner
            || !TrivialConstructorRecovery.SameType(container, element)) return;
        definition.SetOperand(1, found);
        definition.NativeReadSize = 0;
        value.Type = leaf.FieldType;
    }

    // (gap-memory r26) `b[i] = a[j]` of a struct element copied register-wise in raw pieces that cut its fields
    // (SecretBaseSaveDataWork.Save: the 20-byte UgStoneStatue as `ldp x10, x11, [P]; ldr w9, [P, #0x10]`, a bounds check of b,
    // then `str w9, [Q, #0x10]; stp x10, x11, [Q]` with P = a + off, Q = b + off). Q = b + off (one definition, off an induction
    // over b's struct elements) used only by stores [Q + c] in Q's block; each store's value a local defined once, by a load
    // [P + c] of the same width, and used by that store only; all loads through ONE P = a + off2 (one definition, a an array of
    // the same element type, off2 an induction of that element size) used by those loads only, in P's block; Q's block is P's
    // block or has P's block as its only predecessor. The pieces tile every field byte, none overlapping;
    // from the first load to the last store no call, no other memory write, no write of a, b, off or off2 after their address.
    // The first load becomes tmp = a[idx(off2)], the last store b[idx(off)] = tmp; the other loads and stores go.
    private static int ElementPieceCopies(MethodAnalysisContext method, Dictionary<LocalVariable, List<Instruction>> defs,
        Dictionary<LocalVariable, (long Start, long Step)> inductions, ref int nextIndex)
    {
        var graph = method.ControlFlowGraph!;
        var system = method.AppContext.SystemTypes;
        var count = 0;
        Block? HomeOf(Instruction i) => graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(i));
        (LocalVariable Array, LocalVariable Offset, TypeAnalysisContext Element, long Size, (long Start, long Step) Induction)? Element(Instruction add)
        {
            if (add is not { OpCode: OpCode.Add, Operands: [LocalVariable address, LocalVariable x, LocalVariable y] }
                || defs.GetValueOrDefault(address)?.Count != 1) return null;
            var (array, offset) = x.Type is SzArrayTypeAnalysisContext ? (x, y) : y.Type is SzArrayTypeAnalysisContext ? (y, x) : (null, null);
            if (array == null || offset == null || !inductions.TryGetValue(offset, out var induction)) return null;
            var element = ((SzArrayTypeAnalysisContext)array.Type!).ElementType;
            if (!element.IsValueType || element.IsEnumType || TypeSizes.IsScalarValueType(element) || element.HasAnyGenericParameters()
                || element is GenericInstanceTypeAnalysisContext) return null;
            var size = TypeSizes.UnboxedSize(element, 8);
            var bias = induction.Start - 0x20;
            if (size <= 8 || induction.Step != size || bias < 0 || bias % size != 0) return null;
            return (array, offset, element, size, induction);
        }
        foreach (var storeBlock in graph.Blocks.ToArray())
        foreach (var storeAdd in storeBlock.Instructions.ToArray())
        {
            if (Element(storeAdd) is not var (dstArray, dstOffset, element, size, dstInduction)) continue;
            var q = (LocalVariable)storeAdd.Destination!;
            var qUses = graph.Instructions.Where(i => !ReferenceEquals(i, storeAdd) && i.Operands.Any(o => Mentions(o, q))).ToList();
            var at = storeBlock.Instructions.IndexOf(storeAdd);
            var pieces = new List<(Instruction Store, Instruction Load, long C, int Width)>();
            Instruction? loadAdd = null;
            foreach (var use in qUses)
            {
                if (use is not { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable b, Index: null, Addend: var c }, LocalVariable value] }
                    || !ReferenceEquals(b, q) || use.NativeWriteSize is not (1 or 2 or 4 or 8) || c < 0 || c + use.NativeWriteSize > size
                    || storeBlock.Instructions.IndexOf(use) <= at
                    || defs.GetValueOrDefault(value) is not [{ OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: LocalVariable p, Index: null, Addend: var lc }] } load]
                    || lc != c || load.NativeReadSize != use.NativeWriteSize
                    || graph.Instructions.Count(i => i.Operands.Any(o => Mentions(o, value)) && !ReferenceEquals(i, load)) != 1
                    || defs.GetValueOrDefault(p) is not [var pAdd] || loadAdd != null && !ReferenceEquals(loadAdd, pAdd))
                { pieces.Clear(); break; }
                loadAdd = pAdd;
                pieces.Add((use, load, c, use.NativeWriteSize));
            }
            if (pieces.Count < 2 || loadAdd == null || ReferenceEquals(loadAdd, storeAdd)
                || Element(loadAdd) is not var (srcArray, srcOffset, srcElement, _, srcInduction)
                || !TrivialConstructorRecovery.SameType(srcElement, element)) continue;
            var p0 = (LocalVariable)loadAdd.Destination!;
            var loadBlock = HomeOf(loadAdd)!;
            if (pieces.Any(x => !ReferenceEquals(HomeOf(x.Load), loadBlock) || loadBlock.Instructions.IndexOf(x.Load) <= loadBlock.Instructions.IndexOf(loadAdd))) continue;
            if (graph.Instructions.Count(i => !ReferenceEquals(i, loadAdd) && i.Operands.Any(o => Mentions(o, p0))) != pieces.Count) continue;
            if (!ReferenceEquals(loadBlock, storeBlock) && (storeBlock.Predecessors is not [var only] || !ReferenceEquals(only, loadBlock))) continue;
            var covered = new int[size];
            foreach (var x in pieces) for (var k = x.C; k < x.C + x.Width; k++) covered[k]++;
            if (covered.Any(n => n > 1)) continue;
            var fieldBytes = element.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0 && f.Offset >= 0)
                .SelectMany(f => Enumerable.Range(f.Offset, (int)(f.FieldType.IsValueType ? TypeSizes.UnboxedSize(f.FieldType.IsEnumType ? f.FieldType.EnumUnderlyingType! : f.FieldType, 8) : 8)));
            if (fieldBytes.Any(k => k >= size || covered[k] == 0)) continue;
            // the window: P's add .. the last store (through P's block's tail when the stores are in its successor)
            var loadAt = loadBlock.Instructions.IndexOf(loadAdd);
            var firstLoad = pieces.Select(x => loadBlock.Instructions.IndexOf(x.Load)).Min();
            var lastStore = pieces.Select(x => storeBlock.Instructions.IndexOf(x.Store)).Max();
            var window = ReferenceEquals(loadBlock, storeBlock)
                ? loadBlock.Instructions.Skip(loadAt + 1).Take(lastStore - loadAt).Select((i, n) => (i, n + loadAt + 1 >= firstLoad)).ToList()
                : loadBlock.Instructions.Skip(loadAt + 1).Select((i, n) => (i, n + loadAt + 1 >= firstLoad))
                    .Concat(storeBlock.Instructions.Take(lastStore + 1).Select(i => (i, true))).ToList();
            var ok = true;
            foreach (var (i, copying) in window)
            {
                if (i.Destination is LocalVariable d && (ReferenceEquals(d, srcArray) || ReferenceEquals(d, srcOffset)
                    || storeBlock.Instructions.IndexOf(i) is var si && si >= 0 && si > at && (ReferenceEquals(d, dstArray) || ReferenceEquals(d, dstOffset))))
                { ok = false; break; }
                if (!copying || pieces.Any(x => ReferenceEquals(x.Store, i) || ReferenceEquals(x.Load, i))) continue;
                if (i.IsCall || i.Destination is MemoryOperand or FieldReference or ArrayAccess
                    || i.OpCode is not (OpCode.Move or OpCode.Add or OpCode.Subtract or OpCode.CheckLess or OpCode.CheckEqual or OpCode.CheckNotEqual
                        or OpCode.CheckGreater or OpCode.Not or OpCode.ConditionalJump or OpCode.Jump or OpCode.Nop or OpCode.NumericConvert or OpCode.Multiply)
                    || i.OpCode == OpCode.Move && i.Destination is not LocalVariable)
                { ok = false; break; }
            }
            if (!ok) continue;
            var serial = nextIndex;
            LocalVariable Temp(TypeAnalysisContext type) { var n = "induction_" + serial++; var l = new LocalVariable(n, new Register(null, n), type); method.Locals.Add(l); return l; }
            List<Instruction> IndexPrefix(LocalVariable offset, (long Start, long Step) induction, ref int next, out IOperand final)
            {
                var prefix = new List<Instruction>();
                if (offset.Type == null) offset.Type = system.SystemInt64Type;
                IOperand indexValue = offset;
                if (induction.Start != 0) { var t = Temp(system.SystemInt64Type); prefix.Add(new Instruction(next++, OpCode.Subtract, t, indexValue, new Immediate(induction.Start))); indexValue = t; }
                if (induction.Step != 1) { var t = Temp(system.SystemInt64Type); prefix.Add(new Instruction(next++, OpCode.Divide, t, indexValue, new Immediate(induction.Step))); indexValue = t; }
                var index = Temp(system.SystemInt32Type);
                prefix.Add(new Instruction(next++, OpCode.NumericConvert, index, system.SystemInt32Type, system.SystemInt64Type, indexValue));
                final = index;
                var bias = induction.Start - 0x20;
                if (bias != 0) { var t = Temp(system.SystemInt32Type); prefix.Add(new Instruction(next++, OpCode.Add, t, index, new Immediate(bias / size))); final = t; }
                return prefix;
            }
            var srcPrefix = IndexPrefix(srcOffset, srcInduction, ref nextIndex, out var srcIndex);
            var dstPrefix = IndexPrefix(dstOffset, dstInduction, ref nextIndex, out var dstIndex);
            nextIndex = System.Math.Max(nextIndex, serial) + 1;
            var tmp = Temp(element);
            nextIndex = System.Math.Max(nextIndex, serial) + 1;
            var firstLoadInstruction = loadBlock.Instructions[firstLoad];
            var lastStoreInstruction = storeBlock.Instructions[lastStore];
            foreach (var x in pieces)
            {
                if (!ReferenceEquals(x.Load, firstLoadInstruction)) { x.Load.OpCode = OpCode.Nop; x.Load.SetOperands(); x.Load.NativeReadSize = 0; }
                if (!ReferenceEquals(x.Store, lastStoreInstruction)) { x.Store.OpCode = OpCode.Nop; x.Store.SetOperands(); x.Store.NativeWriteSize = 0; }
            }
            firstLoadInstruction.SetOperands(tmp, new ArrayAccess(srcArray, srcIndex)); firstLoadInstruction.NativeReadSize = 0;
            lastStoreInstruction.SetOperands(new ArrayAccess(dstArray, dstIndex), tmp); lastStoreInstruction.NativeWriteSize = 0;
            storeBlock.Instructions.InsertRange(storeBlock.Instructions.IndexOf(storeAdd), dstPrefix);
            loadBlock.Instructions.InsertRange(loadBlock.Instructions.IndexOf(loadAdd), srcPrefix);
            foreach (var branch in graph.Instructions)
            for (var k = 0; k < branch.Operands.Count; k++)
            {
                if (ReferenceEquals(branch.Operands[k], storeAdd)) branch.SetOperand(k, dstPrefix[0]);
                else if (ReferenceEquals(branch.Operands[k], loadAdd)) branch.SetOperand(k, srcPrefix[0]);
            }
            count++;
        }
        return count;
    }

    // (gap-memory r27) the same piecewise copy between a struct element and a struct LOCAL of the element type, in either direction
    // (KinomiWork.SetDefault: `grow = arr[i]` as `ldp x9, x8, [P]; stp x9, x8, [sp]`, then grow's fields and set_wet(&grow), then
    // `arr2[i] = grow` as `ldp x25, x23, [sp]` ... `stp x25, x23, [Q]`). The local's side of a piece is its first w bytes (the
    // local itself, read / written with a native width below its size) or [S + c] (AddressedStackFieldStoreRecovery's form of a
    // frame struct whose address is taken). E = arr + off (one definition, off an induction over arr's struct elements) is used
    // only by pieces, all loads (E the source) or all stores (E the destination), in E's block; each piece's value a local
    // defined once and used once, by the other side's access of the same width at the same offset; the pieces tile every field
    // byte of the element, none overlapping. The loads lie in one block and the stores in one block (each the block of the
    // side's first access); from the first to the last load and from the first to the last store nothing but register
    // arithmetic / compares / reads; nothing writes the source between its loads and nothing reads or writes S between the
    // stores into it. The first load becomes tmp = arr[idx] / tmp = S, the last store S = tmp / arr[idx] = tmp; the rest go.
    private static int LocalPieceCopies(MethodAnalysisContext method, Dictionary<LocalVariable, List<Instruction>> defs,
        Dictionary<LocalVariable, (long Start, long Step)> inductions, ref int nextIndex)
    {
        var graph = method.ControlFlowGraph!;
        var system = method.AppContext.SystemTypes;
        var count = 0;
        Block? HomeOf(Instruction i) => graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(i));
        int UseCount(LocalVariable v) => graph.Instructions.Count(i => i.Operands.Any(o => Mentions(o, v)) && !(i.Destination is LocalVariable d && ReferenceEquals(d, v)));
        // the local's side of a piece: (S, c, width) for `S` with a narrow native width or [S + c]
        (LocalVariable Local, long C, int Width)? LocalSide(Instruction i, int operand, long size)
        {
            var width = operand == 0 ? i.NativeWriteSize : i.NativeReadSize;
            if (width is not (1 or 2 or 4 or 8)) return null;
            return i.Operands[operand] switch
            {
                LocalVariable { Type: { IsValueType: true } } s when width < size => (s, 0, width),
                MemoryOperand { Base: LocalVariable { Type: { IsValueType: true } } s, Index: null, Addend: var c } when c >= 0 && c + width <= size => (s, c, width),
                _ => null,
            };
        }
        foreach (var eBlock in graph.Blocks.ToArray())
        foreach (var eAdd in eBlock.Instructions.ToArray())
        {
            if (eAdd is not { OpCode: OpCode.Add, Operands: [LocalVariable address, LocalVariable x, LocalVariable y] }
                || defs.GetValueOrDefault(address)?.Count != 1) continue;
            var (array, offset) = x.Type is SzArrayTypeAnalysisContext ? (x, y) : y.Type is SzArrayTypeAnalysisContext ? (y, x) : (null, null);
            if (array == null || offset == null || !inductions.TryGetValue(offset, out var induction)) continue;
            var element = ((SzArrayTypeAnalysisContext)array.Type!).ElementType;
            if (!element.IsValueType || element.IsEnumType || TypeSizes.IsScalarValueType(element) || element.HasAnyGenericParameters()
                || element is GenericInstanceTypeAnalysisContext) continue;
            var size = TypeSizes.UnboxedSize(element, 8);
            var bias = induction.Start - 0x20;
            if (size <= 8 || induction.Step != size || bias < 0 || bias % size != 0) continue;
            var at = eBlock.Instructions.IndexOf(eAdd);
            var uses = graph.Instructions.Where(i => !ReferenceEquals(i, eAdd) && i.Operands.Any(o => Mentions(o, address))).ToList();
            if (uses.Count < 2) continue;
            bool? elementIsSource = null;
            LocalVariable? local = null;
            var pieces = new List<(Instruction Load, Instruction Store, long C, int Width)>();
            foreach (var use in uses)
            {
                var asLoad = use is { OpCode: OpCode.Move, Operands: [LocalVariable, MemoryOperand { Base: LocalVariable lb, Index: null }] } && ReferenceEquals(lb, address);
                var asStore = use is { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable sb, Index: null }, LocalVariable] } && ReferenceEquals(sb, address);
                if (asLoad == asStore || elementIsSource != null && elementIsSource != asLoad || !ReferenceEquals(HomeOf(use), eBlock)
                    || eBlock.Instructions.IndexOf(use) <= at) { pieces.Clear(); break; }
                elementIsSource = asLoad;
                var memory = (MemoryOperand)use.Operands[asLoad ? 1 : 0];
                var width = asLoad ? use.NativeReadSize : use.NativeWriteSize;
                var value = (LocalVariable)use.Operands[asLoad ? 0 : 1];
                if (width is not (1 or 2 or 4 or 8) || memory.Addend < 0 || memory.Addend + width > size
                    || defs.GetValueOrDefault(value)?.Count != 1 || UseCount(value) != 1) { pieces.Clear(); break; }
                // the other side: the one use of the loaded value (a store into S) / the one definition of the stored value (a load of S)
                var other = asLoad ? graph.Instructions.FirstOrDefault(i => !ReferenceEquals(i, use) && i.Operands.Any(o => Mentions(o, value)))
                    : defs[value][0];
                if (other is not { OpCode: OpCode.Move, Operands.Count: 2 } || asLoad && !(other.Operands[1] is LocalVariable ov && ReferenceEquals(ov, value))
                    || LocalSide(other, asLoad ? 0 : 1, size) is not var (s, c, w) || c != memory.Addend || w != width
                    || local != null && !ReferenceEquals(local, s) || !TrivialConstructorRecovery.SameType(s.Type, element)) { pieces.Clear(); break; }
                local = s;
                pieces.Add(asLoad ? (use, other, c, w) : (other, use, c, w));
            }
            if (pieces.Count < 2 || local == null || elementIsSource == null) continue;
            var covered = new int[size];
            foreach (var p in pieces) for (var k = p.C; k < p.C + p.Width; k++) covered[k]++;
            if (covered.Any(n => n > 1)) continue;
            var fieldBytes = element.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0 && f.Offset >= 0)
                .SelectMany(f => Enumerable.Range(f.Offset, (int)(f.FieldType.IsValueType ? TypeSizes.UnboxedSize(f.FieldType.IsEnumType ? f.FieldType.EnumUnderlyingType! : f.FieldType, 8) : 8)));
            if (fieldBytes.Any(k => k >= size || covered[k] == 0)) continue;
            var loadBlock = HomeOf(pieces[0].Load)!;
            var storeBlock = HomeOf(pieces[0].Store)!;
            if (pieces.Any(p => !ReferenceEquals(HomeOf(p.Load), loadBlock) || !ReferenceEquals(HomeOf(p.Store), storeBlock))) continue;
            var firstLoad = pieces.Select(p => loadBlock.Instructions.IndexOf(p.Load)).Min();
            var lastLoad = pieces.Select(p => loadBlock.Instructions.IndexOf(p.Load)).Max();
            var firstStore = pieces.Select(p => storeBlock.Instructions.IndexOf(p.Store)).Min();
            var lastStore = pieces.Select(p => storeBlock.Instructions.IndexOf(p.Store)).Max();
            if (ReferenceEquals(loadBlock, storeBlock) && firstStore < lastLoad) continue;
            var pieceSet = pieces.SelectMany(p => new[] { p.Load, p.Store }).ToHashSet();
            var s0 = local;
            bool Pure(Instruction i) => pieceSet.Contains(i) || !i.IsCall && i.Destination is not (MemoryOperand or FieldReference or ArrayAccess)
                && i.OpCode is OpCode.Move or OpCode.Add or OpCode.Subtract or OpCode.CheckLess or OpCode.CheckEqual or OpCode.CheckNotEqual
                    or OpCode.CheckGreater or OpCode.Not or OpCode.ConditionalJump or OpCode.Jump or OpCode.Nop or OpCode.NumericConvert or OpCode.Multiply
                && !(i.OpCode == OpCode.Move && i.Destination is not LocalVariable)
                && !i.Operands.Any(o => Mentions(o, s0) || o is AddressOf a && Mentions(a.Target, s0));
            if (!loadBlock.Instructions.Skip(firstLoad).Take(lastLoad - firstLoad + 1).All(Pure)
                || !storeBlock.Instructions.Skip(firstStore).Take(lastStore - firstStore + 1).All(Pure)) continue;
            // E's array is not redefined between E's add and its last access (the index is computed at the add: a step of the
            // offset after it, `add x27, x27, #0x10` before the stores, does not matter)
            var eLast = pieces.Select(p => eBlock.Instructions.IndexOf(elementIsSource.Value ? p.Load : p.Store)).Max();
            if (eBlock.Instructions.Skip(at + 1).Take(eLast - at).Any(i => i.Destination is LocalVariable d && ReferenceEquals(d, array))) continue;
            var serial = nextIndex;
            LocalVariable Temp(TypeAnalysisContext type) { var n = "induction_" + serial++; var l = new LocalVariable(n, new Register(null, n), type); method.Locals.Add(l); return l; }
            var prefix = new List<Instruction>();
            if (offset.Type == null) offset.Type = system.SystemInt64Type;
            IOperand indexValue = offset;
            if (induction.Start != 0) { var t = Temp(system.SystemInt64Type); prefix.Add(new Instruction(serial++, OpCode.Subtract, t, indexValue, new Immediate(induction.Start))); indexValue = t; }
            if (induction.Step != 1) { var t = Temp(system.SystemInt64Type); prefix.Add(new Instruction(serial++, OpCode.Divide, t, indexValue, new Immediate(induction.Step))); indexValue = t; }
            var index = Temp(system.SystemInt32Type);
            prefix.Add(new Instruction(serial++, OpCode.NumericConvert, index, system.SystemInt32Type, system.SystemInt64Type, indexValue));
            IOperand final = index;
            if (bias != 0) { var t = Temp(system.SystemInt32Type); prefix.Add(new Instruction(serial++, OpCode.Add, t, index, new Immediate(bias / size))); final = t; }
            var tmp = Temp(element);
            nextIndex = System.Math.Max(nextIndex, serial) + 1;
            var firstLoadInstruction = loadBlock.Instructions[firstLoad];
            var lastStoreInstruction = storeBlock.Instructions[lastStore];
            foreach (var p in pieces)
            {
                if (!ReferenceEquals(p.Load, firstLoadInstruction)) { p.Load.OpCode = OpCode.Nop; p.Load.SetOperands(); p.Load.NativeReadSize = 0; }
                if (!ReferenceEquals(p.Store, lastStoreInstruction)) { p.Store.OpCode = OpCode.Nop; p.Store.SetOperands(); p.Store.NativeWriteSize = 0; }
            }
            var arrayAccess = new ArrayAccess(array, final);
            firstLoadInstruction.SetOperands(tmp, elementIsSource.Value ? arrayAccess : local); firstLoadInstruction.NativeReadSize = 0;
            lastStoreInstruction.SetOperands(elementIsSource.Value ? local : arrayAccess, tmp); lastStoreInstruction.NativeWriteSize = 0;
            eBlock.Instructions.InsertRange(eBlock.Instructions.IndexOf(eAdd), prefix);
            foreach (var branch in graph.Instructions)
            for (var k = 0; k < branch.Operands.Count; k++)
                if (ReferenceEquals(branch.Operands[k], eAdd)) branch.SetOperand(k, prefix[0]);
            count++;
            defs = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.ToList());
        }
        return count;
    }

    // writes S (as a whole, a field of it, memory based on it) or hands its address on
    private static bool WritesLocal(Instruction i, LocalVariable s) =>
        i.Destination != null && Mentions(i.Destination, s)
        || i.Operands.Any(o => o is AddressOf a && Mentions(a.Target, s));

    // every instruction reachable from `from` (forward: strictly after it; backward: strictly before it) without passing `barrier`
    private static HashSet<Instruction> Reach(ISILControlFlowGraph graph, Instruction from, Instruction barrier, bool forward)
    {
        var result = new HashSet<Instruction>();
        var home = graph.Blocks.First(b => b.Instructions.Contains(from));
        bool Scan(IEnumerable<Instruction> sequence)
        {
            foreach (var i in sequence) { if (ReferenceEquals(i, barrier)) return false; result.Add(i); }
            return true;
        }
        var work = new Stack<Block>();
        var position = home.Instructions.IndexOf(from);
        if (Scan(forward ? home.Instructions.Skip(position + 1) : home.Instructions.Take(position).Reverse()))
            foreach (var next in forward ? home.Successors : home.Predecessors) work.Push(next);
        var seen = new HashSet<Block>();
        while (work.TryPop(out var b))
        {
            if (!seen.Add(b)) continue;
            if (Scan(forward ? b.Instructions : Enumerable.Reverse(b.Instructions)))
                foreach (var next in forward ? b.Successors : b.Predecessors) work.Push(next);
        }
        return result;
    }

    // A = arr + off (off an induction over a struct-element array) used only as `ref` to the element: the receiver of the
    // element type's instance methods or a ref/in argument of that type -> A = &arr[(off - I0)/S + bias].
    private static int ElementAddresses(MethodAnalysisContext method, Dictionary<LocalVariable, List<Instruction>> defs,
        Dictionary<LocalVariable, (long Start, long Step)> inductions, ref int nextIndex)
    {
        var graph = method.ControlFlowGraph!;
        var system = method.AppContext.SystemTypes;
        var count = 0;
        foreach (var block in graph.Blocks)
        foreach (var add in block.Instructions.ToArray())
        {
            if (add is not { OpCode: OpCode.Add, Operands: [LocalVariable address, LocalVariable x, LocalVariable y] }
                || defs.GetValueOrDefault(address)?.Count != 1) continue;
            var (array, offset) = x.Type is SzArrayTypeAnalysisContext ? (x, y) : y.Type is SzArrayTypeAnalysisContext ? (y, x) : (null, null);
            if (array == null || offset == null || !inductions.TryGetValue(offset, out var induction)) continue;
            var element = ((SzArrayTypeAnalysisContext)array.Type!).ElementType;
            if (!element.IsValueType || element.IsEnumType || TypeSizes.IsScalarValueType(element) || element.HasAnyGenericParameters()) continue;
            var size = TypeSizes.UnboxedSize(element, 8);
            var bias = induction.Start - 0x20;
            if (size <= 0 || induction.Step != size || bias < 0 || bias % size != 0) continue;
            var ok = true; var used = false;
            foreach (var use in graph.Instructions)
            {
                if (ReferenceEquals(use, add)) continue;
                for (var slot = 0; slot < use.Operands.Count && ok; slot++)
                {
                    if (!Mentions(use.Operands[slot], address)) continue;
                    used = true;
                    if (use.OpCode is OpCode.Call or OpCode.CallVoid && use.Operands[0] is MethodAnalysisContext callee && use.Operands[slot] is LocalVariable)
                    {
                        var first = use.OpCode == OpCode.Call ? 2 : 1;
                        if (!callee.IsStatic && slot == first && TrivialConstructorRecovery.SameType(callee.DeclaringType, element)) continue;
                        var ordinal = slot - first - (callee.IsStatic ? 0 : 1);
                        if (ordinal >= 0 && ordinal < callee.Parameters.Count
                            && callee.Parameters[ordinal].ParameterType is ByRefTypeAnalysisContext { ElementType: { } p }
                            && TrivialConstructorRecovery.SameType(p, element)) continue;
                    }
                    // (gap-misc r2) or a side of a libc memcpy/memmove of exactly one element (BattleShadowCastSystem.OnLateUpdate:
                    // memmove(&obj, &_castObjects._items[i], 40) - `var obj = _castObjects[i]`)
                    if (use is { OpCode: OpCode.Call or OpCode.CallVoid, Operands: [Immediate copyTarget, ..] } && use.Operands[slot] is LocalVariable
                        && NativeStructCopyRecovery.CopyAddresses().Contains(copyTarget.UnsignedValue))
                    {
                        var first = use.OpCode == OpCode.Call ? 2 : 1;
                        if ((slot == first || slot == first + 1) && use.Operands.Count > first + 2
                            && use.Operands[first + 2] is Immediate { Value: var copied } && copied == size) continue;
                    }
                    ok = false;
                }
                if (!ok) break;
            }
            // (gap-memory r19) an address nothing uses any more (its loads / stores rewritten whole) is dead code, not a ref
            if (!ok || !used) continue;
            var prefix = new List<Instruction>();
            var serial = nextIndex;
            LocalVariable Temp(TypeAnalysisContext type) { var n = "induction_" + serial++; var l = new LocalVariable(n, new Register(null, n), type); method.Locals.Add(l); return l; }
            if (offset.Type == null) offset.Type = system.SystemInt64Type;
            IOperand value = offset;
            if (induction.Start != 0) { var t = Temp(system.SystemInt64Type); prefix.Add(new Instruction(nextIndex++, OpCode.Subtract, t, value, new Immediate(induction.Start))); value = t; }
            if (induction.Step != 1) { var t = Temp(system.SystemInt64Type); prefix.Add(new Instruction(nextIndex++, OpCode.Divide, t, value, new Immediate(induction.Step))); value = t; }
            var index = Temp(system.SystemInt32Type);
            prefix.Add(new Instruction(nextIndex++, OpCode.NumericConvert, index, system.SystemInt32Type, system.SystemInt64Type, value));
            IOperand final = index;
            if (bias != 0) { var t = Temp(system.SystemInt32Type); prefix.Add(new Instruction(nextIndex++, OpCode.Add, t, index, new Immediate(bias / size))); final = t; }
            nextIndex = serial + prefix.Count + 1;
            block.Instructions.InsertRange(block.Instructions.IndexOf(add), prefix);
            add.OpCode = OpCode.Move;
            add.SetOperands(address, new AddressOf(new ArrayAccess(array, final)));
            add.NativeArithmeticSize = 0;
            address.Type = new ByRefTypeAnalysisContext(element);
            foreach (var branch in graph.Instructions)
            for (var s = 0; s < branch.Operands.Count; s++)
                if (ReferenceEquals(branch.Operands[s], add)) branch.SetOperand(s, prefix[0]);
            count++;
        }
        return count;
    }

    // A POINTER induction: P = arr + 0x20 + j*S; P = P + S; uses only [P + A] of the element width. A counter c runs beside
    // it (c = j at the start, c += 1 at each step) and [P + A] is arr[c + A/S]; P is then dead.
    private static int Pointers(MethodAnalysisContext method, Dictionary<LocalVariable, List<Instruction>> defs, ref int nextIndex)
    {
        var graph = method.ControlFlowGraph!;
        var system = method.AppContext.SystemTypes;
        var count = 0;
        foreach (var (pointer, list) in defs)
        {
            if (list.Count < 2) continue;
            LocalVariable? array = null; long start = -1, step = 0; var ok = true;
            var steppers = new List<Instruction>();   // the t = P + S of copy-form steps: they read P, which is fine
            // (gap-battlelogic r4) the start through a copy of a data address hoisted out of the loop (`add x23, x19, #0x20` once,
            // `mov x9, x23` before each walk, `add x9, x9, #4`: calc.RandWaza's inlined is_include) - the copy is a start like
            // `P = arr + c` itself; the hoisted address's own definition is where the array is read
            var startDefinitions = new Dictionary<Instruction, Instruction>();
            foreach (var d in list)
            {
                if (d is { OpCode: OpCode.Move, Operands: [_, LocalVariable hoisted] } && !ReferenceEquals(hoisted, pointer)
                    && defs.TryGetValue(hoisted, out var hoistedDefs)
                    && hoistedDefs is [{ OpCode: OpCode.Add, Operands: [_, LocalVariable { Type: SzArrayTypeAnalysisContext } ha, Immediate { Value: >= 0x18 and < 1 << 24 } hInit] } hoistedDefinition])
                { if (array != null && !ReferenceEquals(array, ha) || start >= 0 && start != hInit.Value) { ok = false; break; } array = ha; start = hInit.Value; startDefinitions[d] = hoistedDefinition; continue; }
                if (d is { OpCode: OpCode.Add, Operands: [_, LocalVariable { Type: SzArrayTypeAnalysisContext } a, Immediate { Value: >= 0x18 and < 1 << 24 } init] })
                { if (array != null && !ReferenceEquals(array, a) || start >= 0 && start != init.Value) { ok = false; break; } array = a; start = init.Value; }
                else if (d is { OpCode: OpCode.Add, Operands: [_, LocalVariable self, Immediate { Value: > 0 and <= 4096 } by] } && ReferenceEquals(self, pointer))
                { if (step != 0 && step != by.Value) { ok = false; break; } step = by.Value; }
                // out of SSA: t = P + S; P = t (t used only by that copy)
                else if (d is { OpCode: OpCode.Move, Operands: [_, LocalVariable temp] } && defs.TryGetValue(temp, out var tempDefs)
                    && tempDefs is [{ OpCode: OpCode.Add, Operands: [_, LocalVariable from, Immediate { Value: > 0 and <= 4096 } by2] }]
                    && ReferenceEquals(from, pointer)
                    && graph.Instructions.Count(i => i.Operands.Any(o => Mentions(o, temp))) == 2)
                { if (step != 0 && step != by2.Value) { ok = false; break; } step = by2.Value; steppers.Add(tempDefs[0]); }
                else { ok = false; break; }
            }
            if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_INDUCTION") == method.UnderlyingPointer.ToString("X"))
                System.Console.Error.WriteLine($"induction pointer {pointer} ok={ok} array={array} start={start} step={step} defs={list.Count}");
            if (!ok || array == null || step == 0 || defs.TryGetValue(array, out var arrayDefs) && arrayDefs.Count != 1
                    && !NotRedefinedAfter(graph, list.Where(d => d.Operands[1] is LocalVariable { Type: SzArrayTypeAnalysisContext }).Concat(startDefinitions.Values), arrayDefs)) continue;
            var element = ((SzArrayTypeAnalysisContext)array.Type!).ElementType;
            var scalar = element.IsEnumType ? element.EnumUnderlyingType : element;
            // (BDSP fork) struct elements too: P as the element's address (receiver / ref / in argument) or [P + A] on one field
            var isStruct = scalar != null && element.IsValueType && !element.IsEnumType && !TypeSizes.IsScalarValueType(scalar)
                && !element.HasAnyGenericParameters() && element is not GenericInstanceTypeAnalysisContext;
            if (scalar == null || element.IsValueType && !TypeSizes.IsScalarValueType(scalar) && !isStruct) continue;
            var size = isStruct ? TypeSizes.UnboxedSize(element, 8) : element.IsValueType ? TypeSizes.UnboxedSize(scalar, 8) : 8;
            // (BDSP fork) a struct pointer may start INSIDE element 0 (`p = &arr[0].AudioInstance; p += sizeof`): its uses
            // [P + A] are at byte A + inner0 of the element P's counter names
            var inner0 = isStruct && start >= 0x20 ? (start - 0x20) % size : 0;
            if (size <= 0 || step != size || (start - 0x20) % size != inner0) continue;
            // (gap-rejects r9) a scalar/reference pointer may start ONE element before element 0 (`p = arr + 0x18; i = -1`:
            // ContestUtils.FindRankData's rankDatas[i - 1]): its counter starts at -1, and an access at -1 is IL's
            // IndexOutOfRange exactly where the native code's own bounds check throws (C# indexing never reads the header)
            var before = start < 0x20;
            if (before && (isStruct || start != 0x20 - size)) continue;
            // (BDSP fork) the counter's first value: [P + A] with a NEGATIVE A (clang points P past the bytes it stores, `str
            // s0, [x11, #-0xc]`) is still an element of the array while counter0 + A/size stays >= 0 (P only moves forward)
            var counter0 = (start - 0x20 - inner0) / size;
            // every other use: a full-width access through it
            var accesses = new List<(Instruction Instruction, int Slot, long Addend)>();
            var structUses = new List<(Instruction Instruction, int Slot, FieldAnalysisContext? Field, long Addend)>();
            // (gap-typetail) a store of the first bytes of a same-typed struct local into the element (ldr x8, [sp, #..] of a
            // Vector3; str x8, [p, #-8] = x and y, the z stored on its own): one field copy per leaf in those bytes
            var copies = new Dictionary<Instruction, (LocalVariable Source, List<(long Offset, long Size)> Leaves)>();
            var throughField = new HashSet<Instruction>();
            var nestedLeaves = new Dictionary<Instruction, (long Inner, int Width)>();
            // (gap-battlelogic r2) narrow zero-extending loads inside one integral leaf: the leaf and its bytes at the load's offset
            var narrowLeaves = new Dictionary<Instruction, (FieldAnalysisContext Leaf, long Inner, int Width)>();
            foreach (var instruction in graph.Instructions)
            {
                if (list.Contains(instruction) || steppers.Contains(instruction)) continue;
                for (var slot = 0; slot < instruction.Operands.Count; slot++)
                {
                    var operand = instruction.Operands[slot];
                    if (!isStruct && operand is MemoryOperand { Base: LocalVariable b, Index: null } m && ReferenceEquals(b, pointer)
                        && (instruction.OpCode == OpCode.Move && slot < 2
                            && (slot == 0 ? instruction.NativeWriteSize : instruction.NativeReadSize) == size
                            // (gap-rejects r9) `return [P]` of the element's width (FindRankData's return rankDatas[i - 1])
                            || instruction.OpCode == OpCode.Return && slot == 0 && ReturnWidth(method) == size) && m.Addend % size == 0
                        && counter0 + m.Addend / size >= (before ? -1 : 0))
                    { accesses.Add((instruction, slot, m.Addend)); continue; }
                    if (isStruct && operand is MemoryOperand { Base: LocalVariable sb, Index: null } sm && ReferenceEquals(sb, pointer)
                        && instruction.OpCode == OpCode.Move && slot < 2
                        && (slot == 0 ? instruction.NativeWriteSize : instruction.NativeReadSize) is var width and > 0)
                    {
                        // floor division: a negative A names an earlier element (never before element 0)
                        var rel = sm.Addend + inner0;
                        var inner = (rel % size + size) % size;
                        if (counter0 + (rel - inner) / size < 0) { ok = false; break; }
                        // (gap-typetail) the first bytes of a same-typed struct local first: an untyped integer register holding a
                        // float field's bits (ldr w9, [sp, #0x10] of a Vector2; str w9, [p]) is a field copy, not an int stored as x
                        if (slot == 0 && inner == 0 && instruction.Operands[1] is LocalVariable { Type: null }
                            && StructPrefixCopy(graph, defs, instruction, element, width) is { } firstCopy)
                        { structUses.Add((instruction, slot, null, rel - inner)); copies[instruction] = firstCopy; continue; }
                        // (BDSP fork) the whole element copied to / from a local of the element type: arr[i] itself
                        if (inner == 0 && width == size && instruction.Operands[1 - slot] is LocalVariable { Type: { } wholeType }
                            && TrivialConstructorRecovery.SameType(wholeType, element))
                        { accesses.Add((instruction, slot, rel)); continue; }
                        var fields = element.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0 && f.Offset == inner).ToList();
                        // never a field into (or out of) a local of a struct type of its own: that is a copy of more than the field
                        var structLocal = instruction.Operands[1 - slot] is LocalVariable { Type: { IsValueType: true } otherType } && !otherType.IsEnumType
                            && !TypeSizes.IsScalarValueType(otherType);
                        if (!structLocal && fields is [var only] && (only.FieldType.IsValueType ? TypeSizes.UnboxedSize(only.FieldType.IsEnumType ? only.FieldType.EnumUnderlyingType! : only.FieldType, 8) : 8) == width
                            && (TypeSizes.IsScalarValueType(only.FieldType.IsEnumType ? only.FieldType.EnumUnderlyingType! : only.FieldType) || !only.FieldType.IsValueType))
                        { structUses.Add((instruction, slot, only, sm.Addend + inner0 - inner)); continue; }
                        // (gap-memory r18) a scalar field read or written together with the padding after it (`ldp x21, x25, [x27,
                        // #-8]` over PreloadRequest's assetBundleName and its bool loadAllAssets + 7 padding bytes; AssetManager
                        // .SetupOperation): no other leaf of the element in those bytes, so the access is that field alone
                        if (!structLocal && fields is [var padded] && padded.FieldType.IsValueType
                            && (padded.FieldType.IsEnumType ? padded.FieldType.EnumUnderlyingType! : padded.FieldType) is var paddedScalar
                            && TypeSizes.IsScalarValueType(paddedScalar) && paddedScalar.FullName is not ("System.Single" or "System.Double")
                            && TypeSizes.UnboxedSize(paddedScalar, 8) is var paddedSize && paddedSize < width && inner + width <= size
                            && ConstantStoreLaneRecovery.LeafRanges(element) is { } elementLeaves
                            && elementLeaves.Where(l => l.Offset < inner + width && l.Offset + l.Size > inner).ToList() is [var paddedLeaf]
                            && paddedLeaf.Offset == inner && paddedLeaf.Size == paddedSize)
                        { structUses.Add((instruction, slot, padded, sm.Addend + inner0 - inner)); continue; }
                        if (slot == 0 && inner == 0 && StructPrefixCopy(graph, defs, instruction, element, width) is { } copy)
                        { structUses.Add((instruction, slot, null, rel - inner)); copies[instruction] = copy; continue; }
                        // (gap-memory r19) a scalar leaf of a NESTED struct field (MaskColor[i].color.r: `ldp s8, s9, [x24, #-0xc]`
                        // over Color's lanes; ColorVariation.Property.Update), as the main loop's NestedLeaf: the full field path
                        if (!structLocal && NestedFieldAccess.FindInMemory(element, new LocalVariable("nested-proof", new Register(null, "nested-proof"),
                                new ByRefTypeAnalysisContext(element)), inner, width, method) is { Parent: not null } nestedProof
                            && (nestedProof.Field.FieldType.IsEnumType ? nestedProof.Field.FieldType.EnumUnderlyingType : nestedProof.Field.FieldType) is { } nestedStorage
                            && (!nestedStorage.IsValueType || TypeSizes.IsScalarValueType(nestedStorage)))
                        { structUses.Add((instruction, slot, null, sm.Addend + inner0 - inner)); nestedLeaves[instruction] = (inner, width); continue; }
                        // (gap-battlelogic r2) a narrow zero-extending load inside one integral leaf (Section_G_Start.resetForm's
                        // (byte)table[i].formno_after as `ldrb w2, [x22]` of a ushort): the leaf read whole, then its bytes
                        // (TypeTailRecovery.NarrowFieldLoad - the conditions it checks are checked here first)
                        if (!structLocal && slot == 1 && width is 1 or 2 or 4 && instruction.Operands[0] is LocalVariable narrowDestination
                            && ConstantStoreLaneRecovery.LeafRanges(element) is { } narrowLeavesOfElement
                            && narrowLeavesOfElement.Where(l => l.Offset < inner + width && l.Offset + l.Size > inner).ToList() is [var narrowRange]
                            && narrowRange.Offset <= inner && inner + width <= narrowRange.Offset + narrowRange.Size && width < narrowRange.Size
                            && element.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0 && f.Offset == narrowRange.Offset).ToList() is [var narrowLeaf]
                            && (narrowLeaf.FieldType.IsEnumType ? narrowLeaf.FieldType.EnumUnderlyingType : narrowLeaf.FieldType)?.FullName
                                is "System.Int16" or "System.UInt16" or "System.Char" or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64"
                            && (narrowDestination.Type == null || narrowDestination.Type.FullName is "System.Byte" or "System.UInt16" or "System.UInt32"
                                or "System.Int32" or "System.Int64" or "System.UInt64" or "System.SByte" or "System.Int16" or "System.Boolean")
                            && TypeTailRecovery.UnsignedLoad(method.AppContext, instruction.NativeAddress))
                        {
                            structUses.Add((instruction, slot, null, sm.Addend + inner0 - inner));
                            narrowLeaves[instruction] = (narrowLeaf, inner - narrowRange.Offset, width);
                            continue;
                        }
                        if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_INDUCTION") == method.UnderlyingPointer.ToString("X"))
                            System.Console.Error.WriteLine($"induction pointer {pointer} refused struct use {instruction} width {width} inner {inner}");
                        ok = false; break;
                    }
                    if (isStruct && inner0 == 0 && ReferenceEquals(operand, pointer) && instruction.OpCode is OpCode.Call or OpCode.CallVoid
                        && instruction.Operands[0] is MethodAnalysisContext callee)
                    {
                        var first = instruction.OpCode == OpCode.Call ? 2 : 1;
                        var ordinal = slot - first - (callee.IsStatic ? 0 : 1);
                        if (!callee.IsStatic && slot == first && TrivialConstructorRecovery.SameType(callee.DeclaringType, element)
                            || ordinal >= 0 && ordinal < callee.Parameters.Count
                                && callee.Parameters[ordinal].ParameterType is ByRefTypeAnalysisContext { ElementType: { } pt }
                                && TrivialConstructorRecovery.SameType(pt, element))
                        { structUses.Add((instruction, slot, null, 0)); continue; }
                    }
                    // (gap-typetail r5c) a field already resolved through the pointer (typed as the element by a struct receiver use:
                    // PlaySealEffect's p.SealId beside p.GetPosition()): the same field of the element
                    if (isStruct && inner0 == 0 && operand is FieldReference resolved && instruction.OpCode == OpCode.Move && slot < 2
                        && ReferenceEquals(RootOf(resolved), pointer) && !Mentions(instruction.Operands[1 - slot], pointer))
                    { structUses.Add((instruction, slot, null, 0)); throughField.Add(instruction); continue; }
                    if (Mentions(operand, pointer)) { ok = false; break; }
                }
                if (!ok) break;
            }
            if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_INDUCTION") == method.UnderlyingPointer.ToString("X"))
                System.Console.Error.WriteLine($"induction pointer {pointer} uses ok={ok} accesses={accesses.Count} struct={structUses.Count} inner0={inner0}");
            if (!ok || accesses.Count == 0 && structUses.Count == 0) continue;
            var nameC = "pointer_counter_" + nextIndex;
            var counter = new LocalVariable(nameC, new Register(null, nameC), system.SystemInt32Type);
            method.Locals.Add(counter);
            foreach (var d in list)
            {
                var home = graph.Blocks.First(b => b.Instructions.Contains(d));
                var update = d.Operands[1] is LocalVariable { Type: SzArrayTypeAnalysisContext } || startDefinitions.ContainsKey(d)
                    ? new Instruction(nextIndex++, OpCode.Move, counter, new Immediate((start - 0x20 - inner0) / size))
                    : new Instruction(nextIndex++, OpCode.Add, counter, counter, new Immediate(1));
                home.Instructions.Insert(home.Instructions.IndexOf(d) + 1, update);
            }
            foreach (var (instruction, slot, addend) in accesses)
            {
                IOperand index = counter;
                if (addend != 0)
                {
                    var home = graph.Blocks.First(b => b.Instructions.Contains(instruction));
                    var nameT = "pointer_index_" + nextIndex;
                    var t = new LocalVariable(nameT, new Register(null, nameT), system.SystemInt32Type);
                    method.Locals.Add(t);
                    var add = new Instruction(nextIndex++, OpCode.Add, t, counter, new Immediate(addend / size));
                    home.Instructions.Insert(home.Instructions.IndexOf(instruction), add);
                    foreach (var branch in graph.Instructions)
                    for (var s = 0; s < branch.Operands.Count; s++)
                        if (ReferenceEquals(branch.Operands[s], instruction)) branch.SetOperand(s, add);
                    index = t;
                }
                instruction.SetOperand(slot, new ArrayAccess(array, index));
                if (instruction.OpCode == OpCode.Return) { }
                else if (slot == 0) instruction.NativeWriteSize = 0; else instruction.NativeReadSize = 0;
                // (gap-typetail r5) the element loaded into an untyped single-definition local is of the element type (a class
                // element: WAZA_SET w = waza[i]; then w.truth - resolved by the late field pass after this one)
                if (slot == 1 && instruction.Operands[0] is LocalVariable { Type: null } loaded && defs.GetValueOrDefault(loaded)?.Count == 1
                    && array.Type is SzArrayTypeAnalysisContext { ElementType: { IsValueType: false } elementType } && !elementType.HasAnyGenericParameters()
                    && elementType is not (SzArrayTypeAnalysisContext or PointerTypeAnalysisContext or ByRefTypeAnalysisContext or GenericParameterTypeAnalysisContext))
                {
                    loaded.Type = elementType;
                    (method.LateTypedElements ??= []).Add(loaded);
                }
            }
            foreach (var (instruction, slot, field, addend) in structUses)
            {
                var home = graph.Blocks.First(b => b.Instructions.Contains(instruction));
                IOperand index = counter;
                var prefix = new List<Instruction>();
                if (addend != 0)
                {
                    var nameT = "pointer_index_" + nextIndex;
                    var t = new LocalVariable(nameT, new Register(null, nameT), system.SystemInt32Type);
                    method.Locals.Add(t);
                    prefix.Add(new Instruction(nextIndex++, OpCode.Add, t, counter, new Immediate(addend / size)));
                    index = t;
                }
                var nameE = "pointer_element_" + nextIndex;
                var elementRef = new LocalVariable(nameE, new Register(null, nameE), new ByRefTypeAnalysisContext(element));
                method.Locals.Add(elementRef);
                prefix.Add(new Instruction(nextIndex++, OpCode.Move, elementRef, new AddressOf(new ArrayAccess(array, index))));
                home.Instructions.InsertRange(home.Instructions.IndexOf(instruction), prefix);
                foreach (var branch in graph.Instructions)
                for (var s2 = 0; s2 < branch.Operands.Count; s2++)
                    if (ReferenceEquals(branch.Operands[s2], instruction)) branch.SetOperand(s2, prefix[0]);
                if (copies.TryGetValue(instruction, out var copy))
                {
                    var at = home.Instructions.IndexOf(instruction);
                    for (var n = 0; n < copy.Leaves.Count; n++)
                    {
                        var (leafOffset, leafSize) = copy.Leaves[n];
                        var target = NestedFieldAccess.Find(element, elementRef, leafOffset, (int)leafSize, method)!;
                        var source = NestedFieldAccess.Find(copy.Source.Type!, copy.Source, leafOffset, (int)leafSize, method)!;
                        if (n == 0) { instruction.SetOperands(target, source); instruction.NativeWriteSize = 0; instruction.NativeReadSize = 0; }
                        else home.Instructions.Insert(at + n, new Instruction(nextIndex++, OpCode.Move, target, source));
                    }
                }
                else if (throughField.Contains(instruction))
                    instruction.SetOperand(slot, InlineClassCastRecovery.Replace(instruction.Operands[slot], pointer, elementRef));
                else if (narrowLeaves.TryGetValue(instruction, out var narrowAt))
                {
                    var leafRef = new FieldReference(narrowAt.Leaf, elementRef, narrowAt.Leaf.Offset);
                    if (TypeTailRecovery.NarrowFieldLoad(method, instruction, leafRef, narrowAt.Inner, narrowAt.Width, ref nextIndex,
                            out var narrowPart, out var narrowPartType) is { } narrowPrefix && narrowPart != null && narrowPartType != null)
                    {
                        home.Instructions.InsertRange(home.Instructions.IndexOf(instruction), narrowPrefix);
                        TypeTailRecovery.ConvertLoad(method, instruction, narrowPart, narrowPartType);
                    }
                    else instruction.SetOperand(slot, new MemoryOperand(elementRef, null, narrowAt.Leaf.Offset + narrowAt.Inner, 0));
                }
                else if (nestedLeaves.TryGetValue(instruction, out var nestedAt)
                    && NestedFieldAccess.FindInMemory(element, elementRef, nestedAt.Inner, nestedAt.Width, method) is { } nestedLeaf)
                {
                    instruction.SetOperand(slot, nestedLeaf);
                    if (slot == 0) instruction.NativeWriteSize = 0; else instruction.NativeReadSize = 0;
                    if (slot == 1 && instruction.Destination is LocalVariable { Type: null } nestedLoaded
                        && defs.TryGetValue(nestedLoaded, out var nestedDefs) && nestedDefs.Count == 1)
                    { nestedLoaded.Type = nestedLeaf.Field.FieldType; LateTyped(method, nestedLoaded); }
                }
                else if (field == null) instruction.SetOperand(slot, elementRef);
                else
                {
                    instruction.SetOperand(slot, new FieldReference(field, elementRef, field.Offset));
                    if (slot == 0) instruction.NativeWriteSize = 0; else instruction.NativeReadSize = 0;
                    // (BDSP fork) the value loaded through the pointer was untyped at the type fixpoint: it is the field's
                    // (a reference compared against 0 is a null test, not an int)
                    if (slot == 1 && instruction.Destination is LocalVariable { Type: null } loaded
                        && defs.TryGetValue(loaded, out var loadedDefs) && loadedDefs.Count == 1)
                    { loaded.Type = field.FieldType; LateTyped(method, loaded); }
                }
            }
            count++;
        }
        if (count > 0) DeadCodeEliminator.Run(method);
        return count;
    }

    // (gap-typetail) store [P + A] = v (width W) where v's one definition reads the first W bytes of a local S of exactly the
    // element's type, earlier in the same block with nothing in between writing S or taking its address: the leaves of the
    // element inside [0, W) (each wholly inside; padding is not copied, no managed code reads it), each resolvable in both
    private static (LocalVariable Source, List<(long Offset, long Size)> Leaves)? StructPrefixCopy(Cpp2IL.Core.Graphs.ISILControlFlowGraph graph,
        Dictionary<LocalVariable, List<Instruction>> defs, Instruction store, TypeAnalysisContext element, int width)
    {
        if (store.Operands is not [_, LocalVariable value] || !defs.TryGetValue(value, out var valueDefs)
            || valueDefs is not [{ OpCode: OpCode.Move, Operands: [_, LocalVariable { Type: { } sourceType } source] } read]
            || read.NativeReadSize != width || !TrivialConstructorRecovery.SameType(sourceType, element)
            || graph.Instructions.Count(i => i.Operands.Any(o => Mentions(o, value))) != 2) return null;
        var block = graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(store));
        if (block == null || !block.Instructions.Contains(read)) return null;
        var from = block.Instructions.IndexOf(read); var to = block.Instructions.IndexOf(store);
        if (from >= to) return null;
        for (var i = from + 1; i < to; i++)
        {
            var between = block.Instructions[i];
            if (between.OpCode is OpCode.Call or OpCode.CallVoid or OpCode.IndirectCall
                || between.Destination is LocalVariable d && ReferenceEquals(d, source)
                || between.Destination is FieldReference f && ReferenceEquals(f.Local, source)
                || between.Operands.Any(o => o is AddressOf a && Mentions(a.Target, source))) return null;
        }
        if (ConstantStoreLaneRecovery.LeafRanges(element) is not { } ranges) return null;
        var inside = new List<(long Offset, long Size)>();
        foreach (var (offset, size) in ranges.OrderBy(r => r.Offset))
        {
            if (offset + size <= 0 || offset >= width) continue;
            if (offset < 0 || offset + size > width) return null;
            inside.Add((offset, size));
        }
        if (inside.Count == 0) return null;
        var probe = new LocalVariable("probe", new Register(null, "probe"), new ByRefTypeAnalysisContext(element));
        foreach (var (offset, size) in inside)
            if (NestedFieldAccess.Find(element, probe, offset, (int)size) == null || NestedFieldAccess.Find(element, source, offset, (int)size) == null) return null;
        return (source, inside);
    }

    // (BDSP fork) a coalesced array local (`_se_datas` loaded again for a second loop) is still the pointer's array when none
    // of its definitions can run after the pointer's start: the pointer and every use of it live only where the starts reach
    private static bool NotRedefinedAfter(Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, IEnumerable<Instruction> starts, List<Instruction> arrayDefs)
    {
        var reached = new HashSet<Cpp2IL.Core.Graphs.Block>();
        var pending = new Queue<Cpp2IL.Core.Graphs.Block>();
        foreach (var start in starts)
        {
            var home = graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(start));
            if (home == null) return false;
            // a definition after the start in its own block
            var at = home.Instructions.IndexOf(start);
            if (arrayDefs.Any(d => home.Instructions.IndexOf(d) > at)) return false;
            foreach (var successor in home.Successors) pending.Enqueue(successor);
        }
        while (pending.Count > 0)
        {
            var block = pending.Dequeue();
            if (!reached.Add(block)) continue;
            if (arrayDefs.Any(d => block.Instructions.Contains(d))) return false;
            foreach (var successor in block.Successors) pending.Enqueue(successor);
        }
        return true;
    }

    // (BDSP fork) out of SSA a strength-reduced offset is often a GROUP of locals: `off = 0` before the loop, `t = off + 16`
    // in the body, `off = t` on the back edge (and phi copies `t = 0` on the entry edge). Locals joined by copies and
    // `+ S` steps whose definitions are all one constant start I0, a copy of a member, or a member plus one step S > 0
    // only ever hold I0 + n*S (n >= 0): each member is an induction (I0, S) like a self-stepping local.
    private static long Gcd(long a, long b) { while (b != 0) (a, b) = (b, a % b); return a; }

    private static void Classes(Dictionary<LocalVariable, List<Instruction>> defs, Dictionary<LocalVariable, (long Start, long Step)> inductions)
    {
        var parent = new Dictionary<LocalVariable, LocalVariable>();
        LocalVariable Find(LocalVariable l) { while (parent.TryGetValue(l, out var p) && !ReferenceEquals(p, l)) l = p; return l; }
        foreach (var (local, list) in defs)
        foreach (var d in list)
        {
            LocalVariable? from = d switch
            {
                { OpCode: OpCode.Move, Operands: [_, LocalVariable f] } => f,
                { OpCode: OpCode.Add, Operands: [_, LocalVariable f, Immediate] } => f,
                _ => null,
            };
            if (from == null || !defs.ContainsKey(from)) continue;
            parent.TryAdd(local, local); parent.TryAdd(from, from);
            var (a, b) = (Find(local), Find(from));
            if (!ReferenceEquals(a, b)) parent[a] = b;
        }
        foreach (var group in parent.Keys.GroupBy(Find))
        {
            var members = group.ToHashSet();
            if (members.Count < 2) continue;
            long? start = null, step = null; var ok = true;
            foreach (var member in members)
            foreach (var d in defs[member])
            {
                if (d is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: >= 0 and < 1 << 20 } init] })
                { if (start != null && start != init.Value) ok = false; start = init.Value; }
                else if (d is { OpCode: OpCode.Move, Operands: [_, LocalVariable copy] } && members.Contains(copy)) { }
                // (gap-typetail r5b) several steps (a nested loop over one byte offset: += 2 inner, += 12 outer from a saved copy,
                // BoxWork.ChangeTeam): the offset is still I0 + n*g for g the steps' gcd, n >= 0
                else if (d is { OpCode: OpCode.Add, Operands: [_, LocalVariable from, Immediate { Value: > 0 and <= 4096 } by] } && members.Contains(from))
                    step = step == null ? by.Value : Gcd(step.Value, by.Value);
                else ok = false;
                if (!ok) break;
            }
            if (!ok || start == null || step == null) continue;
            foreach (var member in members) inductions.TryAdd(member, (start.Value, step.Value));
        }
    }

    // (gap-typetail) A struct-array access through P = Q + off where Q = arr + D (D a multiple of the element size, proven from its
    // definition: 12 * i, (i + 2i) << 2 through sign-extensions of one int) and off a byte offset stepping by multiples of the size
    // in EITHER direction (`for (i = n - 1; i > 0; i--) a[i] = a[i - 1]`: off -= 12): [P + A] is a leaf of
    // arr[D / size + (off - I0) / size + (I0 + A - 0x20 - fo) / size], the index computed where P is (off steps after it). An
    // access no single leaf takes, a W-byte load whose value goes only into one W-byte store at the same offset of another such
    // element (x and y of a Vector3 moved as 8 bytes), becomes one field copy per leaf in those bytes.
    private static int ScaledBaseAccesses(MethodAnalysisContext method, ref int nextIndex)
    {
        var graph = method.ControlFlowGraph!;
        var system = method.AppContext.SystemTypes;
        var defs = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.ToList());
        // byte-offset inductions with signed steps: one constant start, steps off = off +/- k
        var steps = new Dictionary<LocalVariable, (long Start, List<long> Steps)>();
        foreach (var (local, list) in defs)
        {
            long? start = null; var stepList = new List<long>(); var ok = list.Count >= 2;
            foreach (var d in list)
            {
                if (d is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: > -(1 << 20) and < 1 << 20 } init] } && (start == null || start == init.Value)) start = init.Value;  // (r5) the same start on several entry paths
                else if (d is { OpCode: OpCode.Add or OpCode.Subtract, Operands: [_, LocalVariable self, Immediate { Value: > 0 and <= 4096 } by] } && ReferenceEquals(self, local))
                    stepList.Add(d.OpCode == OpCode.Add ? by.Value : -by.Value);
                else { ok = false; break; }
            }
            if (ok && start != null && stepList.Count > 0) steps[local] = (start.Value, stepList);
        }
        if (steps.Count == 0) return 0;
        var count = 0;
        var pending = new List<(Instruction Access, int Slot, Instruction AddressDef, LocalVariable Array, TypeAnalysisContext Element, long Size,
            AffineValue D, LocalVariable Off, long Start, long Bias, long Fo, int Width)>();
        foreach (var block in graph.Blocks)
        foreach (var access in block.Instructions)
        {
            if (access.OpCode != OpCode.Move || access.Operands.Count != 2) continue;
            for (var slot = 0; slot < 2; slot++)
            {
                var width = slot == 0 ? access.NativeWriteSize : access.NativeReadSize;
                if (width is not (1 or 2 or 4 or 8) || access.Operands[slot] is not MemoryOperand { Base: LocalVariable p } memory) continue;
                // P = x + y: an Add defining the base, or (r5) the access's own base + index register pair ([off + Q])
                LocalVariable x, y; Instruction pDef;
                if (memory.Index == null)
                {
                    if (!defs.TryGetValue(p, out var pDefs) || pDefs is not [{ OpCode: OpCode.Add, Operands: [_, LocalVariable px, LocalVariable py] } addressDef]) continue;
                    (x, y, pDef) = (px, py, addressDef);
                }
                else if (memory is { Index: LocalVariable pi, Scale: 0 or 1 }) (x, y, pDef) = (p, pi, access);
                else continue;
                var (q, off) = steps.ContainsKey(y) ? (x, y) : steps.ContainsKey(x) ? (y, x) : (null, null);
                // Q = arr + D, D a local or (r5) a constant (arr + 0x20 hoisted out of the loop: storeActionSelectSendData)
                if (q == null || off == null) continue;
                LocalVariable a; IOperand dOperand; Instruction? qDef;
                if (defs.TryGetValue(q, out var qDefs) && qDefs is [{ OpCode: OpCode.Add, Operands: [_, LocalVariable qa, var qd] } qAdd]
                    && qd is LocalVariable or Immediate) (a, dOperand, qDef) = (qa, qd, qAdd);
                else continue;
                if (a.Type is not SzArrayTypeAnalysisContext { ElementType: var element }
                    || !element.IsValueType || element.IsEnumType || TypeSizes.IsScalarValueType(element) || element.HasAnyGenericParameters()) continue;
                var size = element is GenericInstanceTypeAnalysisContext ? ClosedGenericValueLayout.LayoutFields(element, 8)?.Size ?? 0 : TypeSizes.UnboxedSize(element, 8);
                var (start, stepList) = steps[off];
                if (size <= 0 || stepList.Any(st => st % size != 0)) continue;
                var qBlock = graph.Blocks.First(b => b.Instructions.Contains(qDef ?? pDef));
                var qAt = qDef == null ? -1 : qBlock.Instructions.IndexOf(qDef);
                AffineValue affine;
                if (dOperand is LocalVariable dLocal)
                {
                    if (!defs.TryGetValue(dLocal, out var dDefs) || dDefs.Count != 1) continue;
                    // D's value: an integer combination of int roots, every coefficient a multiple of size
                    if (Affine(graph, dLocal, defs, qBlock, qAt, 0) is not { } dAffine || dAffine.Terms.Values.Any(c => c % size != 0)) continue;
                    affine = dAffine;
                }
                else affine = new(new(), ((Immediate)dOperand).Value);
                if (qDef == null || ReferenceEquals(pDef, access) || !qBlock.Instructions.Contains(pDef))
                {
                    // the array is taken at the access itself, or Q is in another block than P (hoisted out of the loop): the array
                    // and D must be the same values there as at Q - each defined at most once (a parameter: never)
                    if (defs.TryGetValue(a, out var aDefs) && aDefs.Count > 1 || dOperand is LocalVariable dl && defs.GetValueOrDefault(dl)?.Count != 1) continue;
                }
                else
                {
                    // Q and P in one block, Q first, neither the array nor D redefined between them (the array is taken at P)
                    var pAt = qBlock.Instructions.IndexOf(pDef);
                    if (qAt >= pAt || qBlock.Instructions.Skip(qAt + 1).Take(pAt - qAt - 1)
                            .Any(i => ReferenceEquals(i.Destination, a) || ReferenceEquals(i.Destination, dOperand))) continue;
                }
                // the constant part of D joins the byte offset (it need not be a multiple of the size: arr + 0x20 + off)
                var rel = start + memory.Addend + affine.Constant - 0x20;
                var fo = ((rel % size) + size) % size;
                var bias = (rel - fo) / size;
                // D is computed from its roots (each defined once, typed int/long: the same value at P), never from D itself (its
                // register type - a 64-bit smull typed int later - is not trustworthy here)
                if (affine.Terms.Keys.Any(r => !defs.TryGetValue(r, out var rDefs) || rDefs.Count != 1
                        || r.Type?.FullName is not ("System.Int32" or "System.Int64"))) continue;
                pending.Add((access, slot, pDef, a, element, size, new AffineValue(affine.Terms, 0), off, start, bias, fo, width));
            }
        }
        if (pending.Count == 0) return 0;
        LocalVariable Temp(string stem, TypeAnalysisContext type, ref int serial) { var n = stem + serial++; var l = new LocalVariable(n, new Register(null, n), type); method.Locals.Add(l); return l; }
        // the element address, computed where P is defined
        LocalVariable ElementRef((Instruction Access, int Slot, Instruction AddressDef, LocalVariable Array, TypeAnalysisContext Element, long Size,
            AffineValue D, LocalVariable Off, long Start, long Bias, long Fo, int Width) e, ref int serial)
        {
            var prefix = new List<Instruction>();
            var i64 = system.SystemInt64Type;
            var affine = e.D;
            IOperand dIndex = new Immediate(0);
            foreach (var (root, coefficient) in affine.Terms)
            {
                var wide = Temp("scaled_d", i64, ref serial);
                prefix.Add(new Instruction(serial++, OpCode.NumericConvert, wide, i64, root.Type!, root));
                var scaled = Temp("scaled_d", i64, ref serial);
                prefix.Add(new Instruction(serial++, OpCode.Multiply, scaled, wide, new Immediate(coefficient / e.Size)));
                var acc = Temp("scaled_d", i64, ref serial);
                prefix.Add(new Instruction(serial++, OpCode.Add, acc, dIndex, scaled));
                dIndex = acc;
            }
            if (e.Off.Type == null) e.Off.Type = i64;
            var moved = Temp("scaled_off", i64, ref serial);
            prefix.Add(new Instruction(serial++, OpCode.Subtract, moved, e.Off, new Immediate(e.Start)));
            var movedIndex = Temp("scaled_off", i64, ref serial);
            prefix.Add(new Instruction(serial++, OpCode.Divide, movedIndex, moved, new Immediate(e.Size)));
            var sum = Temp("scaled_index", i64, ref serial);
            prefix.Add(new Instruction(serial++, OpCode.Add, sum, dIndex, movedIndex));
            IOperand total = sum;
            if (e.Bias != 0) { var b = Temp("scaled_index", i64, ref serial); prefix.Add(new Instruction(serial++, OpCode.Add, b, sum, new Immediate(e.Bias))); total = b; }
            var index = Temp("scaled_index", system.SystemInt32Type, ref serial);
            prefix.Add(new Instruction(serial++, OpCode.NumericConvert, index, system.SystemInt32Type, i64, total));
            var snapshot = Temp("scaled_array", e.Array.Type!, ref serial);
            prefix.Insert(0, new Instruction(serial++, OpCode.Move, snapshot, e.Array));
            var elementRef = Temp("scaled_element", new ByRefTypeAnalysisContext(e.Element), ref serial);
            prefix.Add(new Instruction(serial++, OpCode.Move, elementRef, new AddressOf(new ArrayAccess(snapshot, index))));
            var home = graph.Blocks.First(bl => bl.Instructions.Contains(e.AddressDef));
            home.Instructions.InsertRange(home.Instructions.IndexOf(e.AddressDef), prefix);
            foreach (var branch in graph.Instructions)
            for (var s2 = 0; s2 < branch.Operands.Count; s2++)
                if (ReferenceEquals(branch.Operands[s2], e.AddressDef)) branch.SetOperand(s2, prefix[0]);
            return elementRef;
        }
        // per address definition AND element bias: two accesses through one P may lie in different elements ([P] and [P + 8] of
        // 8-byte elements: arr[k] and arr[k + 1]) - one shared ref would read the first element twice (fixed in r5)
        var refs = new Dictionary<(Instruction, long), LocalVariable>();
        var serialNo = nextIndex;
        // leaves first; then load/store pairs no single leaf takes
        var leftovers = new List<(Instruction Access, int Slot, Instruction AddressDef, LocalVariable Array, TypeAnalysisContext Element, long Size,
            AffineValue D, LocalVariable Off, long Start, long Bias, long Fo, int Width)>();
        var probe = new LocalVariable("probe", new Register(null, "probe"), null);
        foreach (var e in pending)
        {
            probe.Type = new ByRefTypeAnalysisContext(e.Element);
            if (NestedFieldAccess.FindInMemory(e.Element, probe, e.Fo, e.Width, method) is not { } leaf
                || (leaf.Field.FieldType.IsEnumType ? leaf.Field.FieldType.EnumUnderlyingType : leaf.Field.FieldType) is not { } storage
                || storage.IsValueType && !TypeSizes.IsScalarValueType(storage)) { leftovers.Add(e); continue; }
            if (!refs.TryGetValue((e.AddressDef, e.Bias), out var elementRef)) refs[(e.AddressDef, e.Bias)] = elementRef = ElementRef(e, ref serialNo);
            var real = NestedFieldAccess.FindInMemory(e.Element, elementRef, e.Fo, e.Width, method)!;
            e.Access.SetOperand(e.Slot, real);
            if (e.Slot == 0) e.Access.NativeWriteSize = 0; else e.Access.NativeReadSize = 0;
            if (e.Slot == 1 && e.Access.Operands[0] is LocalVariable { Type: null } loaded && defs.GetValueOrDefault(loaded)?.Count == 1)
            { loaded.Type = real.Field.FieldType; LateTyped(method, loaded); }
            count++;
        }
        foreach (var load in leftovers.Where(l => l.Slot == 1))
        {
            if (load.Access.Operands[0] is not LocalVariable value || defs.GetValueOrDefault(value)?.Count != 1) continue;
            var uses = graph.Instructions.Where(i => !ReferenceEquals(i, load.Access) && i.Operands.Any(o => Mentions(o, value))).ToList();
            if (uses is not [var storeInstruction]) continue;
            var store = leftovers.FirstOrDefault(s2 => s2.Slot == 0 && ReferenceEquals(s2.Access, storeInstruction));
            if (store.Access == null || !ReferenceEquals(storeInstruction.Operands[1], value) || store.Width != load.Width || store.Fo != load.Fo
                || !TrivialConstructorRecovery.SameType(store.Element, load.Element)) continue;
            var block = graph.Blocks.First(b => b.Instructions.Contains(load.Access));
            if (!block.Instructions.Contains(storeInstruction)) continue;
            var from = block.Instructions.IndexOf(load.Access); var to = block.Instructions.IndexOf(storeInstruction);
            // nothing between writes memory or calls (other loads are fine)
            if (from >= to || block.Instructions.Skip(from + 1).Take(to - from - 1).Any(i => i.IsCall
                    || i.Destination is not null and not LocalVariable)) continue;
            if (ConstantStoreLaneRecovery.LeafRanges(load.Element) is not { } ranges) continue;
            var inside = new List<(long Offset, long Size)>(); var tiled = true;
            foreach (var (o, sz) in ranges.OrderBy(r => r.Offset))
            {
                if (o + sz <= load.Fo || o >= load.Fo + load.Width) continue;
                if (o < load.Fo || o + sz > load.Fo + load.Width) { tiled = false; break; }
                inside.Add((o, sz));
            }
            if (!tiled || inside.Count == 0) continue;
            if (!refs.TryGetValue((load.AddressDef, load.Bias), out var sourceRef)) refs[(load.AddressDef, load.Bias)] = sourceRef = ElementRef(load, ref serialNo);
            if (!refs.TryGetValue((store.AddressDef, store.Bias), out var targetRef)) refs[(store.AddressDef, store.Bias)] = targetRef = ElementRef(store, ref serialNo);
            // the reads stay at the load (the fields' values then), the writes at the store
            var temps = new List<LocalVariable>();
            var reads = new List<Instruction>(); var writes = new List<Instruction>();
            foreach (var (o, sz) in inside)
            {
                var srcLeaf = NestedFieldAccess.FindInMemory(load.Element, sourceRef, o, (int)sz, method)!;
                var dstLeaf = NestedFieldAccess.FindInMemory(store.Element, targetRef, o, (int)sz, method)!;
                var t = Temp("scaled_copy", srcLeaf.Field.FieldType, ref serialNo);
                reads.Add(new Instruction(serialNo++, OpCode.Move, t, srcLeaf));
                writes.Add(new Instruction(serialNo++, OpCode.Move, dstLeaf, t));
            }
            load.Access.OpCode = OpCode.Nop; load.Access.SetOperands(); load.Access.NativeReadSize = 0;
            block.Instructions.InsertRange(block.Instructions.IndexOf(load.Access) + 1, reads);
            storeInstruction.OpCode = OpCode.Nop; storeInstruction.SetOperands(); storeInstruction.NativeWriteSize = 0;
            block.Instructions.InsertRange(block.Instructions.IndexOf(storeInstruction) + 1, writes);
            count += 2;
        }
        nextIndex = serialNo + 1;
        return count;
    }

    // (gap-typetail r5) [e + off] through the class elements typed by the pointer inductions (e = arr[c], typed only after the
    // type fixpoint): the field of exactly that width (a reference: 8 bytes), and on through untyped single-definition locals
    // those loads define - only accesses rooted at those locals, nothing else is re-resolved here.
    // (gap-memory r18) a reference typed only now by an induction rewrite (a class field read out of a struct element:
    // _ranking[i]._pokemonIcon): ResolveThroughTypedElements resolves the fields read through it (_pokemonIcon._imageMonsIcon)
    internal static void LateTyped(MethodAnalysisContext method, LocalVariable loaded)
    {
        if (loaded.Type is { IsValueType: false } t && t is not (SzArrayTypeAnalysisContext or PointerTypeAnalysisContext or ByRefTypeAnalysisContext
                or GenericParameterTypeAnalysisContext) && !t.HasAnyGenericParameters())
            (method.LateTypedElements ??= []).Add(loaded);
    }

    public static void ResolveThroughTypedElements(MethodAnalysisContext method)
    {
        if (method.LateTypedElements is not { Count: > 0 } roots || method.ControlFlowGraph is not { } graph) return;
        method.LateTypedElements = null;
        var defCounts = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.Count());
        for (var round = 0; round < 4 && roots.Count > 0; round++)
        {
            var next = new HashSet<LocalVariable>();
            foreach (var instruction in graph.Instructions)
            {
                if (instruction.OpCode != OpCode.Move || instruction.Operands.Count != 2) continue;
                for (var slot = 0; slot < 2; slot++)
                {
                    var width = slot == 0 ? instruction.NativeWriteSize : instruction.NativeReadSize;
                    if (width <= 0 || instruction.Operands[slot] is not MemoryOperand { Base: LocalVariable root, Index: null } memory
                        || !roots.Contains(root) || root.Type is not { IsValueType: false } owner
                        || owner is GenericInstanceTypeAnalysisContext || owner.GenericParameters.Count > 0) continue;
                    // the instance field at exactly that offset, through the base chain (as MetadataResolver does for classes)
                    FieldAnalysisContext? match = null;
                    for (var candidate = owner; candidate != null && match == null; candidate = candidate.BaseType)
                        match = candidate.Fields.FirstOrDefault(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0
                            && f.BackingData?.FieldOffset == memory.Addend);
                    FieldReference field;
                    TypeAnalysisContext fieldType;
                    var size = 0L;
                    if (match != null && !match.FieldType.HasAnyGenericParameters())
                    {
                        field = new FieldReference(match, root, (int)memory.Addend);
                        fieldType = match.FieldType;
                        size = !fieldType.IsValueType || fieldType is PointerTypeAnalysisContext ? 8
                            : TypeSizes.UnboxedSize(fieldType.IsEnumType ? fieldType.EnumUnderlyingType ?? fieldType : fieldType, 8);
                    }
                    else { field = null!; fieldType = null!; }
                    if (size != width)
                    {
                        // (gap-memory r19) a scalar leaf inside a struct field (FieldPokemonEntity.worldPosition read as its x, y, z
                        // lanes: TairyouHasseiPokeManager.ForceStopObject's objects[i].Pokemon.worldPosition) - the full field path
                        if (NestedFieldAccess.Find(owner, root, memory.Addend, width, method) is not { Parent: not null } nestedLeaf
                            || nestedLeaf.Field.FieldType.HasAnyGenericParameters()
                            || (nestedLeaf.Field.FieldType.IsEnumType ? nestedLeaf.Field.FieldType.EnumUnderlyingType : nestedLeaf.Field.FieldType) is not { } leafStorage
                            || leafStorage.IsValueType && !TypeSizes.IsScalarValueType(leafStorage)) continue;
                        field = nestedLeaf;
                        fieldType = nestedLeaf.Field.FieldType;
                    }
                    instruction.SetOperand(slot, field);
                    if (slot == 0) instruction.NativeWriteSize = 0; else instruction.NativeReadSize = 0;
                    if (slot == 1 && instruction.Operands[0] is LocalVariable { Type: null } loaded && defCounts.GetValueOrDefault(loaded) == 1
                        && !method.ParameterLocals.Contains(loaded) && !fieldType.HasAnyGenericParameters())
                    {
                        loaded.Type = fieldType;
                        if (!fieldType.IsValueType && fieldType is not (SzArrayTypeAnalysisContext or PointerTypeAnalysisContext)) next.Add(loaded);
                    }
                }
            }
            roots = next;
        }
    }

    private sealed record AffineValue(Dictionary<LocalVariable, long> Terms, long Constant);

    // the value of an integer operand at (block, index) as sum(c * root) + k: adds, subtracts of constants, shifts and multiplies by
    // constants, and value-preserving conversions of an int (sign-extension to 64 bits, int -> int, int -> ulong -> int); a local is
    // followed through its definition in the same block before the position, else its only definition; anything else is a root
    private static AffineValue? Affine(Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, IOperand operand, Dictionary<LocalVariable, List<Instruction>> defs,
        Cpp2IL.Core.Graphs.Block block, int position, int depth)
    {
        if (depth > 12) return null;
        if (operand is Immediate imm) return new(new(), imm.Value);
        if (operand is not LocalVariable local) return null;
        Instruction? def = null;
        for (var k = position - 1; k >= 0 && def == null; k--)
            if (ReferenceEquals(block.Instructions[k].Destination, local)) def = block.Instructions[k];
        var defBlock = block;
        if (def == null)
        {
            // not defined earlier in this block: its only definition, if it has exactly one
            if (!defs.TryGetValue(local, out var list) || list.Count != 1) return Root(local);
            def = list[0];
            defBlock = graph.Blocks.First(b => b.Instructions.Contains(def));
        }
        // a typed int made by an add or subtract is a value of its own (a root: n - 2 over a uint length is an int index, not
        // the uint); copies, conversions and constant scalings are looked through
        if (local.Type?.FullName is "System.Int32" or "System.Int64" && def.OpCode is OpCode.Add or OpCode.Subtract) return Root(local);
        var defPosition = defBlock.Instructions.IndexOf(def);
        AffineValue? Sub(IOperand o) => Affine(graph, o, defs, defBlock, defPosition, depth + 1);
        static AffineValue Root(LocalVariable l) => new(new() { [l] = 1 }, 0);
        AffineValue? Scale(AffineValue? v, long f) => v == null ? null : new(v.Terms.ToDictionary(t => t.Key, t => t.Value * f), v.Constant * f);
        AffineValue? Sum(AffineValue? l, AffineValue? r, long sign)
        {
            if (l == null || r == null) return null;
            var terms = new Dictionary<LocalVariable, long>(l.Terms);
            foreach (var (k, v) in r.Terms) terms[k] = terms.GetValueOrDefault(k) + sign * v;
            return new(terms.Where(t => t.Value != 0).ToDictionary(t => t.Key, t => t.Value), l.Constant + sign * r.Constant);
        }
        static bool Integral(TypeAnalysisContext? t) => t?.FullName is "System.Int32" or "System.Int64" or "System.UInt64" or "System.UInt32";
        return def switch
        {
            { OpCode: OpCode.Move, Operands: [_, LocalVariable or Immediate] } => Sub(def.Operands[1]),
            { OpCode: OpCode.Add, Operands: [_, var l, var r] } => Sum(Sub(l), Sub(r), 1),
            { OpCode: OpCode.Subtract, Operands: [_, var l, Immediate r] } => Sum(Sub(l), new(new(), r.Value), -1),
            { OpCode: OpCode.ShiftLeft, Operands: [_, var l, Immediate { Value: >= 0 and < 16 } sh] } => Scale(Sub(l), 1L << (int)sh.Value),
            { OpCode: OpCode.Multiply, Operands: [_, var l, Immediate { Value: > 0 and < 1 << 16 } f] } => Scale(Sub(l), f.Value),
            // sign-extension of an int, int -> int, and the int -> ulong -> int round trip keep the value
            { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext to, TypeAnalysisContext from, LocalVariable source] }
                when Integral(to) && Integral(from) && (from.FullName == to.FullName
                    || to.FullName == "System.Int64" && from.FullName == "System.Int32" && source.Type?.FullName == "System.Int32"
                    || to.FullName == "System.Int32" && source.Type?.FullName == "System.Int32") => Sub(source),
            _ => Root(local),
        };
    }

    // (gap-typetail) the leaf field of exactly [offset, offset + width) inside a struct element, through nested structs: a new
    // `ref element` local as its root (added to the method only when a leaf is found)
    private static (LocalVariable Root, FieldReference Leaf)? NestedLeaf(MethodAnalysisContext method, TypeAnalysisContext element,
        long offset, int width, ref int nextIndex)
    {
        var name = "induction_" + nextIndex;
        var root = new LocalVariable(name, new Register(null, name), new ByRefTypeAnalysisContext(element));
        if (NestedFieldAccess.FindInMemory(element, root, offset, width, method) is not { } leaf) return null;
        var storage = leaf.Field.FieldType.IsEnumType ? leaf.Field.FieldType.EnumUnderlyingType : leaf.Field.FieldType;
        if (storage == null || storage.IsValueType && !TypeSizes.IsScalarValueType(storage)) return null;
        nextIndex++;
        method.Locals.Add(root);
        return (root, leaf);
    }

    // the width of a value returned in X0/W0/S0/D0: a reference is a pointer; a scalar its own size; anything else 0 (unknown)
    // (gap-e2e) P = Q + c / Q - c (one definition, c a constant) in front of the address add Q: the definitions of Q, with c moved
    // into the access's addend (add x8, x8, x23; sub x8, x8, #0x160; ldr x20, [x8]); else the definitions of P as they are
    private static List<Instruction> ConstantStep(List<Instruction> pDefs, Dictionary<LocalVariable, List<Instruction>> defs, ref MemoryOperand memory)
    {
        if (pDefs is [{ OpCode: OpCode.Add or OpCode.Subtract, Operands: [_, LocalVariable q, Immediate { Value: >= -0x100000 and <= 0x100000 } c] } step]
            && defs.TryGetValue(q, out var qDefs) && qDefs is [{ OpCode: OpCode.Add, Operands: [_, LocalVariable, LocalVariable] }])
        {
            memory = new MemoryOperand(q, null, memory.Addend + (step.OpCode == OpCode.Add ? c.Value : -c.Value), 0);
            return qDefs;
        }
        return pDefs;
    }

    private static LocalVariable RootOf(FieldReference field) { while (field.Parent != null) field = field.Parent; return field.Local; }
    // (gap-dispatch) local = conv/copy/shift/multiply chain of an induction, every link defined once in this block before `position`
    // (64-bit identity conversions only, so no truncation hides in the chain), the induction itself not redefined from the chain's
    // first read up to the access: (induction, factor) - the value at the access is exactly factor * induction
    private static (LocalVariable Root, long Factor, Instruction? ReadAt)? ScaledInduction(Cpp2IL.Core.Graphs.Block block, int position,
        LocalVariable local, Dictionary<LocalVariable, (long Start, long Step)> inductions)
    {
        long factor = 1; var current = local; var first = position;
        for (var depth = 0; depth < 6; depth++)
        {
            if (inductions.ContainsKey(current))
            {
                if (factor == 1 || current.Type?.FullName is not ("System.Int64" or "System.UInt64")) return null;
                // stepped between the chain's read and the access (`lsl x12, x10, #3; add x10, x10, #1; ldr x13, [x9, x12]`):
                // the index is computed where the chain reads the counter (ReadAt)
                for (var k = first; k < position; k++)
                    if (ReferenceEquals(block.Instructions[k].Destination, current)) return (current, factor, block.Instructions[first]);
                return (current, factor, null);
            }
            var at = -1;
            for (var k = first - 1; k >= 0 && at < 0; k--)
                if (ReferenceEquals(block.Instructions[k].Destination, current)) at = k;
            if (at < 0) return null;
            // a local the chain reads must not be written again between its definition and the access
            for (var k = at + 1; k < position; k++)
                if (ReferenceEquals(block.Instructions[k].Destination, current)) return null;
            var def = block.Instructions[at];
            switch (def)
            {
                case { OpCode: OpCode.Move, Operands: [_, LocalVariable from] }: current = from; break;
                case { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext to, TypeAnalysisContext fromType, LocalVariable from] }
                    when to.FullName is "System.Int64" or "System.UInt64" && fromType.FullName is "System.Int64" or "System.UInt64"
                        && from.Type?.FullName is "System.Int64" or "System.UInt64":
                    current = from; break;
                case { OpCode: OpCode.ShiftLeft, Operands: [_, LocalVariable from, Immediate { Value: >= 1 and <= 4 } sh] }:
                    factor *= 1L << (int)sh.Value; current = from; break;
                case { OpCode: OpCode.Multiply, Operands: [_, LocalVariable from, Immediate { Value: > 1 and <= 4096 } f] }:
                    factor *= f.Value; current = from; break;
                default: return null;
            }
            first = at;
        }
        return null;
    }

    // (gap-dispatch) `local = via` where via's only definition is `via = local + S` earlier in the same block and local is not written
    // between that add and this copy: the copy steps local by S
    private static long? StepThrough(Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, Instruction copy, LocalVariable via, LocalVariable local,
        Dictionary<LocalVariable, List<Instruction>> defs)
    {
        if (ReferenceEquals(via, local) || !defs.ContainsKey(via)) return null;
        var block = graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(copy));
        if (block == null) return null;
        // (gap-memory r26) via's definition reaching the copy (via may have others: the loop's start, elsewhere): in the copy's block
        // before it, else at the end of its only predecessor (the phi copy on the edge after the step's block), and so on; local not
        // written between that definition and the copy
        var c = block.Instructions.IndexOf(copy);
        for (var hops = 0; hops < 4; hops++)
        {
            var a = block.Instructions.FindLastIndex(System.Math.Max(c - 1, 0), System.Math.Max(c, 0), i => ReferenceEquals(i.Destination, via));
            if (a < 0)
            {
                if (block.Instructions.Take(c).Any(i => ReferenceEquals(i.Destination, local)) || block.Predecessors.Count != 1) return null;
                block = block.Predecessors[0]; c = block.Instructions.Count;
                continue;
            }
            if (block.Instructions[a] is not { OpCode: OpCode.Add, Operands: [_, LocalVariable self, Immediate { Value: > 0 and <= 4096 } by] }
                || !ReferenceEquals(self, local))
                return null;
            for (var k = a + 1; k < c; k++)
                if (ReferenceEquals(block.Instructions[k].Destination, local)) return null;
            return by.Value;
        }
        return null;
    }

    // (gap-memory r26) the value `from` holds at `copy` as k * x (x one local not written in the copy's block before it): through the
    // definitions reaching it in that block (or its only definition), 64-bit to 64-bit conversions, copies, left shifts, constant
    // multiplies and sums of terms of the same x; k when that works out, else null
    private static long? StartMultiple(ISILControlFlowGraph graph, Instruction copy, LocalVariable from, Dictionary<LocalVariable, List<Instruction>> defs)
    {
        var block = graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(copy));
        if (block == null) return null;
        var at = block.Instructions.IndexOf(copy);
        static bool Wide(IOperand t) => t is TypeAnalysisContext { FullName: "System.Int64" or "System.UInt64" };
        (LocalVariable Base, long K)? Term(IOperand operand, int before, int depth)
        {
            if (operand is not LocalVariable l || depth > 10) return null;
            var d = block.Instructions.FindLastIndex(System.Math.Max(before - 1, 0), System.Math.Max(before, 0), i => ReferenceEquals(i.Destination, l));
            var def = d >= 0 ? block.Instructions[d] : defs.TryGetValue(l, out var ds) && ds.Count == 1 ? ds[0] : null;
            var pos = d >= 0 ? d : 0;
            switch (def)
            {
                case { OpCode: OpCode.Move, Operands: [_, LocalVariable source] }: return d >= 0 ? Term(source, pos, depth + 1) : Opaque(l);
                case { OpCode: OpCode.NumericConvert, Operands: [_, var to, var fromType, LocalVariable source] } when Wide(to) && Wide(fromType):
                    return d >= 0 ? Term(source, pos, depth + 1) : Opaque(l);
                case { OpCode: OpCode.ShiftLeft, Operands: [_, LocalVariable source, Immediate { Value: >= 0 and < 32 } n] } when d >= 0:
                    return Term(source, pos, depth + 1) is var (b, k) ? (b, k << (int)n.Value) : null;
                case { OpCode: OpCode.Multiply, Operands: [_, LocalVariable source, Immediate { Value: > 0 and < 1 << 20 } m] } when d >= 0:
                    return Term(source, pos, depth + 1) is var (b2, k2) ? (b2, k2 * m.Value) : null;
                case { OpCode: OpCode.Add, Operands: [_, LocalVariable x, LocalVariable y] } when d >= 0:
                    return Term(x, pos, depth + 1) is var (bx, kx) && Term(y, pos, depth + 1) is var (by, ky) && ReferenceEquals(bx, by) ? (bx, kx + ky) : null;
                default: return Opaque(l);
            }
        }
        (LocalVariable, long)? Opaque(LocalVariable l) => block.Instructions.Take(at).Any(i => ReferenceEquals(i.Destination, l)) ? null : (l, 1);
        return Term(from, at, 0) is var (_, factor) && factor > 1 ? factor : null;
    }

    // (gap-boot r3) a loop-invariant base B = arr + c (one definition, arr an array local defined once) used as [B + X*s + A]:
    // the same address as [arr + X*s + (A + c)], which BiasedIndexAccesses then names (BattleEffectComponentData.ChooseCmdSeq:
    // `add x27, x24, #0x1f` hoisted out of the loop, `ldrb w8, [x27, x22]` = cond[count - 1] - "Unmanaged memory load"; the
    // native code checked count - 1 against cond.Length before the load). The Add is left for dead-code elimination.
    private static void FoldOffsetArrayBases(ISILControlFlowGraph graph)
    {
        Dictionary<LocalVariable, List<Instruction>>? defs = null;
        foreach (var access in graph.Instructions)
        {
            if (access.OpCode is not (OpCode.Move or OpCode.Call or OpCode.CallVoid)) continue;
            for (var slot = 0; slot < access.Operands.Count; slot++)
            {
                if (access.Operands[slot] is not MemoryOperand { Base: LocalVariable based, Index: LocalVariable index } memory
                    || based.Type is SzArrayTypeAnalysisContext || ReferenceEquals(based, index)) continue;
                defs ??= graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
                    .ToDictionary(g => g.Key, g => g.ToList());
                if (defs.GetValueOrDefault(based) is not [{ OpCode: OpCode.Add, Operands: [_, var x, var y] }]) continue;
                var (array, offset) = x is LocalVariable { Type: SzArrayTypeAnalysisContext } ax && y is Immediate iy ? (ax, iy.Value)
                    : y is LocalVariable { Type: SzArrayTypeAnalysisContext } ay && x is Immediate ix ? (ay, ix.Value) : (null, 0);
                if (array == null || offset is < 0 or > 0x10000 || defs.GetValueOrDefault(array) is not [var arrayDef] || array.IsThis) continue;
                // the array's definition and B's in one block (B after it): every path to the access passes both, in that order
                var home = graph.Blocks.First(b => b.Instructions.Contains(arrayDef));
                var baseDef = defs[based][0];
                if (!home.Instructions.Contains(baseDef) || home.Instructions.IndexOf(baseDef) < home.Instructions.IndexOf(arrayDef)
                    || home.Instructions.Contains(access) && home.Instructions.IndexOf(access) < home.Instructions.IndexOf(baseDef)) continue;
                access.SetOperand(slot, new MemoryOperand(array, index, memory.Addend + offset, memory.Scale));
            }
        }
    }

    // (gap-dispatch) [arr + X*size + A] over a scalar or reference element array whose index register X is scaled by exactly the
    // element size but carries the header in its value (`j = i + 4; ldr x0, [arr, j, lsl #3]`, a counter counting down from
    // count - 1 + 4): the address names element X + (A - 0x20)/size whatever X is - an identity of the address arithmetic, and the
    // native read was bounds-checked (ldelem checks again). Reads/writes of exactly the element's width, and reference elements
    // passed straight as call arguments.
    private static int BiasedIndexAccesses(MethodAnalysisContext method, ref int nextIndex)
    {
        var graph = method.ControlFlowGraph!;
        var system = method.AppContext.SystemTypes;
        var count = 0;
        FoldOffsetArrayBases(graph);
        foreach (var block in graph.Blocks)
        foreach (var access in block.Instructions.ToArray())
        {
            var isMove = access.OpCode == OpCode.Move && access.Operands.Count == 2;
            var isCall = access.OpCode is OpCode.Call or OpCode.CallVoid;
            if (!isMove && !isCall) continue;
            for (var slot = isCall ? 1 : 0; slot < access.Operands.Count; slot++)
            {
                if (access.Operands[slot] is not MemoryOperand { Base: LocalVariable { Type: SzArrayTypeAnalysisContext arrayType } array,
                        Index: LocalVariable x } memory)
                    continue;
                var element = arrayType.ElementType;
                var scalar = element.IsEnumType ? element.EnumUnderlyingType : element;
                if (scalar == null) continue;
                // a small struct element as a whole value: passed by value as a call argument (SixAxisSensorHandle, one register)
                // or read whole into a local of exactly that struct type (Vector2Int)
                var smallStruct = element.IsValueType && !element.IsEnumType && !TypeSizes.IsScalarValueType(scalar)
                    && element is not GenericInstanceTypeAnalysisContext && !element.HasAnyGenericParameters()
                    && TypeSizes.UnboxedSize(element, 8) is > 0 and <= 8
                    && (isCall || slot == 1 && access.Operands[0] is LocalVariable { Type: { } destinationType }
                        && TrivialConstructorRecovery.SameType(destinationType, element)
                        // (gap-dispatch r11) or stored whole: a zero of the element's full width (default), or an integer of that
                        // width into the one integral field filling the element (BTL_SICKCONT.raw: clearWazaSickWork)
                        || slot == 0 && access.NativeWriteSize == TypeSizes.UnboxedSize(element, 8)
                        && (access.Operands[1] is Immediate { Value: 0 }
                            // (an integer register not typed yet: an X / W register's local defined by integer arithmetic)
                            || access.Operands[1] is LocalVariable { Type: null, Register.Name: [ 'X' or 'W', ..] } untypedStored
                            && graph.Instructions.Where(d => ReferenceEquals(d.Destination, untypedStored)).ToList() is [{ OpCode: OpCode.And or OpCode.Or
                                or OpCode.Xor or OpCode.Add or OpCode.Subtract or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned, NativeFloatingPointSize: 0 }]
                            || access.Operands[1] is LocalVariable { Type: { } storedType }
                            && (storedType.IsEnumType ? storedType.EnumUnderlyingType ?? storedType : storedType).FullName is "System.Int64" or "System.UInt64" or "System.Int32" or "System.UInt32"
                            && TypeSizes.UnboxedSize(storedType.IsEnumType ? storedType.EnumUnderlyingType ?? storedType : storedType, 8) == access.NativeWriteSize));
                if (element.IsValueType && !TypeSizes.IsScalarValueType(scalar) && !smallStruct) continue;
                if (isCall && element.IsValueType && !smallStruct) continue;
                var size = smallStruct ? TypeSizes.UnboxedSize(element, 8) : element.IsValueType ? TypeSizes.UnboxedSize(scalar, 8) : 8;
                var scale = memory.Scale == 0 ? 1 : memory.Scale;
                var rel = memory.Addend - 0x20;
                if (size <= 0 || rel % size != 0) continue;
                if (isMove)
                {
                    // (a whole small struct copied into a local of its own type may carry no native width after copy coalescing)
                    var width = slot == 0 ? access.NativeWriteSize : access.NativeReadSize;
                    if (width != size && !(smallStruct && width == 0)) continue;
                }
                // the element number: X itself (scale = size), or the value an only definition of X scaled by the size
                // (X = Z << 3 in another block, a byte offset over 8-byte elements) - taken where that chain reads Z
                IOperand root = x; var at = (Block: block, Before: access);
                if (scale == size)
                {
                    if (rel == 0) continue;   // ArrayRecovery's plain arr[X]
                }
                else if (scale == 1 && size > 1 && x.Type?.FullName is "System.Int64" or "System.UInt64"
                         && graph.Instructions.Count(d => ReferenceEquals(d.Destination, x)) == 1
                         && graph.Blocks.FirstOrDefault(b => b.Instructions.Any(d => ReferenceEquals(d.Destination, x))) is { } defBlock
                         && ScaledRoot(defBlock, defBlock.Instructions.FindIndex(d => ReferenceEquals(d.Destination, x)) + 1, x) is var (scaledRoot, factor, readAt)
                         && factor == size)
                { root = scaledRoot; at = (defBlock, readAt); }
                else continue;
                if (root is not LocalVariable rootLocal) continue;
                // (gap-dispatch r11) a scaled index register not typed yet (the induction x28 of IsNoEntrySea's Vector2Int loop, typed
                // Int64 only by the late scalar typing): a 64-bit X register used as an index is a 64-bit integer
                var untypedIndex = rootLocal.Type == null && ReferenceEquals(rootLocal, x) && rootLocal.Register.Name is ['X', ..];
                if (!untypedIndex && rootLocal.Type?.FullName is not ("System.Int32" or "System.Int64" or "System.UInt64")) continue;
                // (gap-dispatch r11) a whole small-struct store of an integer: the element's one leaf of that width at offset 0
                (LocalVariable, FieldReference)? wholeLeaf = null;
                if (smallStruct && isMove && slot == 0 && access.Operands[1] is LocalVariable)
                {
                    var wholeWidth = (int)TypeSizes.UnboxedSize(element, 8);
                    if (NestedLeaf(method, element, 0, wholeWidth, ref nextIndex) is not var (wholeRef, wholeField)
                        || TypeSizes.UnboxedSize(wholeField.Field.FieldType.IsEnumType ? wholeField.Field.FieldType.EnumUnderlyingType ?? wholeField.Field.FieldType : wholeField.Field.FieldType, 8) != wholeWidth)
                        continue;
                    wholeLeaf = (wholeRef, wholeField);
                }
                var prefix = new List<Instruction>();
                var stem = "biased_" + nextIndex + "_";
                var temps = 0;
                LocalVariable Temp(TypeAnalysisContext type) { var n = stem + temps++; var l = new LocalVariable(n, new Register(null, n), type); method.Locals.Add(l); return l; }
                LocalVariable index;
                if (!untypedIndex && rootLocal.Type!.FullName == "System.Int32")
                {
                    index = Temp(system.SystemInt32Type);
                    prefix.Add(new Instruction(nextIndex++, OpCode.Add, index, rootLocal, new Immediate(rel / size)));
                }
                else
                {
                    var wide = Temp(system.SystemInt64Type);
                    prefix.Add(new Instruction(nextIndex++, OpCode.Add, wide, rootLocal, new Immediate(rel / size)));
                    index = Temp(system.SystemInt32Type);
                    prefix.Add(new Instruction(nextIndex++, OpCode.NumericConvert, index, system.SystemInt32Type, system.SystemInt64Type, wide));
                }
                at.Block.Instructions.InsertRange(at.Block.Instructions.IndexOf(at.Before), prefix);
                foreach (var branch in graph.Instructions)
                for (var s = 0; s < branch.Operands.Count; s++)
                    if (ReferenceEquals(branch.Operands[s], at.Before)) branch.SetOperand(s, prefix[0]);
                if (wholeLeaf is var (elementRef, leaf))
                {
                    block.Instructions.Insert(block.Instructions.IndexOf(access),
                        new Instruction(nextIndex++, OpCode.Move, elementRef, new AddressOf(new ArrayAccess(array, index))));
                    access.SetOperand(slot, leaf);
                    access.NativeWriteSize = 0;
                    count++;
                    continue;
                }
                if (smallStruct && isMove && slot == 0 && access.Operands[1] is Immediate { Value: 0 })
                    access.SetOperand(1, new DefaultStructValue(element));
                access.SetOperand(slot, new ArrayAccess(array, index));
                if (isMove) { if (slot == 0) access.NativeWriteSize = 0; else access.NativeReadSize = 0; }
                count++;
            }
        }
        count += AddressedElementAccesses(method, ref nextIndex);
        return count;
    }

    // (gap-dispatch) local = conv/copy/shift/multiply chain of a root, every link the nearest earlier definition in this block and not
    // rewritten before `position` (64-bit identity conversions only): (root, factor, the link that reads the root)
    private static (LocalVariable Root, long Factor, Instruction ReadAt)? ScaledRoot(Cpp2IL.Core.Graphs.Block block, int position, LocalVariable local)
    {
        long factor = 1; var current = local; var first = position; Instruction? readAt = null;
        for (var depth = 0; depth < 6; depth++)
        {
            var at = -1;
            for (var k = first - 1; k >= 0 && at < 0; k--)
                if (ReferenceEquals(block.Instructions[k].Destination, current)) at = k;
            if (at < 0) return readAt != null && factor > 1 ? (current, factor, readAt) : null;
            for (var k = at + 1; k < position; k++)
                if (ReferenceEquals(block.Instructions[k].Destination, current)) return null;
            var def = block.Instructions[at];
            LocalVariable next;
            switch (def)
            {
                case { OpCode: OpCode.Move, Operands: [_, LocalVariable from] }: next = from; break;
                case { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext to, TypeAnalysisContext fromType, LocalVariable from] }
                    when to.FullName is "System.Int64" or "System.UInt64" && fromType.FullName is "System.Int64" or "System.UInt64"
                        && from.Type?.FullName is "System.Int64" or "System.UInt64":
                    next = from; break;
                case { OpCode: OpCode.ShiftLeft, Operands: [_, LocalVariable from, Immediate { Value: >= 1 and <= 4 } sh] }:
                    factor *= 1L << (int)sh.Value; next = from; break;
                case { OpCode: OpCode.Multiply, Operands: [_, LocalVariable from, Immediate { Value: > 1 and <= 4096 } f] }:
                    factor *= f.Value; next = from; break;
                default: return readAt != null && factor > 1 ? (current, factor, readAt) : null;
            }
            readAt = def; current = next; first = at;
        }
        return null;
    }

    // (gap-dispatch) [P + A] with P = arr + (i << log2(size)) (an untyped element-row address, the add defined once in the access's
    // block, the array not rewritten in between): element i + (A - 0x20)/size. A scalar/reference element read or written at its
    // width, or a struct element whose one instance field at that offset has the access's width (BTL_ACTION_PARAM.raw written
    // whole: `add x8, x25, x26, lsl #3; str x9, [x8, #0x20]` in BTL_CLIENT.SubProc_AI_SelectAction) through &arr[i].
    private static int AddressedElementAccesses(MethodAnalysisContext method, ref int nextIndex)
    {
        var graph = method.ControlFlowGraph!;
        var system = method.AppContext.SystemTypes;
        var count = 0;
        var mergedRows = new HashSet<LocalVariable>();
        foreach (var block in graph.Blocks)
        foreach (var access in block.Instructions.ToArray())
        {
            if (access is not { OpCode: OpCode.Move, Operands.Count: 2 }) continue;
            for (var slot = 0; slot < 2; slot++)
            {
                if (access.Operands[slot] is not MemoryOperand { Base: LocalVariable { Type: null } p, Index: null, Scale: 0 } memory) continue;
                var width = slot == 0 ? access.NativeWriteSize : access.NativeReadSize;
                if (width <= 0) continue;
                var pDefinitions = graph.Instructions.Where(d => ReferenceEquals(d.Destination, p)).ToList();
                // (gap-battlelogic) P = Q + c, Q the row address defined once (`ldr x8, [x20, #0x20]!` keeps x20 = &arr[i] + 0x20
                // for later re-reads `ldr x8, [x20]` after calls: BTL_CLIENT.selact_root_sel_main's m_procAction): [Q + c + A]
                long stepped = 0;
                if (pDefinitions is [{ OpCode: OpCode.Add, Operands: [_, LocalVariable { Type: null } q, Immediate { Value: > 0 and < 0x10000 } step] } stepDefinition]
                    && !ReferenceEquals(q, p)
                    && graph.Instructions.Where(d => ReferenceEquals(d.Destination, q)).ToList() is [{ OpCode: OpCode.Add, Operands: [_, LocalVariable, LocalVariable] } row])
                {
                    var stepBlock = graph.Blocks.First(b => b.Instructions.Contains(stepDefinition));
                    var rowBlock = graph.Blocks.First(b => b.Instructions.Contains(row));
                    // the step taken in the row's block after it (Q has no other definition)
                    if (!ReferenceEquals(stepBlock, rowBlock) || rowBlock.Instructions.IndexOf(row) > rowBlock.Instructions.IndexOf(stepDefinition)) continue;
                    pDefinitions = [row];
                    stepped = step.Value;
                }
                // (gap-battlelogic) P defined on several paths, each a row address of an array of one struct element type, accessed in
                // a shared tail (BTL_CLIENT.selact_Fight: `add x8, x21, x22, lsl #3` on two paths, one `str x9, [x8, #0x20]` after
                // them - m_procAction.fight_targetPos = ...): merged (array, index) locals set at each definition, the tail access
                // through &array[index]
                if (pDefinitions.Count >= 2)
                {
                    count += MergedRowAccesses(method, graph, p, pDefinitions, mergedRows, ref nextIndex);
                    continue;
                }
                if (pDefinitions is not [{ OpCode: OpCode.Add, Operands: [_, LocalVariable left, LocalVariable right] } add])
                    continue;
                var addBlock = graph.Blocks.First(b => b.Instructions.Contains(add));
                var addAt = addBlock.Instructions.IndexOf(add);
                var (array, offset) = left.Type is SzArrayTypeAnalysisContext ? (left, right) : right.Type is SzArrayTypeAnalysisContext ? (right, left) : (null, null);
                if (array == null || offset == null || array.Type is not SzArrayTypeAnalysisContext arrayType) continue;
                // the array the address was formed from is the one the access names: no write of it between the add and the access
                // in one block, or (the add elsewhere, P defined once) an array local written at most once
                if (ReferenceEquals(addBlock, block))
                {
                    var position = block.Instructions.IndexOf(access);
                    if (addAt > position) continue;
                    var arrayRewritten = false;
                    for (var k = addAt + 1; k < position; k++)
                        if (ReferenceEquals(block.Instructions[k].Destination, array)) arrayRewritten = true;
                    if (arrayRewritten) continue;
                }
                else if (graph.Instructions.Count(d => ReferenceEquals(d.Destination, array)) > 1) continue;
                var element = arrayType.ElementType;
                var scalar = element.IsEnumType ? element.EnumUnderlyingType : element;
                if (scalar == null) continue;
                long size; FieldAnalysisContext? structField = null;
                var rel = memory.Addend + stepped - 0x20;
                if (!element.IsValueType || TypeSizes.IsScalarValueType(scalar))
                {
                    size = element.IsValueType ? TypeSizes.UnboxedSize(scalar, 8) : 8;
                    if (size <= 0 || width != size || rel < 0 || rel % size != 0) continue;
                    if (slot == 0 && !element.IsValueType) continue;   // reference stores: the covariant-store passes
                }
                else
                {
                    if (element is GenericInstanceTypeAnalysisContext || element.HasAnyGenericParameters()) continue;
                    size = TypeSizes.UnboxedSize(element, 8);
                    if (size <= 0 || rel < 0) continue;
                    var fieldOffset = rel % size;
                    var fields = element.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0).ToList();
                    if (fields.Where(f => f.Offset == fieldOffset).ToList() is not [var only]) continue;
                    var ft = only.FieldType.IsEnumType ? only.FieldType.EnumUnderlyingType : only.FieldType;
                    if (ft == null || !TypeSizes.IsScalarValueType(ft) || TypeSizes.UnboxedSize(ft, 8) != width) continue;
                    structField = only;
                }
                var scaled = ScaledRoot(addBlock, addAt, offset);
                // (gap-battlelogic r2) a byte-sized element: the offset is the index itself, read at the add (RaidBoss.SelectTargetPos's
                // `return posList[k]` over a BtlPokePos[] with k a constant set on each way in: `add x8, x19, x8; ldrb w0, [x8, #0x20]`)
                if (scaled == null && size == 1 && ReferenceEquals(addBlock, block))
                {
                    // (an untyped index set only from small constants is an Int32)
                    if (offset.Type == null && !method.ParameterLocals.Contains(offset)
                        && graph.Instructions.Where(d => ReferenceEquals(d.Destination, offset)).ToList() is { Count: > 0 } offsetDefinitions
                        && offsetDefinitions.All(d => d is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: >= 0 and <= int.MaxValue }] }))
                        offset.Type = system.SystemInt32Type;
                    scaled = (offset, 1, add);
                }
                if (scaled is not var (root, factor, readAt) || factor != size
                    || root.Type?.FullName is not ("System.Int32" or "System.Int64" or "System.UInt64")) continue;
                var stem = "addressed_" + nextIndex + "_"; var temps = 0;
                LocalVariable Temp(TypeAnalysisContext type) { var n = stem + temps++; var l = new LocalVariable(n, new Register(null, n), type); method.Locals.Add(l); return l; }
                var prefix = new List<Instruction>();
                LocalVariable index;
                if (root.Type!.FullName == "System.Int32")
                {
                    index = Temp(system.SystemInt32Type);
                    prefix.Add(new Instruction(nextIndex++, OpCode.Add, index, root, new Immediate(rel / size)));
                }
                else
                {
                    var wide = Temp(system.SystemInt64Type);
                    prefix.Add(new Instruction(nextIndex++, OpCode.Add, wide, root, new Immediate(rel / size)));
                    index = Temp(system.SystemInt32Type);
                    prefix.Add(new Instruction(nextIndex++, OpCode.NumericConvert, index, system.SystemInt32Type, system.SystemInt64Type, wide));
                }
                addBlock.Instructions.InsertRange(addBlock.Instructions.IndexOf(readAt), prefix);
                foreach (var branch in graph.Instructions)
                for (var s = 0; s < branch.Operands.Count; s++)
                    if (ReferenceEquals(branch.Operands[s], readAt)) branch.SetOperand(s, prefix[0]);
                IOperand replacement = new ArrayAccess(array, index);
                if (structField != null)
                {
                    var elementRef = Temp(new ByRefTypeAnalysisContext(element));
                    var take = new Instruction(nextIndex++, OpCode.Move, elementRef, new AddressOf(new ArrayAccess(array, index)));
                    block.Instructions.Insert(block.Instructions.IndexOf(access), take);
                    foreach (var branch in graph.Instructions)
                    for (var s = 0; s < branch.Operands.Count; s++)
                        if (ReferenceEquals(branch.Operands[s], access)) branch.SetOperand(s, take);
                    replacement = new FieldReference(structField, elementRef, (int)structField.Offset);
                }
                access.SetOperand(slot, replacement);
                if (slot == 0) access.NativeWriteSize = 0; else access.NativeReadSize = 0;
                count++;
            }
        }
        return count;
    }

    // (gap-battlelogic) every definition of P is a row address arr_k + (i_k << log2(size)) of an array of ONE struct element type (i_k a
    // 32/64-bit root through ScaledRoot, factor = the element size), and every other mention of P is a Move reading or writing one
    // scalar instance field of an element at its exact width ([P + 0x20 + j*size + field offset]). Each definition also sets
    // merged_row_array = arr_k; merged_row_index = (int)i_k right before it; each access becomes ref e = &merged_row_array[index + j];
    // e.field - ldelema where the native code dereferences (its own bounds checks ran on each path before the sum). P is checked once
    // (the set remembers it); all of its accesses are rewritten together or none.
    private static int MergedRowAccesses(MethodAnalysisContext method, Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, LocalVariable p,
        List<Instruction> definitions, HashSet<LocalVariable> seen, ref int nextIndex)
    {
        if (!seen.Add(p)) return 0;
        var system = method.AppContext.SystemTypes;
        if (method.ParameterLocals.Contains(p)) return 0;
        SzArrayTypeAnalysisContext? arrayType = null;
        var rows = new List<(Instruction Definition, Cpp2IL.Core.Graphs.Block Block, LocalVariable Array, LocalVariable Root)>();
        long size = 0;
        foreach (var definition in definitions)
        {
            if (definition is not { OpCode: OpCode.Add, Operands: [_, LocalVariable left, LocalVariable right] }) return 0;
            var (array, offset) = left.Type is SzArrayTypeAnalysisContext ? (left, right) : right.Type is SzArrayTypeAnalysisContext ? (right, left) : (null, null);
            if (array?.Type is not SzArrayTypeAnalysisContext thisType || offset == null || ReferenceEquals(array, p) || ReferenceEquals(offset, p)) return 0;
            var element = thisType.ElementType;
            if (!element.IsValueType || element.IsEnumType || element is GenericInstanceTypeAnalysisContext || element.HasAnyGenericParameters()
                || TypeSizes.IsScalarValueType(element)) return 0;
            if (arrayType == null) { arrayType = thisType; size = TypeSizes.UnboxedSize(element, 8); if (size <= 0) return 0; }
            else if (!TrivialConstructorRecovery.SameType(arrayType.ElementType, element)) return 0;
            var block = graph.Blocks.First(b => b.Instructions.Contains(definition));
            if (ScaledRoot(block, block.Instructions.IndexOf(definition), offset) is not var (root, factor, _) || factor != size
                || root.Type?.FullName is not ("System.Int32" or "System.Int64" or "System.UInt64")) return 0;
            rows.Add((definition, block, array, root));
        }
        var elementType = arrayType!.ElementType;
        var fields = elementType.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0).ToList();
        // every mention of P: a field access through it
        var accesses = new List<(Instruction Access, int Slot, FieldAnalysisContext Field, long Element)>();
        foreach (var instruction in graph.Instructions)
        {
            if (definitions.Contains(instruction)) continue;
            for (var s = 0; s < instruction.Operands.Count; s++)
            {
                var o = instruction.Operands[s];
                if (!Mentions(o, p)) continue;
                if (instruction is not { OpCode: OpCode.Move, Operands.Count: 2 } || s > 1
                    || o is not MemoryOperand { Base: LocalVariable b, Index: null, Scale: 0 } m || !ReferenceEquals(b, p)) return 0;
                var width = s == 0 ? instruction.NativeWriteSize : instruction.NativeReadSize;
                var rel = m.Addend - 0x20;
                if (width <= 0 || rel < 0) return 0;
                if (fields.Where(f => f.Offset == rel % size).ToList() is not [var only]) return 0;
                var ft = only.FieldType.IsEnumType ? only.FieldType.EnumUnderlyingType : only.FieldType;
                if (ft == null || !TypeSizes.IsScalarValueType(ft) || TypeSizes.UnboxedSize(ft, 8) != width) return 0;
                accesses.Add((instruction, s, only, rel / size));
            }
        }
        if (accesses.Count == 0) return 0;
        var stem = "merged_row_" + nextIndex + "_"; var temps = 0;
        LocalVariable Temp(TypeAnalysisContext type) { var n = stem + temps++; var l = new LocalVariable(n, new Register(null, n), type); method.Locals.Add(l); return l; }
        var mergedArray = Temp(arrayType);
        var mergedIndex = Temp(system.SystemInt32Type);
        foreach (var (definition, block, array, root) in rows)
        {
            var at = block.Instructions.IndexOf(definition);
            var setIndex = root.Type!.FullName == "System.Int32"
                ? new Instruction(nextIndex++, OpCode.Move, mergedIndex, root)
                : new Instruction(nextIndex++, OpCode.NumericConvert, mergedIndex, system.SystemInt32Type, system.SystemInt64Type, root);
            block.Instructions.InsertRange(at, [setIndex, new Instruction(nextIndex++, OpCode.Move, mergedArray, array)]);
            foreach (var branch in graph.Instructions)
            for (var s = 0; s < branch.Operands.Count; s++)
                if (ReferenceEquals(branch.Operands[s], definition)) branch.SetOperand(s, setIndex);
        }
        foreach (var (access, slot, field, k) in accesses)
        {
            var block = graph.Blocks.First(b => b.Instructions.Contains(access));
            var prefix = new List<Instruction>();
            IOperand index = mergedIndex;
            if (k != 0)
            {
                var shifted = Temp(system.SystemInt32Type);
                prefix.Add(new Instruction(nextIndex++, OpCode.Add, shifted, mergedIndex, new Immediate(k)) { NativeArithmeticSize = 4 });
                index = shifted;
            }
            var elementRef = Temp(new ByRefTypeAnalysisContext(elementType));
            prefix.Add(new Instruction(nextIndex++, OpCode.Move, elementRef, new AddressOf(new ArrayAccess(mergedArray, index))));
            block.Instructions.InsertRange(block.Instructions.IndexOf(access), prefix);
            foreach (var branch in graph.Instructions)
            for (var s = 0; s < branch.Operands.Count; s++)
                if (ReferenceEquals(branch.Operands[s], access)) branch.SetOperand(s, prefix[0]);
            access.SetOperand(slot, new FieldReference(field, elementRef, (int)field.Offset));
            if (slot == 0) access.NativeWriteSize = 0; else access.NativeReadSize = 0;
        }
        return accesses.Count;
    }

    private static int ReturnWidth(MethodAnalysisContext method)
    {
        var type = method.ReturnType;
        if (type.FullName == "System.Void" || type is GenericParameterTypeAnalysisContext) return 0;
        if (!type.IsValueType) return 8;
        var scalar = type.IsEnumType ? type.EnumUnderlyingType : type;
        if (scalar == null || !TypeSizes.IsScalarValueType(scalar)) return 0;
        var size = TypeSizes.UnboxedSize(scalar, 8);
        return size is 4 or 8 ? (int)size : 0;
    }

    private static bool Mentions(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        MemoryOperand m => m.Base != null && Mentions(m.Base, local) || m.Index != null && Mentions(m.Index, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Mentions(f.Parent, local),
        AddressOf a => Mentions(a.Target, local),
        ArrayAccess aa => Mentions(aa.Array, local) || Mentions(aa.Index, local),
        _ => false,
    };
}
