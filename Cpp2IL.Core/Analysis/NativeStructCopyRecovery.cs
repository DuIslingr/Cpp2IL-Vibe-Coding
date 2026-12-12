using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) clang lowers a large struct assignment to libc memcpy/memmove(dst, src, n):
//   getter  memcpy(returnBuffer, &obj.field, n)   -> return obj.field
//   setter  memmove(&obj.field, &value, n)        -> obj.field = value
// Lowered only when BOTH sides resolve to typed storage (the struct parameter or hidden
// return buffer, a local, or an exact field address obj+offset) of the SAME value type
// whose complete unboxed size is n. Partial copies and arrays stay "Method not found".
// Addresses come from CPP2IL_NATIVE_IMPORTS (the memcpy/memmove names).
public static class NativeStructCopyRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var copies = CopyAddresses();
        if (copies.Count == 0) return 0;
        var definitions = graph.Instructions.Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!).Where(g => g.Count() == 1)
            .ToDictionary(g => g.Key, g => g.Single());
        var count = 0;
        var partial = new List<(Block Block, Instruction Call)>();
        var retypedCopies = new HashSet<LocalVariable>();
        foreach (var block in graph.Blocks)
        foreach (var call in block.Instructions)
        {
            if (call.OpCode is not (OpCode.Call or OpCode.CallVoid) || call.Operands.Count < 4
                || call.Operands[0] is not Immediate target || !copies.Contains(target.UnsignedValue)) continue;
            var first = call.OpCode == OpCode.Call ? 2 : 1;
            if (call.Operands.Count < first + 3 || call.Operands[first + 2] is not Immediate { Value: > 0 and <= 1 << 20 } size) continue;
            var source = Storage(call.Operands[first + 1], definitions, method, size.Value);
            // (gap-calls r10) an untyped frame slot copied into whole and otherwise only handed to calls as a by-value argument of
            // the source's type (> 16 bytes, AAPCS64 B.4 copy): the caller's copy of that argument - it takes the type
            // (TaskPostEffectCotrol.OnUpdate: memcpy(&copy, &result, 0xB0); SetPfxParam(&copy, true))
            if (source != null && call.Operands[first] is AddressOf { Target: LocalVariable { Type: null } untypedCopy }
                && ByValueCopyOnly(graph, call, untypedCopy, source.Value.Type))
            {
                untypedCopy.Type = source.Value.Type;
                retypedCopies.Add(untypedCopy);
            }
            // (gap-verify r5) an untyped frame slot copied into whole and otherwise only READ, piece by piece, at offsets that are
            // whole leaves of the source's type (RandomGroupWork.Copy: memmove(&tmp, &group[from], 56), then tmp's 8-byte pieces
            // stored into group[to]): it is a local of that type, each piece its field
            else if (source != null && call.Operands[first] is AddressOf { Target: LocalVariable { Type: null } readBuffer }
                && ReadOnlyPieces(graph, call, readBuffer, source.Value.Type, size.Value, method) is { } pieces)
            {
                readBuffer.Type = source.Value.Type;
                foreach (var (reader, field) in pieces) reader.SetOperand(1, field);
            }
            var destination = Storage(call.Operands[first], definitions, method, size.Value);
            if (destination == null || source == null
                || !TrivialConstructorRecovery.SameType(destination.Value.Type, source.Value.Type))
            {
                if (Environment.GetEnvironmentVariable("CPP2IL_TRACE_STRUCTCOPY") == "1")
                    Console.Error.WriteLine($"struct-copy {method.FullName}: {call} dst {destination?.Type?.FullName ?? "-"} src {source?.Type?.FullName ?? "-"}");
                partial.Add((block, call));
                continue;
            }
            LocalVariable? result = call.OpCode == OpCode.Call ? call.Operands[1] as LocalVariable : null;
            if (destination.Value.Operand is LocalVariable { IsReturnBuffer: true })
            {
                // The returned X0 is the buffer itself: return the copied value.
                if (result == null || !TrivialConstructorRecovery.SameType(result.Type, destination.Value.Type)) continue;
                call.OpCode = OpCode.Move;
                call.SetOperands(result, source.Value.Operand);
            }
            else
            {
                // memcpy returns dst; nothing may use that pointer afterwards.
                if (result != null && graph.Instructions.Any(i => !ReferenceEquals(i, call)
                        && i.Operands.Any(o => ReferenceEquals(o, result)))) continue;
                call.OpCode = OpCode.Move;
                call.SetOperands(destination.Value.Operand, source.Value.Operand);
            }
            call.NativeReadSize = 0; call.NativeWriteSize = 0;
            block.CalculateBlockType();
            count++;
        }
        count += Partial(method, graph, definitions, partial);
        // the by-value copies retyped above are passed as values
        if (retypedCopies.Count > 0)
            foreach (var use in graph.Instructions.Where(i => i.IsCall && i.Operands.Any(o => o is AddressOf { Target: LocalVariable l } && retypedCopies.Contains(l))).ToList())
                NativeIndirectValueArgumentRecovery.Rewrite(method, use, CheckedUnboxRecovery.SupportsBinaryAgnostic(method.AppContext));
        if (count > 0) DeadCodeEliminator.Run(method);
        return count;
    }

    // (BDSP fork) A partial struct copy: clang splits `data = obj.f; ...; obj.f = data` into memcpy of a leading run of fields
    // through an untyped stack buffer plus field-wise loads and stores of the rest (PlayReportManager.AddMoney: memcpy(buf,
    // &obj._saveData.playReportData, 0xa8) ... memcpy(&obj2._saveData.playReportData, buf, 0xa8)). Each copy is lowered to one
    // move per scalar leaf field of the TYPED side, the range tiling whole leaves exactly (padding may stay uncopied); an untyped
    // buffer becomes one local per leaf - only when every use of that buffer is such a copy with the very same leaves.
    internal sealed record Leaf(long Offset, int Width, TypeAnalysisContext Type);
    private sealed record Range(LocalVariable? Buffer, Func<Leaf, IOperand>? Access, Leaf[]? Leaves);

    private static int Partial(MethodAnalysisContext method, ISILControlFlowGraph graph, Dictionary<LocalVariable, Instruction> definitions,
        List<(Block Block, Instruction Call)> calls)
    {
        var plans = new List<(Block Block, Instruction Call, Range Destination, Range Source, Leaf[] Leaves)>();
        foreach (var (block, call) in calls)
        {
            var first = call.OpCode == OpCode.Call ? 2 : 1;
            var size = (int)((Immediate)call.Operands[first + 2]).Value;
            if (call.OpCode == OpCode.Call && call.Operands[1] is LocalVariable result
                && graph.Instructions.Any(i => !ReferenceEquals(i, call) && i.Operands.Any(o => ReferenceEquals(o, result)))) continue;
            var destination = TypedRange(call.Operands[first], definitions, method, size);
            var source = TypedRange(call.Operands[first + 1], definitions, method, size);
            if (destination == null || source == null) continue;
            var leaves = destination.Leaves ?? source.Leaves;
            if (leaves == null) continue;   // two untyped buffers
            if (destination.Leaves != null && source.Leaves != null && !SameLeaves(destination.Leaves, source.Leaves)) continue;
            // memmove: overlapping ranges of one object would need an ordered copy
            if (destination.Buffer != null && ReferenceEquals(destination.Buffer, source.Buffer)) continue;
            plans.Add((block, call, destination, source, leaves));
        }
        // every use of an untyped buffer must be a planned copy, all with the same leaves
        var buffers = plans.SelectMany(p => new[] { p.Destination.Buffer, p.Source.Buffer }).OfType<LocalVariable>().Distinct().ToList();
        var rejected = new HashSet<LocalVariable>();
        var zeroings = new List<(Block Block, Instruction Store, LocalVariable Buffer, Leaf[] Leaves)>();
        foreach (var buffer in buffers)
        {
            var mine = plans.Where(p => ReferenceEquals(p.Destination.Buffer, buffer) || ReferenceEquals(p.Source.Buffer, buffer)).ToList();
            var planned = new HashSet<Instruction>(mine.Select(p => p.Call), ReferenceEqualityComparer.Instance);
            // (a zero store into the buffer's leading bytes - clang's initialization of the local before a branch - zeroes the
            // leaves it covers exactly)
            bool Zeroing(Instruction i) => i is { OpCode: OpCode.Move, Operands: [LocalVariable target, Immediate { Value: 0 }], NativeWriteSize: > 0 }
                && ReferenceEquals(target, buffer) && mine[0].Leaves.Where(l => l.Offset < i.NativeWriteSize).All(l => l.Offset + l.Width <= i.NativeWriteSize);
            if (mine.Skip(1).Any(p => !SameLeaves(p.Leaves, mine[0].Leaves))
                || !mine.Any(p => ReferenceEquals(p.Destination.Buffer, buffer))
                || graph.Instructions.Any(i => !planned.Contains(i) && Uses(i, buffer) && !Zeroing(i)))
                rejected.Add(buffer);
            else zeroings.AddRange(graph.Blocks.SelectMany(b => b.Instructions.Where(Zeroing).Select(i => (b, i, buffer, mine[0].Leaves))));
        }
        var leafLocals = new Dictionary<(LocalVariable, long), LocalVariable>();
        LocalVariable LeafLocal(LocalVariable buffer, Leaf leaf)
        {
            if (!leafLocals.TryGetValue((buffer, leaf.Offset), out var local))
            {
                var name = $"{buffer.Name}_leaf{leaf.Offset:X}";
                local = new LocalVariable(name, new Register(null, name), leaf.Type);
                method.Locals.Add(local); leafLocals[(buffer, leaf.Offset)] = local;
            }
            return local;
        }
        IOperand Operand(Range range, Leaf leaf) => range.Buffer != null ? LeafLocal(range.Buffer, leaf) : range.Access!(leaf);
        var count = 0;
        foreach (var (zeroBlock, store, buffer, bufferLeaves) in zeroings)
        {
            var index = zeroBlock.Instructions.IndexOf(store);
            if (index < 0) continue;
            var zeros = bufferLeaves.Where(l => l.Offset < store.NativeWriteSize).Select(l => new Instruction(store.Index, OpCode.Move, LeafLocal(buffer, l),
                l.Type.FullName == "System.Single" ? new FloatLiteral(0) : l.Type.FullName == "System.Double" ? new DoubleLiteral(0) : new Immediate(0))).ToList();
            zeroBlock.Instructions.RemoveAt(index);
            zeroBlock.Instructions.InsertRange(index, zeros);
            count++;
        }
        foreach (var (block, call, destination, source, leaves) in plans)
        {
            if (destination.Buffer is { } d && rejected.Contains(d) || source.Buffer is { } s && rejected.Contains(s)) continue;
            var index = block.Instructions.IndexOf(call);
            if (index < 0) continue;
            var moves = new List<Instruction>();
            var temporaries = new List<(Leaf Leaf, LocalVariable Value)>();
            // read every source leaf first (memmove semantics), then write
            foreach (var leaf in leaves)
            {
                var name = $"copy_leaf_{call.Index}_{leaf.Offset:X}";
                var value = new LocalVariable(name, new Register(null, name), leaf.Type);
                method.Locals.Add(value);
                moves.Add(new Instruction(call.Index, OpCode.Move, value, Operand(source, leaf)));
                temporaries.Add((leaf, value));
            }
            foreach (var (leaf, value) in temporaries)
                moves.Add(new Instruction(call.Index, OpCode.Move, Operand(destination, leaf), value));
            block.Instructions.RemoveAt(index);
            block.Instructions.InsertRange(index, moves);
            block.CalculateBlockType();
            count++;
        }
        return count;
    }

    private static bool Uses(Instruction instruction, LocalVariable local)
        => instruction.Operands.Any(o => ReferenceEquals(o, local) || o is AddressOf { Target: var t } && ReferenceEquals(t, local)
            || o is FieldReference f && ReferenceEquals(f.Local, local) || o is MemoryOperand m && (ReferenceEquals(m.Base, local) || ReferenceEquals(m.Index, local)));

    private static bool SameLeaves(Leaf[] a, Leaf[] b)
        => a.Length == b.Length && a.Zip(b).All(p => p.First.Offset == p.Second.Offset && p.First.Width == p.Second.Width
            && TrivialConstructorRecovery.SameType(p.First.Type, p.Second.Type));

    // the copied range: an untyped stack buffer (its address, nothing known of it), or typed storage whose scalar leaves tile it
    private static Range? TypedRange(IOperand operand, Dictionary<LocalVariable, Instruction> definitions, MethodAnalysisContext method, int size)
    {
        switch (operand)
        {
            case AddressOf { Target: LocalVariable buffer } when buffer.Type == null || buffer.Type is { IsValueType: true } && !buffer.Type.IsEnumType
                && !TypeSizes.IsScalarValueType(buffer.Type) && !buffer.Type.HasAnyGenericParameters():
                if (buffer.Type == null) return new Range(buffer, null, null);
                return Leaves(buffer.Type, buffer, 0, size, method) is { } own
                    ? new Range(null, leaf => NestedFieldAccess.Find(buffer.Type, buffer, leaf.Offset, leaf.Width, method)!, own) : null;
            case LocalVariable pointer when definitions.TryGetValue(pointer, out var address)
                && address is { OpCode: OpCode.Add, Operands: [_, LocalVariable { Type: { } rootType } root, Immediate { Value: >= 0 and <= int.MaxValue } offset] }:
            {
                var owner = rootType is ByRefTypeAnalysisContext { ElementType: { IsValueType: true } element } ? element : rootType;
                if (owner.IsValueType && rootType is not ByRefTypeAnalysisContext) return null;
                var start = offset.Value;
                return Leaves(owner, root, start, size, method) is { } leaves
                    ? new Range(null, leaf => NestedFieldAccess.Find(owner, root, start + leaf.Offset, leaf.Width, method)!, leaves) : null;
            }
            // (gap-memory r21) a struct parameter passed by reference (AAPCS64 > 16 bytes) or a ref/in struct parameter, never
            // reassigned: its own leaves from its start (BattlePlayerEntity.Initialize: memmove(&this.TrainerSimpleParam, param,
            // 0x24) - the first 0x24 bytes of the struct assignment, the rest stored field by field)
            case LocalVariable parameter when method.ParameterLocals.Contains(parameter) && !definitions.ContainsKey(parameter)
                && (parameter.Type is ByRefTypeAnalysisContext { ElementType: { } e } ? e : parameter.Type) is { IsValueType: true, IsEnumType: false } structType
                && !TypeSizes.IsScalarValueType(structType) && !structType.HasAnyGenericParameters():
                return Leaves(structType, parameter, 0, size, method) is { } parameterLeaves
                    ? new Range(null, leaf => NestedFieldAccess.Find(structType, parameter, leaf.Offset, leaf.Width, method)!, parameterLeaves) : null;
            default:
                return null;
        }
    }

    // scalar/reference leaves (offset relative to start) tiling [start, start+size): no leaf may straddle an end of the range;
    // bytes no leaf covers are padding (not copied)
    internal static Leaf[]? Leaves(TypeAnalysisContext owner, LocalVariable root, long start, int size, MethodAnalysisContext method)
    {
        var leaves = new List<Leaf>();
        FieldReference? At(long offset, int width)
            => NestedFieldAccess.Find(owner, root, offset, width, method) is { } f && ChainOffset(f) == offset
                && (TypeSizes.IsScalarValueType(f.Field.FieldType) || f.Field.FieldType.IsEnumType || !f.Field.FieldType.IsValueType)
                && (f.Field.FieldType.IsValueType ? TypeSizes.UnboxedSize(f.Field.FieldType, 8) == width : width == 8) ? f : null;
        for (var p = 0; p < size;)
        {
            var found = false;
            foreach (var width in new[] { 8, 4, 2, 1 })
                if (p + width <= size && At(start + p, width) is { } leaf)
                { leaves.Add(new Leaf(p, width, leaf.Field.FieldType)); p += width; found = true; break; }
            if (found) continue;
            // a byte no leaf starts at: padding, unless a leaf starting before it covers it (or straddles the range's end)
            for (var back = 1; back < 8; back++)
                foreach (var width in new[] { 8, 4, 2 })
                    if (width > back && At(start + p - back, width) != null) return null;
            foreach (var width in new[] { 8, 4, 2 })
                if (p + width > size && At(start + p, width) != null) return null;
            p++;
        }
        return leaves.Count > 0 ? leaves.ToArray() : null;
    }

    private static long ChainOffset(FieldReference access)
    {
        long total = 0;
        for (var link = access; link != null; link = link.Parent) total += link.Offset;
        return total;
    }

    // (gap-verify r5) &arr[c] through a strength-reduced byte offset that runs beside a counter (BattleShadowCastSystem.OnLateUpdate:
    // `for (i = n - 1; i >= 0; i--) _castObjects[i]...` is o = (n - 1) * 40 + 0x20, c = (long)(n - 1); o -= 40, c -= 1 at the loop
    // end; memmove(&tmp, _items + o, 40)). Out of SSA: pointer = arr + o (one Add), o defined by one start k * size + 0x20 and steps
    // o -/+= size, c by one start (long)k / k and steps c -/+= 1 - each o step beside one c step of the same sign in its block, and
    // the start pair in one block, with nothing reading o or c between the two halves of a pair (o == c * size + 0x20 wherever both
    // are read), the pointer computed outside the pairs. Then &arr[c].
    private static ArrayAccess? ParallelCounterElement(MethodAnalysisContext method, LocalVariable pointer, Dictionary<LocalVariable, Instruction> definitions,
        LocalVariable array, TypeAnalysisContext elementType)
    {
        if (method.ControlFlowGraph is not { } graph || !definitions.TryGetValue(pointer, out var pointerDef)
            || pointerDef is not { OpCode: OpCode.Add, Operands: [_, LocalVariable px, LocalVariable py] }) return null;
        var offset = ReferenceEquals(px, array) ? py : ReferenceEquals(py, array) ? px : null;
        if (offset == null) return null;
        var size = elementType is GenericInstanceTypeAnalysisContext ? ClosedGenericValueLayout.TryGet(elementType, 8)?.Size ?? 0 : TypeSizes.UnboxedSize(elementType, 8);
        if (size <= 0) return null;
        var all = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.ToList());
        long? Step(Instruction d, LocalVariable self) => d switch
        {
            { OpCode: OpCode.Add, Operands: [_, LocalVariable s, Immediate { Value: var v }] } when ReferenceEquals(s, self) => v,
            { OpCode: OpCode.Subtract, Operands: [_, LocalVariable s, Immediate { Value: var v }] } when ReferenceEquals(s, self) => -v,
            _ => null,
        };
        if (!all.TryGetValue(offset, out var offsetDefs)) return null;
        var offsetSteps = offsetDefs.Where(d => Step(d, offset) is { } v && (v == size || v == -size)).ToList();
        var offsetStarts = offsetDefs.Except(offsetSteps).ToList();
        if (offsetSteps.Count == 0 || offsetStarts is not [{ OpCode: OpCode.Add, Operands: [_, var sa, var sb] } offsetStart]) return null;
        var (product, bias) = sa is LocalVariable sl && sb is Immediate si ? (sl, si.Value) : sb is LocalVariable sl2 && sa is Immediate si2 ? (sl2, si2.Value) : (null, 0L);
        if (product == null || bias != 0x20 || !all.TryGetValue(product, out var productDefs) || productDefs.Count != 1) return null;
        LocalVariable? k = productDefs[0] switch
        {
            { OpCode: OpCode.Multiply, Operands: [_, LocalVariable a, Immediate { Value: var f }] } when f == size => a,
            { OpCode: OpCode.Multiply, Operands: [_, Immediate { Value: var f }, LocalVariable a] } when f == size => a,
            { OpCode: OpCode.ShiftLeft, Operands: [_, LocalVariable a, Immediate { Value: >= 0 and < 16 } sh] } when 1L << (int)sh.Value == size => a,
            _ => null,
        };
        if (k == null || (k.Type?.IsEnumType == true ? k.Type.EnumUnderlyingType : k.Type)?.FullName is not ("System.Int32" or "System.UInt32" or "System.Int16" or "System.UInt16" or "System.Byte")) return null;
        // the start value of a counter is k itself, or k through integer conversions of single-definition locals
        bool IsK(IOperand o, int depth = 0)
        {
            if (ReferenceEquals(o, k)) return true;
            if (depth > 3 || o is not LocalVariable l || !all.TryGetValue(l, out var ld) || ld.Count != 1) return false;
            return ld[0] switch
            {
                { OpCode: OpCode.Move, Operands: [_, var src] } => IsK(src, depth + 1),
                { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext { FullName: "System.Int32" or "System.Int64" }, _, var src] } => IsK(src, depth + 1),
                _ => false,
            };
        }
        var homes = new Dictionary<Instruction, Graphs.Block>(ReferenceEqualityComparer.Instance);
        foreach (var b in graph.Blocks) foreach (var i in b.Instructions) homes[i] = b;
        bool Reads(Instruction i, LocalVariable l) => i.Operands.Skip(i.Destination != null ? 1 : 0).Any(o => Mentions(o, l));
        // the two halves of a pair in one block, nothing reading either local between them
        bool Paired(Instruction a, Instruction b, LocalVariable c)
        {
            if (!homes.TryGetValue(a, out var ba) || !homes.TryGetValue(b, out var bb) || !ReferenceEquals(ba, bb)) return false;
            var (x, y) = (ba.Instructions.IndexOf(a), ba.Instructions.IndexOf(b));
            for (var at = Math.Min(x, y) + 1; at < Math.Max(x, y); at++)
                if (Reads(ba.Instructions[at], offset) || Reads(ba.Instructions[at], c)) return false;
            return true;
        }
        foreach (var (counter, counterDefs) in all)
        {
            if (ReferenceEquals(counter, offset) || counter.Type?.FullName is not ("System.Int64" or "System.Int32")) continue;
            var counterSteps = counterDefs.Where(d => Step(d, counter) is 1 or -1).ToList();
            var counterStarts = counterDefs.Except(counterSteps).ToList();
            if (counterSteps.Count != offsetSteps.Count || counterStarts is not [{ } counterStart]) continue;
            IOperand? cs = counterStart switch
            {
                { OpCode: OpCode.Move, Operands: [_, var moved] } => moved,
                { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext { FullName: "System.Int64" or "System.Int32" }, _, var converted] } => converted,
                _ => null,
            };
            if (cs == null || !IsK(cs) || !Paired(offsetStart, counterStart, counter)) continue;
            var unpaired = new List<Instruction>(counterSteps);
            var ok = true;
            foreach (var os in offsetSteps)
            {
                var partner = unpaired.FirstOrDefault(cst => Step(cst, counter) * size == Step(os, offset) && Paired(os, cst, counter));
                if (partner == null) { ok = false; break; }
                unpaired.Remove(partner);
            }
            if (!ok) continue;
            // the pointer is computed outside every pair
            if (!homes.TryGetValue(pointerDef, out var pb)) continue;
            var pAt = pb.Instructions.IndexOf(pointerDef);
            bool Inside(Instruction a, Instruction b) => homes[a] == pb && homes[b] == pb
                && Math.Min(pb.Instructions.IndexOf(a), pb.Instructions.IndexOf(b)) < pAt && pAt < Math.Max(pb.Instructions.IndexOf(a), pb.Instructions.IndexOf(b));
            if (Inside(offsetStart, counterStart) || offsetSteps.Any(os => counterSteps.Any(cst => Inside(os, cst)))) continue;
            return new ArrayAccess(array, counter);
        }
        return null;
    }

    // (gap-verify r5) every use of `local` but the copy `call`: a plain load [local + k] of w bytes that is exactly a scalar /
    // reference leaf of `type` at k inside the copied size; null when any use is something else (or there is none)
    private static List<(Instruction Reader, FieldReference Field)>? ReadOnlyPieces(ISILControlFlowGraph graph, Instruction call, LocalVariable local,
        TypeAnalysisContext type, long size, MethodAnalysisContext method)
    {
        if (type is not { IsValueType: true } || type.IsEnumType || TypeSizes.IsScalarValueType(type) || type.HasAnyGenericParameters()) return null;
        var pieces = new List<(Instruction, FieldReference)>();
        foreach (var instruction in graph.Instructions)
        {
            if (ReferenceEquals(instruction, call) || !instruction.Operands.Any(o => Mentions(o, local))) continue;
            if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable target, MemoryOperand { Base: LocalVariable b, Index: null } m], NativeReadSize: 1 or 2 or 4 or 8 }
                || !ReferenceEquals(b, local) || Mentions(target, local) || m.Addend < 0 || m.Addend + instruction.NativeReadSize > size
                || NestedFieldAccess.Find(type, local, m.Addend, instruction.NativeReadSize, method) is not { } field
                || ChainOffset(field) != m.Addend
                || !(TypeSizes.IsScalarValueType(field.Field.FieldType) || field.Field.FieldType.IsEnumType || !field.Field.FieldType.IsValueType)
                || (field.Field.FieldType.IsValueType ? TypeSizes.UnboxedSize(field.Field.FieldType, 8) != instruction.NativeReadSize : instruction.NativeReadSize != 8))
                return null;
            pieces.Add((instruction, field));
        }
        return pieces.Count > 0 ? pieces : null;
    }

    // (gap-calls r10) every use of `local` but the copy `call` itself: an address handed to a call as a by-value parameter of `type`
    private static bool ByValueCopyOnly(ISILControlFlowGraph graph, Instruction call, LocalVariable local, TypeAnalysisContext type)
    {
        if (!NativeIndirectValueArgumentRecovery.IsIndirectAggregate(type)) return false;
        var used = false;
        foreach (var instruction in graph.Instructions)
        {
            if (ReferenceEquals(instruction, call)) continue;
            for (var k = 0; k < instruction.Operands.Count; k++)
            {
                var operand = instruction.Operands[k];
                if (!Mentions(operand, local)) continue;
                if (!instruction.IsCall || operand is not AddressOf { Target: LocalVariable passed } || !ReferenceEquals(passed, local)
                    || instruction.Operands[0] is not MethodAnalysisContext target) return false;
                var ordinal = k - (instruction.OpCode == OpCode.Call ? 2 : 1) - (target.IsStatic ? 0 : 1);
                if (ordinal < 0 || ordinal >= target.Parameters.Count
                    || !TrivialConstructorRecovery.SameType(target.Parameters[ordinal].ParameterType, type)) return false;
                used = true;
            }
        }
        return used;
    }

    private static bool Mentions(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        AddressOf a => Mentions(a.Target, local),
        MemoryOperand m => m.Base is { } b && Mentions(b, local) || m.Index is { } x && Mentions(x, local),
        FieldReference f => ReferenceEquals(f.Local, local),
        _ => false,
    };

    private static (IOperand Operand, TypeAnalysisContext Type)? Storage(IOperand operand,
        Dictionary<LocalVariable, Instruction> definitions, MethodAnalysisContext method, long size)
    {
        // the struct arrays the address is built from (through adds, multiplies, shifts and copies), each tried as the element's array
        (IOperand, TypeAnalysisContext)? ElementAccess(LocalVariable pointer)
        {
            var arrays = new HashSet<LocalVariable>();
            var seen = new HashSet<LocalVariable>();
            var work = new Stack<(LocalVariable, int)>();
            work.Push((pointer, 0));
            while (work.Count > 0)
            {
                var (local, depth) = work.Pop();
                if (!seen.Add(local) || depth > 8) continue;
                if (local.Type is SzArrayTypeAnalysisContext { ElementType: { } arrayElement } && Fits(arrayElement)) { arrays.Add(local); continue; }
                if (!definitions.TryGetValue(local, out var d) || d.OpCode is not (OpCode.Add or OpCode.Multiply or OpCode.ShiftLeft or OpCode.Move)) continue;
                foreach (var o in d.Operands.Skip(1).OfType<LocalVariable>()) work.Push((o, depth + 1));
            }
            if (arrays.Count != 1) return null;
            var nullable = definitions.ToDictionary(p => p.Key, p => (Instruction?)p.Value);
            var elementType = ((SzArrayTypeAnalysisContext)arrays.First().Type!).ElementType;
            if (ArrayRecovery.MatchFullStructPointer(pointer, elementType, 8, nullable) is { } access) return (access, elementType);
            if (ParallelCounterElement(method, pointer, definitions, arrays.First(), elementType) is { } counted) return (counted, elementType);
            // arr + 0x20 + i * n in any order of the two adds, the product i * n of a 32-bit index (smaddl / madd: the array's bounds
            // check before it keeps i * n inside the array, so no wrap); MatchFullStructPointer keeps 32-bit products atomic
            var array = arrays.First();
            long constant = 0; LocalVariable? product = null; var sawArray = false;
            var pending = new Stack<IOperand>(); pending.Push(pointer);
            for (var steps = 0; pending.Count > 0 && steps < 8; steps++)
            {
                var term = pending.Pop();
                if (term is Immediate k) { constant += k.Value; continue; }
                if (term is not LocalVariable t) return null;
                if (ReferenceEquals(t, array)) { if (sawArray) return null; sawArray = true; continue; }
                if (!definitions.TryGetValue(t, out var td)) return null;
                if (td is { OpCode: OpCode.Add, Operands: [_, var l, var r] }) { pending.Push(l); pending.Push(r); continue; }
                if (td.OpCode is OpCode.Multiply or OpCode.ShiftLeft && product == null) { product = t; continue; }
                return null;
            }
            if (!sawArray || pending.Count > 0 || product == null || constant != 0x20 || !definitions.TryGetValue(product, out var pd)) return null;
            var elementSize = elementType is GenericInstanceTypeAnalysisContext ? ClosedGenericValueLayout.TryGet(elementType, 8)?.Size ?? 0 : TypeSizes.UnboxedSize(elementType, 8);
            IOperand? index = pd switch
            {
                { OpCode: OpCode.Multiply, Operands: [_, var a, Immediate { Value: var f }] } when f == elementSize => a,
                { OpCode: OpCode.Multiply, Operands: [_, Immediate { Value: var f }, var a] } when f == elementSize => a,
                { OpCode: OpCode.ShiftLeft, Operands: [_, var a, Immediate { Value: >= 0 and < 16 } sh] } when 1L << (int)sh.Value == elementSize => a,
                _ => null,
            };
            // the index a 32-bit integer (an enum of one too), or its sign / zero extension
            if (index is LocalVariable wide && wide.Type?.FullName is "System.Int64" or "System.UInt64" && definitions.TryGetValue(wide, out var widening)
                && widening is { OpCode: OpCode.NumericConvert, Operands: [_, _, _, LocalVariable narrow] }) index = narrow;
            if (index is not LocalVariable { Type: { } indexType } || (indexType.IsEnumType ? indexType.EnumUnderlyingType : indexType)?.FullName
                    is not ("System.Int32" or "System.UInt32" or "System.Int16" or "System.UInt16" or "System.Byte" or "System.SByte")) return null;
            return (new ArrayAccess(array, index), elementType);
        }

        bool Fits(TypeAnalysisContext? type) => type is { IsValueType: true } && !type.IsEnumType
            && !TypeSizes.IsScalarValueType(type) && !type.HasAnyGenericParameters()
            && (type is GenericInstanceTypeAnalysisContext
                ? ClosedGenericValueLayout.TryGet(type, 8)?.Size : TypeSizes.UnboxedSize(type, 8)) == size;
        // (gap-verify r5) &arr[i] of a struct array: arr + 0x20 + i * n with n the element's size (an inlined List<T>.this[i] /
        // array element assignment of a large struct: memmove(&tmp, &_items[i], 40), RandomGroupWork.Copy's group[to] = group[from])
        if (operand is LocalVariable elementPointer && definitions.ContainsKey(elementPointer) && ElementAccess(elementPointer) is { } arrayElementStorage)
            return arrayElementStorage;
        switch (operand)
        {
            case AddressOf { Target: LocalVariable local } when Fits(local.Type):
                return (local, local.Type!);
            case AddressOf { Target: FieldReference field } when Fits(field.Field.FieldType):
                return (field, field.Field.FieldType);
            case LocalVariable { IsReturnBuffer: true } buffer when Fits(buffer.Type):
                return (buffer, buffer.Type!);
            // A struct parameter passed by reference (AAPCS64 > 16 bytes): the local IS its storage.
            case LocalVariable parameter when method.ParameterLocals.Contains(parameter) && Fits(parameter.Type)
                && !definitions.ContainsKey(parameter):
                return (parameter, parameter.Type!);
            // (gap-misc r2) a `ref`/`in`/`out` struct parameter the method never reassigns, or a managed pointer defined once
            // (&arr[i] from InductionArrayAccessRecovery): the struct it points at (BattlePostProcessFilter.UpdatePfxParam(in
            // PfxParam param): memmove(&this._pfxParam, param, 0xb0))
            case LocalVariable reference when !reference.IsThis
                && reference.Type is ByRefTypeAnalysisContext { ElementType: var referent } && Fits(referent)
                && (method.ParameterLocals.Contains(reference) ? !method.ControlFlowGraph!.Instructions.Any(i => ReferenceEquals(i.Destination, reference))
                    : definitions.ContainsKey(reference))
                && !method.ControlFlowGraph!.Instructions.Any(i => i.Operands.Any(o => o is AddressOf { Target: var t } && ReferenceEquals(t, reference))):
                return (new MemoryOperand(reference), referent);
            // (gap-misc r2) a register every definition of which is the address of one struct local (PostEffects..ctor: `mov x22,
            // sp` on both arms of the Nullable test, then memcpy(&this._pfxParam, x22, 0xb0))
            case LocalVariable alias when !method.ParameterLocals.Contains(alias) && alias.Type == null
                && method.ControlFlowGraph!.Instructions.Where(i => ReferenceEquals(i.Destination, alias)).ToList() is { Count: > 0 } aliasDefs
                && aliasDefs.All(d => d is { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: LocalVariable }] })
                && aliasDefs.Select(d => ((AddressOf)d.Operands[1]).Target).Distinct().Count() == 1
                && ((AddressOf)aliasDefs[0].Operands[1]).Target is LocalVariable aliased && Fits(aliased.Type):
                return (aliased, aliased.Type!);
            // (gap-calls r12) or through untyped single-definition addresses that are constant adds themselves (X22 = this + 0x40;
            // X22' = X22 + 8: &this._cameraData), summed
            case LocalVariable chained when definitions.TryGetValue(chained, out var chainedAddress)
                && chainedAddress is { OpCode: OpCode.Add, Operands: [_, LocalVariable { Type: null } link, Immediate { Value: >= 0 and <= int.MaxValue } linkOffset] }:
            {
                var total = linkOffset.Value;
                for (var hops = 0; hops < 4 && link.Type == null && !method.ParameterLocals.Contains(link) && definitions.TryGetValue(link, out var inner)
                        && inner is { OpCode: OpCode.Add, Operands: [_, LocalVariable innerRoot, Immediate { Value: >= 0 and <= int.MaxValue } innerOffset] }; hops++)
                { total += innerOffset.Value; link = innerRoot; }
                if (link.Type is not { IsValueType: false } linkType || linkType is ByRefTypeAnalysisContext or PointerTypeAnalysisContext || total > int.MaxValue
                    || NestedFieldAccess.Find(linkType, link, total, (int)size, method) is not { } linkedField || !Fits(linkedField.Field.FieldType)) return null;
                return (linkedField, linkedField.Field.FieldType);
            }
            case LocalVariable pointer when definitions.TryGetValue(pointer, out var address)
                && address is { OpCode: OpCode.Add, Operands: [_, LocalVariable { Type: { } rootType } root, Immediate { Value: >= 0 and <= int.MaxValue } offset] }:
            {
                var owner = rootType is ByRefTypeAnalysisContext { ElementType: { IsValueType: true } element } ? element : rootType;
                if (owner.IsValueType && rootType is not ByRefTypeAnalysisContext) return null;
                if (NestedFieldAccess.Find(owner, root, offset.Value, (int)size, method) is not { } field
                    || !Fits(field.Field.FieldType)) return null;
                return (field, field.Field.FieldType);
            }
            default:
                return null;
        }
    }

    private static HashSet<ulong>? _copies;
    // (gen-mem) read from the profile's imports: read again for the next run (which may be another game)
    internal static void ResetRunState() => _copies = null;
    internal static HashSet<ulong> CopyAddresses()
    {
        if (_copies is { } copies) return copies;
        var set = new HashSet<ulong>();
        try
        {
            var path = Cpp2IL.Core.Api.GeneratorProfile.NativeImports;
            if (!string.IsNullOrEmpty(path) && System.IO.File.Exists(path))
                foreach (var line in System.IO.File.ReadLines(path))
                {
                    var parts = line.Split('\t');
                    if (parts.Length >= 2 && parts[1].Trim() is "memcpy" or "memmove"
                        && ulong.TryParse(parts[0].Trim().Replace("0x", ""), System.Globalization.NumberStyles.HexNumber, null, out var address))
                        set.Add(address);
                }
        }
        catch (Exception) { set.Clear(); }
        return _copies = set;
    }
}
