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
                    else group.Bad = true;
                }
            }
            foreach (var ((array, indexLocal, index), group) in groups)
            {
                // only where a raw piece is left (field-by-field copies already through the element are fine as they are)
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
                copy.SetOperands(new ArrayAccess(array, indexLocal != null ? indexLocal : new Immediate(index)), source);
                copy.NativeWriteSize = 0;
                foreach (var piece in group.Pieces.Take(group.Pieces.Count - 1)) { piece.OpCode = OpCode.Nop; piece.SetOperands(); }
                count++;
            }
        }
        if (count > 0) DeadCodeEliminator.Run(graph);
        return count;

        static void Bind(Group group, LocalVariable source)
        {
            if (group.Source == null) group.Source = source;
            else if (!ReferenceEquals(group.Source, source)) group.Bad = true;
        }
    }

    // the element a raw store writes: [arr + 0x20 + k*size + c] (constant k), or [B + 0x20 + c] with B = arr + i*size (one definition
    // each; i an integer local of one definition or a parameter)
    private static (LocalVariable? Array, LocalVariable? IndexLocal, long Index, long Offset, TypeAnalysisContext Element, long Stride) ElementOf(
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
    private static LocalVariable Canonical(LocalVariable index, Dictionary<LocalVariable, Instruction?> definitions)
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
