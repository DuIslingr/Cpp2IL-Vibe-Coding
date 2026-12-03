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
            var groups = new Dictionary<(LocalVariable Array, long Index), Group>();
            // element address locals defined in this block: E = &arr[k]
            var elementAddresses = new Dictionary<LocalVariable, (LocalVariable Array, long Index)>();
            foreach (var instruction in block.Instructions)
            {
                if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable e, AddressOf { Target: ArrayAccess { Array: var a, Index: Immediate k } }] }
                    && definitions.GetValueOrDefault(e) != null)
                    elementAddresses[e] = (a, k.Value);
                if (instruction.OpCode != OpCode.Move || instruction.Operands.Count != 2) continue;
                // a raw store into a constant element of a struct array
                if (instruction.Operands[0] is MemoryOperand { Base: LocalVariable { Type: SzArrayTypeAnalysisContext { ElementType: var element } } array, Index: null } memory
                    && element is { IsValueType: true, IsEnumType: false } && !TypeSizes.IsScalarValueType(element) && !element.HasAnyGenericParameters()
                    && element is not GenericInstanceTypeAnalysisContext
                    && TypeSizes.UnboxedSize(element, 8) is var stride and > 0 && memory.Addend >= 0x20
                    && instruction.NativeWriteSize > 0)
                {
                    var index = (memory.Addend - 0x20) / stride;
                    var offset = (memory.Addend - 0x20) % stride;
                    var width = instruction.NativeWriteSize;
                    if (!groups.TryGetValue((array, index), out var group)) groups[(array, index)] = group = new Group();
                    group.Pieces.Add(instruction);
                    switch (instruction.Operands[1])
                    {
                        // the first bytes of the whole value
                        case LocalVariable { Type: { } t } whole when offset == 0 && TrivialConstructorRecovery.SameType(t, element) && width <= stride:
                            Bind(group, whole);
                            group.Bytes.Add((0, width));
                            break;
                        // S.f at its own offset, exactly its width
                        // (a wider native copy from there: the field and the padding after it - str x9 of the slot at sealCnt)
                        case FieldReference { Parent: null, Local: { } s } f when !f.Field.IsStatic && f.Field.Offset == offset
                                && TrivialConstructorRecovery.SameType(s.Type!, element) && FieldWidth(f.Field) <= width && offset + width <= stride:
                            Bind(group, s);
                            group.Fields.Add(f.Field);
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
                    if (value is FieldReference { Parent: null, Local: { } s } f && ReferenceEquals(f.Field, stored.Field))
                    {
                        Bind(group, s);
                        group.Fields.Add(f.Field);
                    }
                    else group.Bad = true;
                }
            }
            foreach (var ((array, index), group) in groups)
            {
                // only where a raw piece is left (field-by-field copies already through the element are fine as they are)
                if (group.Bad || group.Source is not { } source || group.Pieces.Count < 2
                    || !group.Pieces.Any(p => p.Operands[0] is MemoryOperand)) continue;
                var element = ((SzArrayTypeAnalysisContext)array.Type!).ElementType;
                var fields = element.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0).ToList();
                if (fields.Count == 0 || fields.Any(f => !group.Fields.Contains(f)
                        && !group.Bytes.Any(r => r.Start <= f.Offset && f.Offset + FieldWidth(f) <= r.End))) continue;
                // between the first and the last piece: no call, nothing else that names the array or S, no other write to S
                var first = block.Instructions.IndexOf(group.Pieces[0]);
                var last = block.Instructions.IndexOf(group.Pieces[^1]);
                if (first < 0 || last < 0) continue;
                // a field value read from S beforehand: in this block, and S unchanged from that read on
                if (group.Reads.Select(r => block.Instructions.IndexOf(r)).ToList() is var reads && reads.Any(r => r < 0)) continue;
                first = reads.Append(first).Min();
                var addresses = elementAddresses.Where(p => p.Value == (array, index)).Select(p => p.Key).ToList();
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
                var copy = group.Pieces[^1];
                copy.SetOperands(new ArrayAccess(array, new Immediate(index)), source);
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
