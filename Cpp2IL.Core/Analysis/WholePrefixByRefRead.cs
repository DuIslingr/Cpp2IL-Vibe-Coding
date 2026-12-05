using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-verify r10) A struct read whole through the address of its offset-0 leaf: the field-address fold names `obj + k` by the
// deepest field starting there (GiftListWindow.<ReceiveGift>d__28.MoveNext: x26 = &this.<giftData>5__3.commonData.timestamp, a
// long&), and the 224-byte copy of the whole MysteryGiftData for SetReceiveFlag's by-value argument read through it was a "partial
// managed-byref load" (refused). When the pointer is defined once as &a.b...z and dropping trailing fields that all sit at offset 0
// of their parent reaches a value-type field of exactly the read's width, the read is that field's value; the destination and the
// whole-value copies of it (typed as the leaf, or untyped, defined only so) take the field's type.
public static class WholePrefixByRefRead
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        var definitions = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.ToList());
        var count = 0;
        foreach (var read in graph.Instructions.ToList())
        {
            if (read is not { OpCode: OpCode.Move, Operands: [LocalVariable destination, MemoryOperand { Base: LocalVariable { Type: ByRefTypeAnalysisContext { ElementType: { } leafType } } pointer, Index: null, Scale: 0, Addend: 0 }] }
                || read.NativeReadSize <= 0 || !definitions.TryGetValue(pointer, out var pointerDefinitions) || pointerDefinitions.Count != 1
                || pointerDefinitions[0] is not { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: FieldReference leaf }] }) continue;
            var leafSize = leafType.IsValueType ? TypeSizes.UnboxedSize(leafType, pointerSize) : pointerSize;
            if (leafSize == read.NativeReadSize) continue;
            FieldReference? whole = null;
            for (var at = leaf; at.Parent is { } parent && at.Offset == 0 && at.Field.Offset == 0 ; at = parent)
                if (parent.Field.FieldType is { IsValueType: true, IsEnumType: false } parentType && TypeSizes.UnboxedSize(parentType, pointerSize) == read.NativeReadSize)
                { whole = parent; break; }
            if (whole == null) continue;
            var wholeType = whole.Field.FieldType;
            // the destination and its whole copies: every one defined only by this read or by a copy of a web member
            var web = new List<LocalVariable> { destination };
            var ok = true;
            for (var w = 0; w < web.Count && ok; w++)
                foreach (var copy in graph.Instructions.Where(i => i is { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0, Operands: [LocalVariable, LocalVariable from] } && ReferenceEquals(from, web[w])))
                    if (copy.Operands[0] is LocalVariable to && !web.Contains(to)) web.Add(to);
            foreach (var member in web)
            {
                if (member.Type != null && !TrivialConstructorRecovery.SameType(member.Type, leafType) && !TrivialConstructorRecovery.SameType(member.Type, wholeType)
                    || member.IsThis || member.IsReturn || member.IsReturnBuffer || method.ParameterLocals.Contains(member)
                    || !definitions.TryGetValue(member, out var memberDefinitions)
                    || memberDefinitions.Any(d => !ReferenceEquals(d, read) && !(d is { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0, Operands: [_, LocalVariable source] } && web.Contains(source))))
                { ok = false; break; }
            }
            if (!ok) continue;
            read.SetOperand(1, whole);
            read.NativeReadSize = 0;
            foreach (var member in web) member.Type = wholeType;
            count++;
        }
        return count;
    }
}
