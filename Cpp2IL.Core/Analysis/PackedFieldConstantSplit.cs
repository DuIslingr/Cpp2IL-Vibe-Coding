using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) Field initializers of adjacent scalars are stored as ONE native integer
// constant (mov x8,#0x41F0000040900000; stur x8,[x0,#0x84] = BaseFov 4.5f, BaseDistance
// 30f); a float field stored from integer bits (mov w8,#0x3F800000) is 1f. Once the
// store resolved to its first field it read `BaseFov = 4.75E+18f`. Split the immediate
// into the exact consecutive metadata lanes (each a non-nested scalar field of the same
// owner, together exactly the native width, no padding), reinterpreting each lane's
// bits as that field's type. Anything else is left unchanged.
public static class PackedFieldConstantSplit
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var count = 0;
        foreach (var block in graph.Blocks)
        for (var index = 0; index < block.Instructions.Count; index++)
        {
            var store = block.Instructions[index];
            if (store is not { OpCode: OpCode.Move, Operands: [var target, Immediate bits] } || store.NativeWriteSize is not (4 or 8)) continue;
            LocalVariable root; TypeAnalysisContext owner; long baseOffset;
            FieldReference? container = null;
            // (BDSP) a whole-width constant into a STRUCT-typed field (buf->header = 0x0033000000000000): its lanes, under it
            if (target is FieldReference { Parent: null } whole && !whole.Field.IsStatic
                && whole.Field.FieldType is { IsValueType: true, IsEnumType: false } structType && Size(structType) == 0
                && !structType.HasAnyGenericParameters() && structType is not GenericInstanceTypeAnalysisContext
                && TypeSizes.UnboxedSize(structType, 8) == store.NativeWriteSize)
            {
                root = whole.Local; owner = structType; baseOffset = 0; container = whole;
            }
            else if (target is FieldReference { Parent: null } first && !first.Field.IsStatic && first.Local.Type is { } firstOwner)
            {
                var firstSize = Size(first.Field.FieldType);
                if (firstSize == store.NativeWriteSize && !IsFloat(first.Field.FieldType)) continue;  // an ordinary store
                root = first.Local; owner = firstOwner; baseOffset = first.Offset;
            }
            // (an unresolved [obj+off] store spanning two fields of an inline struct: _mvParam.a, _mvParam.b)
            else if (target is MemoryOperand { Base: LocalVariable { Type: { } baseType } memoryBase, Index: null, Addend: >= 0 } memory)
            {
                owner = baseType is ByRefTypeAnalysisContext { ElementType: { IsValueType: true } element } ? element : baseType;
                if (owner.IsValueType && baseType is not ByRefTypeAnalysisContext) continue;
                root = memoryBase; baseOffset = memory.Addend;
            }
            else continue;
            var lanes = new List<(FieldReference Field, int Offset, int Size)>();
            var at = 0;
            while (at < store.NativeWriteSize)
            {
                FieldReference? lane = null;
                foreach (var width in new[] { 8, 4, 2, 1 })
                {
                    if (at + width > store.NativeWriteSize) continue;
                    var found = NestedFieldAccess.Find(owner, root, baseOffset + at, width, method);
                    if (found != null && container != null)
                    {
                        var top = found; while (top.Parent != null) top = top.Parent;
                        top.Parent = container;
                        // the chain now starts at the container: its offsets add the container's own
                        if (ChainOffset(found) - container.Offset != at || Size(found.Field.FieldType) != width) found = null;
                        if (found != null) { lane = found; break; }
                        continue;
                    }
                    if (found != null && ChainOffset(found) == baseOffset + at && Size(found.Field.FieldType) == width)
                    { lane = found; break; }
                }
                if (lane == null) { lanes.Clear(); break; }
                var size = Size(lane.Field.FieldType);
                lanes.Add((lane, at, size));
                at += size;
            }
            if (lanes.Count == 0 || at != store.NativeWriteSize) continue;
            var raw = unchecked((ulong)bits.Value);
            var replacements = new List<Instruction>();
            foreach (var (lane, offset, size) in lanes)
            {
                var laneBits = size == 8 ? raw : (raw >> (offset * 8)) & ((1UL << (size * 8)) - 1);
                if (Literal(lane.Field.FieldType, laneBits, size) is not { } value) { replacements.Clear(); break; }
                var copy = new Instruction(store.Index, OpCode.Move, lane, value) { NativeWriteSize = size };
                replacements.Add(copy);
            }
            if (replacements.Count == 0) continue;
            block.Instructions.RemoveAt(index);
            block.Instructions.InsertRange(index, replacements);
            index += replacements.Count - 1;
            count++;
        }
        return count;
    }

    private static long ChainOffset(FieldReference access)
    {
        long total = 0;
        for (var link = access; link != null; link = link.Parent) total += link.Offset;
        return total;
    }

    private static int Size(TypeAnalysisContext type)
    {
        // (gap-calls r6) an enum whose underlying type is not known (CameraFilePlayable's generic one) is no scalar lane: crashed here
        if (type.IsEnumType)
        {
            if (type.EnumUnderlyingType is not { } underlying) return 0;
            type = underlying;
        }
        return type.FullName switch
        {
            "System.Boolean" or "System.Byte" or "System.SByte" => 1,
            "System.Char" or "System.Int16" or "System.UInt16" => 2,
            "System.Int32" or "System.UInt32" or "System.Single" => 4,
            "System.Int64" or "System.UInt64" or "System.Double" => 8,
            _ => 0,
        };
    }

    private static bool IsFloat(TypeAnalysisContext type) => type.FullName is "System.Single" or "System.Double";

    private static IOperand? Literal(TypeAnalysisContext type, ulong bits, int size)
    {
        if (type.FullName == "System.Single")
        {
            var value = BitConverter.Int32BitsToSingle(unchecked((int)(uint)bits));
            return float.IsNaN(value) ? null : new FloatLiteral(value);   // never a NaN payload
        }
        if (type.FullName == "System.Double")
        {
            var value = BitConverter.Int64BitsToDouble(unchecked((long)bits));
            return double.IsNaN(value) ? null : new DoubleLiteral(value);
        }
        if (type.FullName == "System.Boolean" && bits > 1) return null;
        // integral / enum: sign-extend signed lanes so the IL constant is the managed value
        var underlying = type.IsEnumType ? type.EnumUnderlyingType! : type;
        long value64 = underlying.FullName switch
        {
            "System.SByte" => unchecked((sbyte)bits),
            "System.Int16" => unchecked((short)bits),
            "System.Int32" => unchecked((int)bits),
            _ => unchecked((long)bits),
        };
        return new Immediate(value64);
    }
}
