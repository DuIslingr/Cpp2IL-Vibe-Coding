using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-battlelogic r4) A small struct local initialised from one integer constant (clang stores its packed bytes in one go:
// Net.Client.sendServerVersion's `ServerVersionData data = { version = 110 }` as `mov x8, #0x6e00000000` into the local's
// slot): the IL stored an I8 into the value-type local ("stores I8 into a V:ServerVersionData local"). Each leaf takes its own
// bytes of the constant: default(T), then one store per leaf whose bytes are not zero. Only a non-generic struct of at most 8
// bytes whose every leaf is an integer, enum or bool resolvable as one field (a float leaf only when its bytes are zero).
public static class PackedConstantStructLocal
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var count = 0;
        foreach (var block in graph.Blocks)
        foreach (var store in block.Instructions.ToArray())
        {
            if (store is not { OpCode: OpCode.Move, Operands: [LocalVariable { Type: { IsValueType: true, IsEnumType: false } type } local, Immediate { Value: not 0 } constant] }
                || TypeSizes.IsScalarValueType(type) || type is GenericInstanceTypeAnalysisContext || type.HasAnyGenericParameters()
                || TypeSizes.UnboxedSize(type, 8) is not (> 0 and <= 8)
                || ConstantStoreLaneRecovery.LeafRanges(type) is not { Count: > 0 } leaves) continue;
            var pieces = new List<(FieldReference Field, long Value)>();
            var ok = true;
            foreach (var (offset, size) in leaves)
            {
                if (offset + size > 8) { ok = false; break; }
                var bits = (long)(((ulong)constant.Value >> (int)(8 * offset)) & (size >= 8 ? ulong.MaxValue : (1UL << (int)(8 * size)) - 1));
                if (NestedFieldAccess.Find(type, local, offset, (int)size, method) is not { } field) { ok = false; break; }
                var leafType = field.Field.FieldType.IsEnumType ? field.Field.FieldType.EnumUnderlyingType : field.Field.FieldType;
                if (leafType == null || !TypeSizes.IsScalarValueType(leafType)) { ok = false; break; }
                if (leafType.FullName is "System.Single" or "System.Double") { if (bits != 0) { ok = false; break; } continue; }
                if (bits != 0) pieces.Add((field, bits));
            }
            if (!ok) continue;
            var at = block.Instructions.IndexOf(store);
            store.SetOperand(1, new DefaultStructValue(type));
            store.NativeWriteSize = 0;
            var serial = store.Index;
            foreach (var (field, value) in pieces)
                block.Instructions.Insert(++at, new Instruction(serial, OpCode.Move, field, new Immediate(value)) { NativeAddress = store.NativeAddress });
            count++;
        }
        return count;
    }

    // (gap-battlelogic r4) a pointer local given the bits of a 64-bit integer (`(byte*)req.sendBuf` with a ulong sendBuf, read through
    // a ref to it: Net.Client.sendToClientCore - the IL stored the ldobj UInt64 into the byte* local, "stores I8 into a I local"):
    // converted to native unsigned int on the way (conv.u), the same 64 bits
    public static int PointerFromInteger(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var system = method.AppContext.SystemTypes;
        var count = 0;
        foreach (var move in graph.Instructions)
        {
            if (move is not { OpCode: OpCode.Move, Operands: [LocalVariable { Type: PointerTypeAnalysisContext } target, var source] }) continue;
            TypeAnalysisContext? integer = source switch
            {
                MemoryOperand { Base: LocalVariable { Type: ByRefTypeAnalysisContext { ElementType: { FullName: "System.Int64" or "System.UInt64" } e } }, Index: null, Addend: 0 } => e,
                FieldReference { Field.FieldType: { FullName: "System.Int64" or "System.UInt64" } f } => f,
                LocalVariable { Type: { FullName: "System.Int64" or "System.UInt64" } l } => l,
                _ => null,
            };
            if (integer == null) continue;
            move.OpCode = OpCode.NumericConvert;
            move.SetOperands(target, system.SystemUIntPtrType, integer, source);
            count++;
        }
        return count;
    }
}
