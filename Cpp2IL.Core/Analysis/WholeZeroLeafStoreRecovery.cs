using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork, gap-memory r10) clang zeroes a struct local with a few wide stores (`str wzr, [sp+0x48]; stp xzr, xzr, [sp+0x38];
// stp xzr, xzr, [sp+0x28]` = AnimatorStateInfo info = default); field recovery split them into one zero per leaf field
// (info.m_Loop = 0; info.m_Length = 0f; ... nine stores). For an engine / BCL struct those leaves are non-public fields of
// another assembly: CoreCLR refuses the method (FieldAccessException). A run of zero stores in one block into the leaves of one
// struct local (nothing else in between reads or writes it) that covers every scalar leaf of its type is `local = default(T)`.
// Only types with a non-public leaf (the public case is valid IL as it is), non-generic layouts, value-type locals.
public static class WholeZeroLeafStoreRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var count = 0;
        foreach (var block in graph.Blocks)
            for (var start = 0; start < block.Instructions.Count; start++)
            {
                if (!ZeroLeafStore(block.Instructions[start], out var root, out _) || root.Type is not { IsValueType: true } type
                    || type.IsEnumType || TypeSizes.IsScalarValueType(type) || type.HasAnyGenericParameters()
                    || type is GenericInstanceTypeAnalysisContext) continue;
                if (Leaves(type, 0, 0) is not { } leaves || leaves.Count == 0 || leaves.All(l => l.Public)) continue;
                var written = new HashSet<(long, long)>();
                var stores = new List<Instruction>();
                for (var k = start; k < block.Instructions.Count; k++)
                {
                    var instruction = block.Instructions[k];
                    if (instruction.OpCode == OpCode.Nop) continue;
                    if (ZeroLeafStore(instruction, out var r, out var leaf) && ReferenceEquals(r, root))
                    {
                        written.Add(leaf);
                        stores.Add(instruction);
                        if (leaves.All(l => written.Contains((l.Offset, l.Size)))) break;
                        continue;
                    }
                    // anything else: must not touch the local
                    if (instruction.Operands.Any(o => Mentions(o, root)) || instruction.IsCall) break;
                }
                if (!leaves.All(l => written.Contains((l.Offset, l.Size)))
                    || written.Any(w => !leaves.Any(l => (l.Offset, l.Size) == w))) continue;
                stores[0].SetOperands(root, new DefaultStructValue(type));
                stores[0].NativeWriteSize = 0;
                foreach (var store in stores.Skip(1)) { store.OpCode = OpCode.Nop; store.SetOperands(); }
                count++;
            }
        return count;
    }

    private readonly record struct Leaf(long Offset, long Size, bool Public);

    // every scalar (or reference) leaf of a value type with its absolute offset; null when the layout is not plain
    private static List<Leaf>? Leaves(TypeAnalysisContext type, long baseOffset, int depth)
    {
        if (depth > 6) return null;
        var result = new List<Leaf>();
        foreach (var field in type.Fields)
        {
            if (field.IsStatic || (field.Attributes & System.Reflection.FieldAttributes.Literal) != 0) continue;
            var fieldType = field.FieldType;
            if (fieldType is GenericParameterTypeAnalysisContext or GenericInstanceTypeAnalysisContext) return null;
            var offset = baseOffset + field.Offset;
            var isPublic = (field.Attributes & System.Reflection.FieldAttributes.FieldAccessMask) == System.Reflection.FieldAttributes.Public;
            if (fieldType.IsValueType && !fieldType.IsEnumType && !TypeSizes.IsScalarValueType(fieldType))
            {
                if (Leaves(fieldType, offset, depth + 1) is not { } inner) return null;
                // a non-public struct field: its leaves cannot be named from outside either
                result.AddRange(isPublic ? inner : inner.Select(l => l with { Public = false }));
                continue;
            }
            var size = fieldType.IsValueType ? TypeSizes.UnboxedSize(fieldType, 8) : 8;
            if (size <= 0) return null;
            result.Add(new Leaf(offset, size, isPublic));
        }
        return result;
    }

    // `root.a.b = 0` (any zero: integer, float, null) into a scalar leaf of a struct local: the root and the leaf's (offset, size)
    private static bool ZeroLeafStore(Instruction instruction, out LocalVariable root, out (long, long) leaf)
    {
        root = null!; leaf = default;
        if (instruction is not { OpCode: OpCode.Move, Operands: [FieldReference field, var value] }) return false;
        if (!(value is Immediate { Value: 0 } || value is FloatLiteral { Value: 0f } f && !float.IsNegative(f.Value)
              || value is DoubleLiteral { Value: 0d } d && !double.IsNegative(d.Value))) return false;
        long offset = 0;
        var link = field;
        while (true)
        {
            if (link.Field.IsStatic) return false;
            offset += link.Field.Offset;
            if (link.Parent == null) break;
            link = link.Parent;
        }
        if (link.Local is not { } local || local.Type is not { IsValueType: true } || local.IsThis) return false;
        var fieldType = field.Field.FieldType;
        if (fieldType.IsValueType && !fieldType.IsEnumType && !TypeSizes.IsScalarValueType(fieldType)) return false;
        root = local;
        leaf = (offset, fieldType.IsValueType ? TypeSizes.UnboxedSize(fieldType, 8) : 8);
        return true;
    }

    private static bool Mentions(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Mentions(f.Parent, local),
        AddressOf a => Mentions(a.Target, local),
        MemoryOperand m => m.Base != null && Mentions(m.Base, local) || m.Index != null && Mentions(m.Index, local),
        ArrayAccess a => Mentions(a.Array, local) || Mentions(a.Index, local),
        _ => false
    };
}
