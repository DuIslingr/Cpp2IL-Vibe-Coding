using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) `fixed (byte* p = m_pCoreData)` lifts as P = array + 0x20 into a POINTER-typed local (the element data):
// object + int, which no verifier accepts. Rewritten to the pinned address of array[0] (PinnedArrayAddress; the IL yields
// null for a null or empty array, as the native add is only kept when the surrounding code saw a non-empty array).
public static class FixedArrayPointerRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var count = 0;
        // (BDSP fork) `((CoreDataHeader*)p)->fuseiTamagoFlag`: the pinned address became the receiver of a struct method, so the
        // call typed it as the STRUCT. A local defined as array + 0x20 is an address, never a struct value: it (and every local
        // copy-connected to it whose definitions are copies of the set or a null) is a pointer to that struct.
        foreach (var add in graph.Instructions.ToArray())
        {
            if (add is not { OpCode: OpCode.Add, Operands: [LocalVariable { Type: { IsValueType: true, IsEnumType: false } structType } seed,
                    LocalVariable { Type: SzArrayTypeAnalysisContext }, Immediate { Value: 0x20 }] }
                || TypeSizes.IsScalarValueType(structType) || structType.HasAnyGenericParameters()) continue;
            var set = new System.Collections.Generic.HashSet<LocalVariable> { seed };
            for (var grew = true; grew;)
            {
                grew = false;
                foreach (var copy in graph.Instructions)
                    if (copy is { OpCode: OpCode.Move, Operands: [LocalVariable to, LocalVariable from] }
                        && TrivialConstructorRecovery.SameType(to.Type, structType) && TrivialConstructorRecovery.SameType(from.Type, structType)
                        && (set.Contains(from) || set.Contains(to)) && (set.Add(to) | set.Add(from))) grew = true;
            }
            // every definition of a member: the seed's add, a copy of a member, or a null
            if (!set.All(l => graph.Instructions.Where(i => ReferenceEquals(i.Destination, l)).All(d => ReferenceEquals(d, add)
                    || d is { OpCode: OpCode.Move, Operands: [_, LocalVariable src] } && set.Contains(src)
                    || d is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 }] }))) continue;
            var pointerType = structType.MakePointerType();
            foreach (var l in set) l.Type = pointerType;
        }
        // ... and an UNTYPED array + 0x20 over a scalar-element array is the element data: element* (single definition)
        foreach (var add in graph.Instructions)
            if (add is { OpCode: OpCode.Add, Operands: [LocalVariable { Type: null } untyped, LocalVariable { Type: SzArrayTypeAnalysisContext { ElementType: { IsValueType: true } untypedElement } }, Immediate { Value: 0x20 }] }
                && TypeSizes.IsScalarValueType(untypedElement.IsEnumType ? untypedElement.EnumUnderlyingType ?? untypedElement : untypedElement)
                && graph.Instructions.Count(i => ReferenceEquals(i.Destination, untyped)) == 1)
                untyped.Type = untypedElement.MakePointerType();
        foreach (var instruction in graph.Instructions)
        {
            if (instruction is not { OpCode: OpCode.Add, Operands: [LocalVariable { Type: PointerTypeAnalysisContext pointer } target,
                    LocalVariable { Type: SzArrayTypeAnalysisContext arrayType } array, Immediate { Value: 0x20 }] }) continue;
            var element = arrayType.ElementType;
            var scalar = element.IsEnumType ? element.EnumUnderlyingType : element;
            if (scalar == null || !element.IsValueType || !TypeSizes.IsScalarValueType(scalar)) continue;
            _ = pointer;
            instruction.OpCode = OpCode.Move;
            instruction.SetOperands(target, new PinnedArrayAddress(array, element));
            instruction.NativeArithmeticSize = 0;
            count++;
        }
        return count;
    }
}
