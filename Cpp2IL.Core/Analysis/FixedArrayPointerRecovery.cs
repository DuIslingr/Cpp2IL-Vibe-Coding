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
        foreach (var instruction in graph.Instructions)
        {
            if (instruction is not { OpCode: OpCode.Add, Operands: [LocalVariable { Type: PointerTypeAnalysisContext pointer } target,
                    LocalVariable { Type: SzArrayTypeAnalysisContext arrayType } array, Immediate { Value: 0x20 }] }) continue;
            var element = arrayType.ElementType;
            var scalar = element.IsEnumType ? element.EnumUnderlyingType : element;
            if (scalar == null || !element.IsValueType || !TypeSizes.IsScalarValueType(scalar)) continue;
            instruction.OpCode = OpCode.Move;
            instruction.SetOperands(target, new PinnedArrayAddress(array, element));
            instruction.NativeArithmeticSize = 0;
            count++;
        }
        return count;
    }
}
