using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Il2CppApiFunctions;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (gap-calls r3) `new T[a, b]` compiles to GenArrayNew(arrayClass, lengths) - key function il2cpp_codegen_md_array_new - with
// the lengths in a stack buffer of il2cpp_array_size_t (8 bytes each). With constant dimensions clang copies the buffer from
// read-only data (adrp/add; ldp x9, x8, [x8]; stp x9, x8, [sp, #8]: PoketchAppCalc._buttonMap = new CalcCode[5, 4]). Lifted as a
// call on &stackSlot where the slot is loaded from that constant address. Rewritten to NewArr(result, T[rank], len0, len1, ...)
// - newobj T[,]::.ctor(int32, int32) - when the class is an MD array type, the buffer is that one slot, its source a constant
// address in the NSO's read-only mapped data, and every length a non-negative int32. Anything else stays the marker.
public static class MultiDimensionalArrayRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary is not LibCpp2IL.NintendoSwitch.NsoFile nso) return 0;
        const string name = nameof(BaseKeyFunctionAddresses.il2cpp_codegen_md_array_new);
        var defs = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .Where(g => g.Count() == 1).ToDictionary(g => g.Key, g => g.Single());
        long? Constant(IOperand operand, int depth = 0)
        {
            if (operand is Immediate immediate) return immediate.Value;
            if (depth > 4 || operand is not LocalVariable local || !defs.TryGetValue(local, out var d)) return null;
            return d switch
            {
                { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, var inner] } => Constant(inner, depth + 1),
                { OpCode: OpCode.Add, Operands: [_, var a, var b] } when Constant(a, depth + 1) is { } x && Constant(b, depth + 1) is { } y => x + y,
                _ => null,
            };
        }
        var count = 0;
        foreach (var block in graph.Blocks)
        foreach (var call in block.Instructions)
        {
            if (call is not { OpCode: OpCode.Call, Operands: [StringLiteral { Value: name }, var result, var classOperand, AddressOf { Target: LocalVariable buffer }, ..] }
                || classOperand is not ArrayTypeAnalysisContext { Rank: >= 2 and <= 8 } arrayType
                || !defs.TryGetValue(buffer, out var fill)
                || fill is not { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Index: null } source] }
                || Constant(source.Base is { } b ? b : new Immediate(0)) is not { } baseAddress) continue;
            var address = baseAddress + source.Addend;
            if (address <= 0 || nso.ReadOnlyMappedData((ulong)address, 8 * arrayType.Rank) is not { } bytes) continue;
            var lengths = new List<IOperand>();
            for (var d = 0; d < arrayType.Rank; d++)
            {
                var length = BitConverter.ToInt64(bytes, 8 * d);
                if (length is < 0 or > int.MaxValue) { lengths.Clear(); break; }
                lengths.Add(new Immediate(length));
            }
            if (lengths.Count != arrayType.Rank) continue;
            call.OpCode = OpCode.NewArr;
            call.SetOperands([result, arrayType, ..lengths]);
            if (result is LocalVariable local) local.Type = arrayType;
            count++;
        }
        if (count > 0) DeadCodeEliminator.Run(method);
        return count;
    }
}
