using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (gap-misc r2, F16) A register local typed by one narrow use (a byte argument: GetMemberDataConst((byte)i)) but assigned a full
// 32-bit value by a plain register copy - another local typed Int32/UInt32 (`add w20, w20, #1` merged back into the loop
// variable) or a constant outside the narrow range (`mov w23, #-1`) - holds the whole W register natively: nothing truncates a
// register on a copy (a narrowing is its own and / uxtb / NumericConvert). The narrow IL local truncated on every store:
// POKECON.FindPokemon returned 255 for "not found" where the native code returns -1. Such a local becomes Int32; its narrow
// uses convert at the use (conv.u1 for a byte argument) as for any int. Register locals only (a frame slot stored with strb
// is one byte natively), never parameters or locals whose address is taken.
public static class NarrowRegisterLocalWidening
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8
            || method.AppContext.InstructionSet is not Cpp2IL.Core.InstructionSets.NewArmV8InstructionSet) return 0;
        var int32 = method.AppContext.SystemTypes.SystemInt32Type;
        var addressed = graph.Instructions.SelectMany(i => i.Operands).OfType<AddressOf>().Select(a => a.Target).OfType<LocalVariable>().ToHashSet();
        var count = 0;
        foreach (var local in graph.Instructions.Select(i => i.Destination).OfType<LocalVariable>().Distinct().ToList())
        {
            if (local.Type?.FullName is not ("System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16" or "System.Char")
                || local.IsThis || local.ParameterIndex >= 0 || method.ParameterLocals.Contains(local) || addressed.Contains(local)
                || local.Register.Name is not { Length: >= 2 } register || register[0] is not ('X' or 'W') || !char.IsDigit(register[1])) continue;
            var (min, max) = local.Type.FullName switch
            {
                "System.Byte" => (0L, 255L), "System.SByte" => (-128L, 127L), "System.Int16" => (-32768L, 32767L), _ => (0L, 65535L),
            };
            var wide = graph.Instructions.Any(i => ReferenceEquals(i.Destination, local) && i.OpCode == OpCode.Move
                && (i.Operands[1] is LocalVariable { Type.FullName: "System.Int32" or "System.UInt32" } source && !ReferenceEquals(source, local)
                    || i.Operands[1] is Immediate { Value: var value } && (value < min || value > max) && value >= int.MinValue && value <= uint.MaxValue)
                && i.NativeWriteSize is 0 or >= 4);
            if (!wide) continue;
            local.Type = int32;
            count++;
        }
        return count;
    }
}
