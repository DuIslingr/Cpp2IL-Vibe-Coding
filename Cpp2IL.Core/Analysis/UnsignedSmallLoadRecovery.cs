using System;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) A signed small storage (sbyte / short array element or field) read by a ZERO-extending native load (or the reverse) (LDRB / LDRH,
// opc = 01) holds the unsigned value from then on: `ldrb w8, [x9, x8]; cmp w8, #0xff` tests SEIKAKU_ABI_TBL[i] == -1 as 255.
// IL's ldelem.i1 / ldfld sbyte sign-extends, so the compare never matched. The load goes into a temp of the storage type and
// the destination (single definition) becomes the unsigned type of that width through a conversion.
public static class UnsignedSmallLoadRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var system = method.AppContext.SystemTypes;
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        var count = 0;
        foreach (var block in graph.Blocks)
        foreach (var load in block.Instructions.ToArray())
        {
            if (load is not { OpCode: OpCode.Move, NativeAddress: > 0, Operands: [LocalVariable destination, var source] }) continue;
            var storage = source switch
            {
                ArrayAccess { Array.Type: SzArrayTypeAnalysisContext { ElementType: var element } } => element,
                FieldReference field => field.Field.FieldType,
                _ => null,
            };
            var scalar = storage?.IsEnumType == true ? storage.EnumUnderlyingType : storage;
            // ... and the reverse: an unsigned byte/ushort storage read by a SIGN-extending load (LDRSB/LDRSH) is the signed value
            TypeAnalysisContext? unsigned = scalar?.FullName switch
            {
                "System.SByte" when ExtendingLoad(method.AppContext, load.NativeAddress, 0, false) => system.SystemByteType,
                "System.Int16" when ExtendingLoad(method.AppContext, load.NativeAddress, 1, false) => system.SystemUInt16Type,
                "System.Byte" when ExtendingLoad(method.AppContext, load.NativeAddress, 0, true) => system.SystemSByteType,
                "System.UInt16" when ExtendingLoad(method.AppContext, load.NativeAddress, 1, true) => system.SystemInt16Type,
                _ => null,
            };
            if (unsigned == null) continue;
            if (graph.Instructions.Count(i => ReferenceEquals(i.Destination, destination)) != 1) continue;
            var name = "signed_load_" + nextIndex;
            var raw = new LocalVariable(name, new Register(null, name), scalar);
            method.Locals.Add(raw);
            load.SetOperand(0, raw);
            destination.Type = unsigned;
            block.Instructions.Insert(block.Instructions.IndexOf(load) + 1,
                new Instruction(nextIndex++, OpCode.NumericConvert, destination, unsigned, scalar, raw));
            count++;
        }
        return count;
    }

    // LDRB / LDRH (opc = 01: zero-extending) or LDRSB / LDRSH (opc = 1x: sign-extending), size = 0 (byte) or 1 (half)
    private static bool ExtendingLoad(ApplicationAnalysisContext app, ulong address, int size, bool signed)
    {
        if (app.Binary is not LibCpp2IL.NintendoSwitch.NsoFile nso || nso.ReadOnlyMappedData(address, 4) is not { } word) return false;
        var w = BitConverter.ToUInt32(word, 0);
        if (((w >> 27) & 7) != 7 || ((w >> 26) & 1) != 0 || (int)(w >> 30) != size) return false;
        var opc = (w >> 22) & 3;
        return signed ? opc >= 2 : opc == 1;
    }
}
