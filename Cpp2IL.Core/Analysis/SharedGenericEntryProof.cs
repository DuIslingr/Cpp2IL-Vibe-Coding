using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Analysis;

public static class SharedGenericEntryProof
{
    // (gap-calls r5) the shared (__Canon) code of a method of a generic type over reference types, which no table registers at an
    // address of its own (SingletonMonoBehaviour<Sequencer>.get_isQuit at 0x2BCACA0: Sequencer.OnDestroy passes that MethodInfo in
    // x0, its only argument slot). Taken when the method's own instantiation is exactly that sharing (every type argument a
    // reference type, no method type arguments), its arguments use integer registers only, and the target's first instructions read
    // the MethodInfo passed in the hidden slot as one (ldr xN, [x<slot>, #0x18]: method->klass, the generic context IL2CPP's
    // shared code starts from). The caller-side hidden-slot check below still applies.
    public static bool Matches(MethodAnalysisContext method, ulong entry)
    {
        var debug = Environment.GetEnvironmentVariable("CPP2IL_SHARED_GENERIC_DEBUG") == "1";
        if (debug) Console.Error.WriteLine($"SHARED_GENERIC {entry:X} {method.GetType().Name} {method.FullName}");
        try
        {
            if (method is not ConcreteGenericMethodAnalysisContext { MethodGenericParameters.Count: 0 } concrete
                || concrete.TypeGenericParameters.Count == 0
                || concrete.TypeGenericParameters.Any(t => t.IsValueType || t is GenericParameterTypeAnalysisContext)
                || method.AppContext.Binary.PointerSizeBytes != 8
                || method.AppContext.InstructionSet is not Cpp2IL.Core.InstructionSets.NewArmV8InstructionSet) return false;
            if (method.Parameters.Any(p => p.ParameterType.IsValueType && !TypeSizes.IsScalarValueType(p.ParameterType)
                    || BaseCallingConventionResolver.IsFloatingPoint(p.ParameterType))) return false;
            if (method.AppContext.InstructionSet.CallingConventionResolver?.ReturnsViaHiddenBuffer(method) == true) return false;
            var slot = (method.IsStatic ? 0 : 1) + method.Parameters.Count;
            if (slot > 7) return false;
            var binary = method.AppContext.Binary;
            if (!binary.TryMapVirtualAddressToRaw(entry, out var raw) || raw < 0 || raw > binary.RawLength - 64) return false;
            var content = binary.GetRawBinaryContent();
            var holders = new HashSet<int> { slot };
            var count = 0;
            foreach (var i in Disassembler.Disassemble(content.Slice((int)raw, 64), entry, new Disassembler.Options(true, true, false)))
            {
                if (++count > 16) break;
                if (debug) Console.Error.WriteLine($"SHARED_GENERIC   {i} base {i.MemBase} off {i.MemOffset} holders {string.Join(",", holders)}");
                static int X(Arm64Register r) => r is >= Arm64Register.X0 and <= Arm64Register.X30 ? r - Arm64Register.X0 : -1;
                if (i.Mnemonic == Arm64Mnemonic.LDR && i.MemIndexMode == Arm64MemoryIndexMode.Offset
                    && X(i.MemBase) is var b && holders.Contains(b) && i.MemOffset == 0x18 && X(i.Op0Reg) >= 0) return true;
                if (i.Mnemonic == Arm64Mnemonic.MOV && i.Op1Kind == Arm64OperandKind.Register
                    && holders.Contains(X(i.Op1Reg)) && X(i.Op0Reg) >= 0) { holders.Add(X(i.Op0Reg)); continue; }
                if (i.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR
                    or Arm64Mnemonic.RET or Arm64Mnemonic.B) return false;
                // a write of a holder ends its life (stores and compares only read)
                if (X(i.Op0Reg) is var w && w >= 0 && holders.Contains(w)
                    && i.Mnemonic is not (Arm64Mnemonic.STR or Arm64Mnemonic.STP
                        or Arm64Mnemonic.STUR or Arm64Mnemonic.CMP)) holders.Remove(w);
                if (holders.Count == 0) return false;
            }
            return false;
        }
        catch (Exception) { return false; }
    }

}
