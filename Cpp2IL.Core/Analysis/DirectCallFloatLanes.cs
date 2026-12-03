using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// (BDSP gap-classmeta) The float argument lanes of a DIRECT call the lifter already shaped by its target's signature
/// (`bl Color..ctor` lifted as CallVoid target, X0, V0, V1, V2, V3, X1): no raw remap ran for it, so
/// BaseCallingConventionResolver.FloatArgumentLanes has no record and LateHfaReturnRecovery.RepairArgumentLanes never checks
/// them - a lane an earlier virtual call returned (`new Color(a.color.r, b.color.g, c.color.b, x)`: V2 is c.color's b, left in
/// place after `blr get_color`) stayed the IR's stale value (here the method's never-written entry V2: b = 0).
/// This records such lanes so the repair (or its refusal) applies: a resolved Call/CallVoid at a native `bl`, no hidden return
/// buffer, operands exactly target/result, receiver, parameters, MethodInfo, every Single/Double parameter a local of register
/// V&lt;n&gt; for its AAPCS64 float counter n (the proof the slot is that lane), no aggregate (HFA/struct) parameter.
/// </summary>
public static class DirectCallFloatLanes
{
    public static int Record(MethodAnalysisContext method)
    {
        if (method.AppContext.InstructionSet is not InstructionSets.NewArmV8InstructionSet || method.ControlFlowGraph is not { } graph
            || method.AppContext.Binary is not LibCpp2IL.NintendoSwitch.NsoFile nso
            || method.AppContext.InstructionSet.CallingConventionResolver is not { } resolver) return 0;
        var count = 0;
        foreach (var call in graph.Instructions)
        {
            if (call is not { OpCode: OpCode.Call or OpCode.CallVoid } || call.NativeAddress == 0
                || call.Operands.Count == 0 || call.Operands[0] is not MethodAnalysisContext target
                || BaseCallingConventionResolver.FloatArgumentLanes.TryGetValue(call, out _)) continue;
            var parameters = target.Parameters;
            if (!parameters.Any(p => BaseCallingConventionResolver.IsFloatingPoint(p.ParameterType))) continue;
            var argBase = call.OpCode == OpCode.CallVoid ? 1 : 2;
            var receiver = target.IsStatic ? 0 : 1;
            if (call.Operands.Count != argBase + receiver + parameters.Count + 1 || resolver.ReturnsViaHiddenBuffer(target)) continue;
            var lanes = new List<(Instruction Holder, int Slot, int Lane)>();
            var floating = 0;
            var ok = true;
            for (var p = 0; p < parameters.Count && ok; p++)
            {
                var type = parameters[p].ParameterType;
                if (BaseCallingConventionResolver.IsFloatingPoint(type))
                {
                    var slot = argBase + receiver + p;
                    ok = floating < 8 && call.Operands[slot] is LocalVariable { Register.Name: var name } && name == "V" + floating;
                    lanes.Add((call, slot, floating++));
                }
                else if (type.IsValueType && !type.IsEnumType && !TypeSizes.IsScalarValueType(type)) ok = false;
            }
            if (!ok || lanes.Count == 0 || !IsBl(nso, call.NativeAddress)) continue;
            BaseCallingConventionResolver.FloatArgumentLanes.AddOrUpdate(call, lanes);
            count++;
        }
        return count;
    }

    private static bool IsBl(LibCpp2IL.NintendoSwitch.NsoFile nso, ulong address)
    {
        if (nso.ReadOnlyMappedData(address, 4) is not { } word) return false;
        try { return Disassembler.Disassemble(word, address, new Disassembler.Options(true, true, false)).Single().Mnemonic == Arm64Mnemonic.BL; }
        catch (Exception) { return false; }
    }
}
