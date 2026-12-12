using System.Collections.Generic;
using System.Reflection;
using Cpp2IL.Core.InstructionSets;
using Disarm;

namespace Cpp2IL.Core.Tests;

/// <summary>
/// Tests that call the ARM64 lifter's private <c>ConvertInstructionStatement</c> directly skip <c>GetIsilFromMethod</c>, which sets
/// the lifter's per-method thread statics (ADRP offsets, the alloca buffers, the prologue's frame depth) before converting.
/// Without this a test only passes when an earlier test on the same thread happened to lift a whole method.
/// </summary>
internal static class Arm64LifterTestState
{
    private const BindingFlags Private = BindingFlags.NonPublic | BindingFlags.Static;

    /// <summary>Puts the per-method state where <c>GetIsilFromMethod</c> puts it for <paramref name="body"/> (default: an empty body).</summary>
    public static void Reset(List<Arm64Instruction>? body = null)
    {
        typeof(NewArmV8InstructionSet).GetField("adrpOffsets", Private)!.SetValue(null, new Dictionary<string, ulong>());
        typeof(NewArmV8InstructionSet).GetMethod("FindAllocaArrays", Private)!.Invoke(null, [body ?? new List<Arm64Instruction>()]);
    }
}
