using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (gap-misc r2, F15) A 32-bit add/sub/mul/and/orr/eor writes a W register, which zeroes the upper half of its X register
// (Arm A64: a W destination is zero-extended). When that register goes on unchanged into a 64-bit integer parameter, the callee
// receives the ZERO-extended value; there is no sxtw in the native code (an explicit sxtw/uxtw is its own NumericConvert and a
// 64-bit local). The local is typed Int32 (native bits carry no signedness), and the IL widened it with conv.i8 - a sign
// extension: calc.RandRange's GetRand(max - min + 1) passed 2640610103 to Random.GetValue(ulong) as 0xFFFFFFFF9D646337.
// Such an argument becomes an explicit (ulong)(uint) conversion. Only when EVERY definition of the local is such a W-width
// operation (or a copy of one, or a constant in 0..int.MaxValue, where both extensions agree): a parameter, a load (ldrsw
// sign-extends) or anything else leaves the argument as it is.
public static class WordResultZeroExtension
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8
            || method.AppContext.InstructionSet is not Cpp2IL.Core.InstructionSets.NewArmV8InstructionSet) return 0;
        var types = method.AppContext.SystemTypes;
        var definitions = new Dictionary<LocalVariable, List<Instruction>>();
        foreach (var i in graph.Instructions)
            if (i.Destination is LocalVariable d) { if (!definitions.TryGetValue(d, out var l)) definitions[d] = l = []; l.Add(i); }
        var addressed = new HashSet<LocalVariable>(graph.Instructions.SelectMany(i => i.Operands).OfType<AddressOf>()
            .Select(a => a.Target).OfType<LocalVariable>());
        var memo = new Dictionary<LocalVariable, bool>();

        bool ZeroExtended(LocalVariable local, int depth, HashSet<LocalVariable> visiting, ref bool arithmetic)
        {
            if (memo.TryGetValue(local, out var known)) { arithmetic |= known; return known; }
            if (depth > 6 || local.IsThis || local.IsMethodInfo || local.ParameterIndex >= 0 || method.ParameterLocals.Contains(local)
                || addressed.Contains(local) || local.Type?.FullName is not ("System.Int32" or "System.UInt32")
                || !definitions.TryGetValue(local, out var defs)) return false;
            if (!visiting.Add(local)) return true;   // a loop-carried copy: decided by the other definitions
            foreach (var def in defs)
            {
                if (def.OpCode is OpCode.Add or OpCode.Subtract or OpCode.Multiply && def.NativeArithmeticSize == 4
                    || def.OpCode is OpCode.And or OpCode.Or or OpCode.Xor && def.NativeLogicalSize == 4)
                { arithmetic = true; continue; }
                if (def is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: >= 0 and <= int.MaxValue }] }) continue;
                if (def is { OpCode: OpCode.Move, Operands: [_, LocalVariable source] } && ZeroExtended(source, depth + 1, visiting, ref arithmetic)) continue;
                return false;
            }
            return true;
        }

        var count = 0;
        foreach (var block in graph.Blocks)
        for (var k = 0; k < block.Instructions.Count; k++)
        {
            var call = block.Instructions[k];
            if (call.OpCode is not (OpCode.Call or OpCode.CallVoid) || call.Operands.Count == 0 || call.Operands[0] is not MethodAnalysisContext target) continue;
            var first = (call.OpCode == OpCode.Call ? 2 : 1) + (target.IsStatic ? 0 : 1);
            for (var p = 0; p < target.Parameters.Count && first + p < call.Operands.Count; p++)
            {
                if (target.Parameters[p].ParameterType.FullName is not ("System.Int64" or "System.UInt64")
                    || call.Operands[first + p] is not LocalVariable { Type.FullName: "System.Int32" } argument) continue;
                var arithmetic = false;
                if (!memo.TryGetValue(argument, out var proven))
                {
                    proven = ZeroExtended(argument, 0, new HashSet<LocalVariable>(), ref arithmetic) && arithmetic;
                    memo[argument] = proven;
                }
                if (!proven) continue;
                var name = $"zext_{call.Index}_{p}";
                var widened = new LocalVariable(name, new Register(null, name), types.SystemUInt64Type);
                method.Locals.Add(widened);
                block.Instructions.Insert(k, new Instruction(call.Index, OpCode.NumericConvert, widened, types.SystemUInt64Type, types.SystemUInt32Type, argument));
                k++;
                call.SetOperand(first + p, widened);
                count++;
            }
        }
        return count;
    }
}
