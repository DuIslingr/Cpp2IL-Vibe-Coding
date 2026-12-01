using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) Arm64HfaRecovery projects an HFA return (Color, Vector3, Quaternion: all-float structs in S0..S3) only for
// direct calls known before SSA. A virtual call (blr through the vtable) is resolved later, in SSA: its result is X0, and
// the reads of S0..Sn after it still name the SSA values V0..Vn had BEFORE the call (the lifter does not model the call
// clobbering them) - `defaultColor = text.color` stored four stale argument registers (WindowMsgText.Initialize).
// In SSA, for a resolved call whose target returns an HFA: a read of a V<lane> value defined before the call (or live-in)
// that the call dominates, with no other call on any path between them, is the call's lane - read it from the result.
public static class LateHfaReturnRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.AppContext.InstructionSet is not InstructionSets.NewArmV8InstructionSet
            || method.ControlFlowGraph is not { } graph) return 0;
        var calls = graph.Instructions.Where(i => i is { OpCode: OpCode.Call, Operands: [MethodAnalysisContext, LocalVariable, ..] }
            && (Arm64HfaLayout.Fields(((MethodAnalysisContext)i.Operands[0]).ReturnType) != null
                || PairSize(((MethodAnalysisContext)i.Operands[0]).ReturnType) > 0)).ToArray();
        if (calls.Length == 0) return 0;
        var homes = new Dictionary<Instruction, Block>();
        foreach (var block in graph.Blocks)
        foreach (var instruction in block.Instructions)
            homes.TryAdd(instruction, block);
        var definitions = graph.Instructions.Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.Count());
        DominatorInfo? dominance = null;
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        var count = 0;
        foreach (var call in calls)
        {
            var target = (MethodAnalysisContext)call.Operands[0];
            var result = (LocalVariable)call.Operands[1];
            // HFA: lane i is V<i> at the lane's offset. X0:X1 struct (9..16 bytes, not HFA): X1 holds bytes 8..15.
            var hfa = Arm64HfaLayout.Fields(target.ReturnType);
            var lanes = hfa?.Select(l => ("V", l.Offset, (int?)(l.FieldType == method.AppContext.SystemTypes.SystemSingleType ? 4 : 8), l.FieldType)).ToArray()
                ?? [("X", 8L, (int?)null, (TypeAnalysisContext?)null)];
            if (!homes.TryGetValue(call, out var callBlock) || definitions.GetValueOrDefault(result) != 1) continue;
            // The region the call's lanes reach: forward from the call, stopping at the next call.
            var reached = new HashSet<Instruction>(); var beyond = new HashSet<Instruction>();
            var work = new Stack<(Block, int, bool)>(); var seen = new HashSet<(Block, bool)>();
            work.Push((callBlock, callBlock.Instructions.IndexOf(call) + 1, false));
            while (work.Count > 0)
            {
                var (block, start, past) = work.Pop();
                var crossed = past;
                for (var at = start; at < block.Instructions.Count; at++)
                {
                    var instruction = block.Instructions[at];
                    if (ReferenceEquals(instruction, call)) { crossed = true; continue; }
                    (crossed ? beyond : reached).Add(instruction);
                    if (instruction.IsCall || instruction.OpCode == OpCode.IndirectCall) crossed = true;
                }
                foreach (var successor in block.Successors)
                    if (seen.Add((successor, crossed))) work.Push((successor, 0, crossed));
            }
            var changedHere = false;
            for (var lane = 0; lane < lanes.Length; lane++)
            {
                var (bank, laneOffset, laneWidth, _) = lanes[lane];
                var registerName = bank == "V" ? "V" + lane : "X1";
                var candidates = reached.SelectMany(i => i.Operands.Skip(i.Destination != null && i.OpCode != OpCode.Call ? 1 : 0))
                    .OfType<LocalVariable>().Where(l => l.Register.Name == registerName && !ReferenceEquals(l, result)).Distinct().ToArray();
                foreach (var stale in candidates)
                {
                    // the stale value is defined once, before the call (dominating it), or is live-in (a parameter register)
                    var defining = graph.Instructions.Where(i => ReferenceEquals(i.Destination, stale)).ToArray();
                    if (defining.Length > 1) continue;
                    dominance ??= new DominatorInfo(graph);
                    if (defining.Length == 1 && (!homes.TryGetValue(defining[0], out var defBlock) || reached.Contains(defining[0])
                        || beyond.Contains(defining[0])
                        || (ReferenceEquals(defBlock, callBlock) ? defBlock.Instructions.IndexOf(defining[0]) > defBlock.Instructions.IndexOf(call)
                            : !dominance.Dominates(defBlock, callBlock)))) continue;
                    var uses = graph.Instructions.Where(i => !ReferenceEquals(i, call) && i.Operands.Any(o => ReferenceEquals(o, stale))
                        && !(i.Destination is LocalVariable d && ReferenceEquals(d, stale))).ToArray();
                    var after = uses.Where(u => reached.Contains(u) || beyond.Contains(u)).ToArray();
                    // every read the call can reach must be in the call-free region and dominated by the call
                    if (after.Length == 0 || after.Any(u => beyond.Contains(u) || !homes.TryGetValue(u, out var useBlock)
                        || !(ReferenceEquals(useBlock, callBlock) || dominance.Dominates(callBlock, useBlock)))) continue;
                    // SSA copy propagation renames a callee-saved copy (fmov s8, s0 before the call) back to the V0 value:
                    // the register name is not proof. The native instruction of every such read must read the lane register.
                    var slotsByUse = after.ToDictionary(u => u, u => LaneSlots(method.AppContext, u, stale, bank == "V" ? lane : 1, bank == "V", homes.GetValueOrDefault(u)));
                    if (slotsByUse.Values.Any(v => v is not { Count: > 0 })) continue;
                    // X1: the width is the reader's - a 4/8-byte store of it, or a whole single 8-byte field at offset 8
                    int Width(Instruction use) => laneWidth ?? (use is { OpCode: OpCode.Move, NativeWriteSize: 4 or 8 } && ReferenceEquals(use.Operands[1], stale)
                        ? use.NativeWriteSize : 8);
                    if (after.Any(u => NestedFieldAccess.Find(target.ReturnType, result, laneOffset, Width(u), method) is null)) continue;
                    if (result.Type == null || !TrivialConstructorRecovery.SameType(result.Type, target.ReturnType))
                    {
                        // X0's other readers would see a struct: only retype a result nothing else reads as an integer.
                        if (graph.Instructions.Any(i => !ReferenceEquals(i, call) && i.Operands.Any(o => ReferenceEquals(o, result)))) continue;
                        result.Type = target.ReturnType;
                    }
                    foreach (var use in after)
                    {
                        var name = "hfa_lane_" + nextIndex;
                        var laneField = NestedFieldAccess.Find(target.ReturnType, result, laneOffset, Width(use), method)!;
                        var value = new LocalVariable(name, new Register(null, name), laneField.Field.FieldType);
                        method.Locals.Add(value);
                        var home = homes[use];
                        var read = new Instruction(nextIndex++, OpCode.Move, value, laneField);
                        home.Instructions.Insert(home.Instructions.IndexOf(use), read);
                        homes[read] = home;
                        foreach (var slot in slotsByUse[use]!)
                            use.SetOperand(slot, value);
                        foreach (var branch in graph.Instructions)
                        for (var slot = 0; slot < branch.Operands.Count; slot++)
                            if (ReferenceEquals(branch.Operands[slot], use)) branch.SetOperand(slot, read);
                    }
                    changedHere = true;
                }
            }
            if (changedHere) count++;
        }
        return count;
    }

    // A struct returned in X0:X1 (AAPCS64: 9..16 bytes, not an HFA); 0 otherwise.
    private static long PairSize(TypeAnalysisContext type)
    {
        if (!type.IsValueType || type.IsEnumType || type.HasAnyGenericParameters() || TypeSizes.IsScalarValueType(type)
            || type is GenericInstanceTypeAnalysisContext || Arm64HfaLayout.Fields(type) != null) return 0;
        var size = TypeSizes.UnboxedSize(type, 8);
        return size is >= 9 and <= 16 ? size : 0;
    }

    // The ISIL operand slots of `use` holding `stale` that the native instruction reads from the lane register
    // (S/D/V<number>, or W/X<number>). FADD/FSUB/FMUL/FDIV map slot j to native operand j; any other instruction must
    // read exactly one register of the bank (so a saved copy s8 renamed back to the V0 value cannot be mistaken). null = unprovable.
    private static List<int>? LaneSlots(ApplicationAnalysisContext app, Instruction use, LocalVariable stale, int number, bool simd, Block? home)
    {
        var address = use.NativeAddress;
        if (address == 0 || address % 4 != 0) return null;
        byte[]? word;
        if (app.Binary is LibCpp2IL.NintendoSwitch.NsoFile nso) word = nso.ReadOnlyMappedData(address, 4);
        else if (app.Binary.TryMapVirtualAddressToRaw(address, out var raw) && raw >= 0 && raw <= app.Binary.RawLength - 4)
            word = app.Binary.GetRawBinaryContent().Slice((int)raw, 4).ToArray();
        else word = null;
        if (word == null) return null;
        Disarm.Arm64Instruction native;
        try { native = Disarm.Disassembler.Disassemble(word, address, new Disarm.Disassembler.Options(true, true, false)).ToList().Single(); }
        catch (Exception) { return null; }
        int? Number(Disarm.InternalDisassembly.Arm64Register register)
        {
            var name = register.ToString();
            if (name.Length < 2 || !int.TryParse(name.AsSpan(1), out var n)) return null;
            return (simd ? name[0] is 'S' or 'D' or 'V' or 'Q' or 'H' : name[0] is 'W' or 'X') ? n : null;
        }
        var mnemonic = native.Mnemonic.ToString();
        var slots = Enumerable.Range(0, use.Operands.Count).Where(k => ReferenceEquals(use.Operands[k], stale)
            && !(k == 0 && use.Destination != null && use.OpCode != OpCode.Call)).ToList();
        if (slots.Count == 0) return null;
        if (mnemonic is "FADD" or "FSUB" or "FMUL" or "FDIV" && use.OpCode is OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide)
        {
            var registers = new[] { native.Op0Reg, native.Op1Reg, native.Op2Reg };
            var mapped = slots.Where(k => k is 1 or 2 && Number(registers[k]) == number).ToList();
            // a slot reading another register (the saved copy) keeps the pre-call value - that is what it holds
            return mapped.Count > 0 ? mapped : null;
        }
        // STP lifts to two stores at the same native address, in order: the first stores Op0, the second Op1
        if (mnemonic.StartsWith("STP") && home != null && slots.Count == 1)
        {
            var pair = home.Instructions.Where(i => i.NativeAddress == address && i.OpCode == OpCode.Move && i.Destination is not LocalVariable).ToList();
            var position = pair.IndexOf(use);
            if (pair.Count != 2 || position < 0) return null;
            return Number(position == 0 ? native.Op0Reg : native.Op1Reg) == number ? slots : null;
        }
        var sources = mnemonic.StartsWith("ST")
            ? (mnemonic.StartsWith("STP") ? new[] { native.Op0Reg, native.Op1Reg } : new[] { native.Op0Reg })
            : new[] { native.Op1Reg, native.Op2Reg, native.Op3Reg };
        var bankSources = sources.Select(Number).Where(n => n != null).Distinct().ToList();
        return bankSources.Count == 1 && bankSources[0] == number && slots.Count == 1 ? slots : null;
    }
}
