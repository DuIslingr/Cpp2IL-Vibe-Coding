using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Disarm;
using Disarm.InternalDisassembly;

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
        var system = method.AppContext.SystemTypes;
        // (gap-classmeta r7) also a scalar float / double result (S0/D0): a virtual getter's result is lifted as X0, and the
        // `fmov s9, s0` after it read the V0 value from before the call (HpBar.SetHp compared the ratio with (float)(hp - min),
        // unassigned on the other path, instead of barSlider.value)
        bool Scalar(TypeAnalysisContext type) => type == system.SystemSingleType || type == system.SystemDoubleType;
        var calls = graph.Instructions.Where(i => i is { OpCode: OpCode.Call, Operands: [MethodAnalysisContext, LocalVariable, ..] }
            && (Arm64HfaLayout.Fields(((MethodAnalysisContext)i.Operands[0]).ReturnType) != null
                || PairSize(((MethodAnalysisContext)i.Operands[0]).ReturnType) > 0
                || Scalar(((MethodAnalysisContext)i.Operands[0]).ReturnType))).ToArray();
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
            var scalar = hfa == null && Scalar(target.ReturnType);
            var lanes = hfa?.Select(l => ("V", l.Offset, (int?)(l.FieldType == method.AppContext.SystemTypes.SystemSingleType ? 4 : 8), l.FieldType)).ToArray()
                ?? (scalar ? [("V", 0L, (int?)(target.ReturnType == system.SystemSingleType ? 4 : 8), target.ReturnType)]
                    : [("X", 8L, (int?)null, (TypeAnalysisContext?)null)]);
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
                    if (scalar)
                    {
                        // the call's own result is the value: typed as the return type already, else left alone
                        if (result.Type == null || !TrivialConstructorRecovery.SameType(result.Type, target.ReturnType)) continue;
                        foreach (var use in after)
                        foreach (var slot in slotsByUse[use]!)
                            use.SetOperand(slot, result);
                        changedHere = true;
                        continue;
                    }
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

    // (gap-eh round 5) A float argument lane V<lane> natively holds what an earlier VIRTUAL call returned in it: `c = img.color;
    // c.a = x; img.color = c` is get_color through the vtable (blr), then set_color with s0..s2 untouched. The lifter does not
    // model a call writing V0..V3, so the lane names a stale SSA value from before that call (the colour came out (0,0,0,a),
    // or the method was refused). Proof: on every IR path the last call before `at` is one resolved call C (a native bl/blr)
    // whose return type is an HFA holding that lane (or a float: lane 0), and on every native path from C to `at` nothing
    // writes V<lane> and nothing is called. The lane is then C's result lane, read right after C (a new local named
    // `register`, so a raw argument layout keeps its register names).
    internal static LocalVariable? LaneFromLastCall(MethodAnalysisContext method, Instruction at, int lane, Register register)
    {
        if (method.AppContext.InstructionSet is not InstructionSets.NewArmV8InstructionSet || method.ControlFlowGraph is not { } graph
            || at.NativeAddress == 0 || lane is < 0 or > 7) return null;
        if (LastCalls(graph, at) is not [{ OpCode: OpCode.Call, Operands: [MethodAnalysisContext target, LocalVariable result, ..] } call]
            || call.NativeAddress == 0 || !IsNativeCall(method.AppContext, call.NativeAddress)
            || result.Type == null || !TrivialConstructorRecovery.SameType(result.Type, target.ReturnType)
            || graph.Instructions.Count(i => ReferenceEquals(i.Destination, result)) != 1) return null;
        var system = method.AppContext.SystemTypes;
        IOperand source;
        TypeAnalysisContext laneType;
        if (target.ReturnType == system.SystemSingleType || target.ReturnType == system.SystemDoubleType)
        {
            if (lane != 0) return null;
            source = result; laneType = target.ReturnType;
        }
        else
        {
            if (Arm64HfaLayout.Fields(target.ReturnType) is not { } hfa || lane >= hfa.Length) return null;
            laneType = hfa[lane].FieldType;
            var width = laneType == system.SystemSingleType ? 4 : 8;
            if (NestedFieldAccess.Find(target.ReturnType, result, hfa[lane].Offset, width, method) is not { } field) return null;
            source = field;
        }
        if (NativeFloatWritesBetween(method.AppContext, call.NativeAddress, at.NativeAddress) is not { } written || written.Contains(lane))
            return null;
        var callBlock = graph.Blocks.First(b => b.Instructions.Contains(call));
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        var version = method.Locals.Where(l => l.Register.Name == register.Name).Select(l => l.Register.Version).DefaultIfEmpty(0).Max() + 1000;
        var value = new LocalVariable("hfa_return_lane_" + nextIndex, register.Copy(version), laneType);
        method.Locals.Add(value);
        // after C and the lane reads already inserted for it
        var insertAt = callBlock.Instructions.IndexOf(call) + 1;
        while (insertAt < callBlock.Instructions.Count && callBlock.Instructions[insertAt] is { OpCode: OpCode.Move, Destination: LocalVariable d }
            && d.Name.StartsWith("hfa_return_lane_")) insertAt++;
        callBlock.Instructions.Insert(insertAt, new Instruction(nextIndex, OpCode.Move, value, source) { NativeAddress = call.NativeAddress });
        return value;
    }

    // A raw call's (target, result, X0..X7, V0..V7) float slots `wanted` picks, by LaneFromLastCall; the number replaced
    internal static int DefineRawCallLanes(MethodAnalysisContext method, Instruction branch, int laneCount, Func<int, bool> wanted)
    {
        if (branch.Operands.Count != 18 || laneCount is < 1 or > 8
            || method.AppContext.InstructionSet.CallingConventionResolver?.HasRawArgumentLayout(branch, method.AppContext) != true) return 0;
        var replaced = 0;
        foreach (var lane in Enumerable.Range(0, laneCount).Where(wanted).ToList())
            if (branch.Operands[10 + lane] is LocalVariable stale && LaneFromLastCall(method, branch, lane, stale.Register) is { } value)
            {
                branch.SetOperand(10 + lane, value);
                replaced++;
            }
        return replaced;
    }

    // (gap-eh round 5) The float argument lanes remaps took from V registers (BaseCallingConventionResolver.FloatArgumentLanes):
    // a lane whose value was written before the last call is that call's return lane (LaneFromLastCall) - or, when natively
    // nothing writes the register between a real call and this one, a stale value the IR cannot name: the call is refused
    // (a direct Color.op_Addition(img.color, ..) after a virtual get_color read the colour from before it). Run in SSA
    // before copy propagation (the lane's IR writer is still the native one).
    public static int RepairArgumentLanes(MethodAnalysisContext method)
    {
        if (method.AppContext.InstructionSet is not InstructionSets.NewArmV8InstructionSet || method.ControlFlowGraph is not { } graph) return 0;
        var count = 0;
        foreach (var call in graph.Instructions.Where(i => i.OpCode is OpCode.Call or OpCode.CallVoid).ToList())
        {
            if (!BaseCallingConventionResolver.FloatArgumentLanes.TryGetValue(call, out var lanes) || lanes.Count == 0
                || call.NativeAddress == 0) continue;
            foreach (var (holder, slot, lane) in lanes.ToList())
            {
                if (call.OpCode is not (OpCode.Call or OpCode.CallVoid)) break;
                if (slot >= holder.Operands.Count || holder.Operands[slot] is not LocalVariable value
                    || MetadataResolver.LaneWrittenSinceLastCall(method, call, value, callResults: true)) continue;
                if (LaneFromLastCall(method, call, lane, value.Register) is { } fresh)
                {
                    holder.SetOperand(slot, fresh);
                    count++;
                    continue;
                }
                if (!ProvenStale(method, call, lane, value)) continue;
                call.OpCode = OpCode.NotImplemented;
                call.SetOperands(new StringLiteral($"Float argument lane V{lane} read after a call that clobbers it (unmodelled return)"));
                count++;
            }
        }
        return count;
    }

    // `value` (one definition, not a phi, not a call's result) is what the IR passes, but on every path the last call before
    // `at` is a native call after which nothing writes V<lane> on the way to `at`: natively the lane is a call's output there
    private static bool ProvenStale(MethodAnalysisContext method, Instruction at, int lane, LocalVariable value)
    {
        if (method.ControlFlowGraph is not { } graph || at.NativeAddress == 0) return false;
        var writers = graph.Instructions.Where(i => ReferenceEquals(i.Destination, value)).ToList();
        if (writers.Count > 1 || writers.Any(w => w.OpCode == OpCode.Phi || IsCallInstruction(w))) return false;
        if (LastCalls(graph, at) is not { Count: > 0 } calls) return false;
        return calls.All(call => call.NativeAddress != 0 && IsNativeCall(method.AppContext, call.NativeAddress)
            && NativeFloatWritesBetween(method.AppContext, call.NativeAddress, at.NativeAddress) is { } written && !written.Contains(lane));
    }

    private static bool IsCallInstruction(Instruction i) => i.OpCode is OpCode.Call or OpCode.CallVoid or OpCode.IndirectCall or OpCode.IndirectJump && !i.NativeInlineOperation;   // (gap-calls r9) a lowered intrinsic is no call

    // the last call on every IR path into `at` (null: a path reaches the entry without one, unless allowEntry)
    private static List<Instruction>? LastCalls(Graphs.ISILControlFlowGraph graph, Instruction at, bool allowEntry = false)
    {
        var block = graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(at));
        if (block == null) return null;
        var found = new List<Instruction>();
        var seen = new HashSet<Block>();
        var pending = new Queue<(Block Block, int End)>();
        pending.Enqueue((block, block.Instructions.IndexOf(at)));
        while (pending.TryDequeue(out var item))
        {
            if (item.Block.Instructions.Take(item.End).LastOrDefault(IsCallInstruction) is { } call)
            {
                if (!found.Contains(call)) found.Add(call);
                continue;
            }
            if (ReferenceEquals(item.Block, graph.EntryBlock) || item.Block.Predecessors.Count == 0)
            {
                if (!allowEntry) return null;
                continue;
            }
            foreach (var predecessor in item.Block.Predecessors)
                if (seen.Add(predecessor)) pending.Enqueue((predecessor, predecessor.Instructions.Count));
            if (seen.Count > 256) return null;
        }
        return found;
    }

    private static bool IsNativeCall(ApplicationAnalysisContext app, ulong address)
    {
        if (app.Binary is not LibCpp2IL.NintendoSwitch.NsoFile nso || nso.ReadOnlyMappedData(address, 4) is not { } word) return false;
        try { return Disassembler.Disassemble(word, address, new Disassembler.Options(true, true, false)).Single().Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR; }
        catch (Exception) { return false; }
    }

    // The float/SIMD register numbers some instruction on a native path from `from` (a call: its successor) to `to` writes;
    // null when a path calls, the walk does not reach `to`, or an instruction cannot be read
    private static HashSet<int>? NativeFloatWritesBetween(ApplicationAnalysisContext app, ulong from, ulong to)
    {
        if (app.Binary is not LibCpp2IL.NintendoSwitch.NsoFile nso) return null;
        var written = new HashSet<int>();
        var visited = new HashSet<ulong>();
        var pending = new Stack<ulong>();
        pending.Push(from + 4);
        var reached = false;
        while (pending.TryPop(out var address))
        {
            if (address == to) { reached = true; continue; }
            if (address == from || !visited.Add(address)) continue;
            if (visited.Count > 512 || nso.ReadOnlyMappedData(address, 4) is not { } word) return null;
            Disarm.Arm64Instruction n;
            try { n = Disarm.Disassembler.Disassemble(word, address, new Disarm.Disassembler.Options(true, true, false)).Single(); }
            catch (Exception) { return null; }
            if (n.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR
                or Arm64Mnemonic.SVC or Arm64Mnemonic.BRK) return null;
            if (n.Mnemonic is Arm64Mnemonic.RET or Arm64Mnemonic.BR) continue;
            var mnemonic = n.Mnemonic.ToString();
            int? Fp(Disarm.InternalDisassembly.Arm64Register register)
            {
                var name = register.ToString();
                return name.Length >= 2 && name[0] is 'S' or 'D' or 'V' or 'Q' or 'H' or 'B' && int.TryParse(name.AsSpan(1), out var k) ? k : null;
            }
            var stores = mnemonic.StartsWith("ST") || mnemonic is "FCMP" or "FCMPE" or "FCCMP" or "FCCMPE" or "CMP" or "CMN" or "TST"
                or "CCMP" or "CCMN" or "B" or "CBZ" or "CBNZ" or "TBZ" or "TBNZ" or "NOP" or "PRFM";
            if (!stores && n.Op0Kind == Arm64OperandKind.Register && Fp(n.Op0Reg) is { } d)
            {
                // multi-register loads (LD1..LD4 {v0..}) write registers the operands do not list: unprovable
                if (mnemonic.StartsWith("LD") && !mnemonic.StartsWith("LDR") && !mnemonic.StartsWith("LDP") && !mnemonic.StartsWith("LDUR")
                    && !mnemonic.StartsWith("LDNP")) return null;
                written.Add(d);
                if ((mnemonic.StartsWith("LDP") || mnemonic.StartsWith("LDNP")) && Fp(n.Op1Reg) is { } d2) written.Add(d2);
            }
            var target = n.Mnemonic is Arm64Mnemonic.B or Arm64Mnemonic.CBZ
                or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ
                or Arm64Mnemonic.TBNZ
                ? (ulong?)(n.Mnemonic is Arm64Mnemonic.B ? n.BranchTarget
                    : (ulong)((long)n.Address + (n.Mnemonic is Arm64Mnemonic.TBZ
                        or Arm64Mnemonic.TBNZ ? n.Op2Imm : n.Op1Imm)))
                : null;
            if (target is { } t) pending.Push(t);
            var unconditional = n.Mnemonic == Arm64Mnemonic.B
                && n.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL;
            if (!unconditional) pending.Push(address + 4);
        }
        return reached ? written : null;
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
