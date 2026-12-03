using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) The caller's copy of a by-value struct argument (> 16 bytes, passed by address) assembled from pieces of other
// stack values. clang splits a struct local into separately placed slices (SROA): `data = PlayerWork.SystemData;
// SetTime(ref data.SaveTime); PlayerWork.SystemData = data;` keeps SaveTime in its own slot (passed by ref), the rest in another
// slot in a different order, then rebuilds the argument copy with 8-byte loads/stores across fields. A byte-level simulation of
// the stack over the straight-line run before the call tracks every byte back to a value it came from: a struct a call returned
// into a slot, or the referent a `ref T` argument left after a call, or a constant. When the copy's bytes are one such value of
// the parameter's type at the same offsets except whole fields that are another such value of the field's type (or a scalar
// constant), the copy is `copy = base; copy.f = value; ...`, emitted right before the call. Every byte must be explained; any
// unknown byte, an escaped stack address, an overwritten source or a field only partly explained leaves the code as it was.
public static class ArgumentAggregateAssembly
{
    private readonly record struct Byte(int Region, int Offset)   // Region >= 0: a region's byte; -1: constant (Offset = value); -2: unknown
    {
        public static readonly Byte Unknown = new(-2, 0);
        public static Byte Constant(int value) => new(-1, value & 0xff);
    }

    // Parameter >= 0: the value of this method's parameter - a by-value struct of > 16 bytes (so the address of the caller's
    // copy, which only this method can reach while that address has not escaped) or a `ref T` parameter's referent - as it is
    // in epoch Epoch; Slot is then only a placeholder. A referent (or an escaped copy) changes epoch at every call or store
    // outside the stack, a copy only at a store through it or a call that is handed its address
    // (gap-calls r8) Scalar: the value a register held when it was stored into the stack (Slot = that register, Base unused);
    // it stands for itself while the register still holds it (its bytes in `registers`, dropped when it is written or a call
    // clobbers it), so a field the copy got from a computed value (`copy.SafariRandSeed = seed`) is that register at the call
    // (gap-calls r8) Heap: the memory at Slot's register value + offset (a load through a register that is no stack address and
    // no parameter holder), as it is in epoch Epoch; Generation = that register's write count when loaded (call block only),
    // FirstLoad = the index of the first such load in the call's block (for a scalar: of its store there, else -1)
    private sealed record Region(Register Slot, int Base, TypeAnalysisContext Type, int Size, int Parameter = -1, int Epoch = 0, bool Scalar = false,
        bool Heap = false, int Generation = 0, int FirstLoad = -1, Block? StoreBlock = null);
    private static int captureCount;

    public static bool Run(MethodAnalysisContext method, Block block, Instruction call, Register storage, TypeAnalysisContext type)
        => Assemble(method, block, call, storage, type, out _);

    // (gap-calls r6) the copy as it is at the end of `block` (a predecessor of a call that tail-merged the paths making the
    // copy, each into a slot of its own): proven = the copy is one whole value or was assembled (emitted before the jump)
    public static bool AssembleAtEnd(MethodAnalysisContext method, Block block, Register storage, TypeAnalysisContext type)
    {
        var changed = Assemble(method, block, null, storage, type, out var proven);
        return changed || proven;
    }

    private static int EndOf(Block block)
    {
        var end = block.Instructions.Count;
        while (end > 0 && block.Instructions[end - 1].OpCode is OpCode.Jump or OpCode.ConditionalJump or OpCode.Nop) end--;
        return end;
    }

    private static bool Assemble(MethodAnalysisContext method, Block block, Instruction? call, Register storage, TypeAnalysisContext type, out bool proven)
    {
        proven = false;
        if (method.AppContext.InstructionSet.CallingConventionResolver is not Arm64CallingConventionResolver resolver
            || !Offset(storage, out var destination) || type.HasAnyGenericParameters()) return false;
        var size = (int)TypeSizes.UnboxedSize(type, 8);
        if (size is <= 8 or > 4096) return false;
        var copies = NativeStructCopyRecovery.CopyAddresses();
        var regions = new List<Region>();
        var memory = new Dictionary<int, Byte>();
        var registers = new Dictionary<string, Byte[]>();
        var addresses = new Dictionary<string, int>();
        var holders = new Dictionary<string, int>();   // registers holding a by-value aggregate parameter's address -> its ordinal
        var epoch = 0; var epochs = 0; var valueEpoch = 0;
        var escaped = new HashSet<int>();
        bool IsReference(int ordinal) => method.Parameters[ordinal - (method.IsStatic ? 0 : 1)].ParameterType is ByRefTypeAnalysisContext;
        int EpochFor(int ordinal) => IsReference(ordinal) || escaped.Contains(ordinal) ? epoch : valueEpoch;
        bool MentionsHolder(IOperand operand) => operand switch
        {
            Register r => holders.ContainsKey(r.Name),
            AddressOf a => MentionsHolder(a.Target),
            MemoryOperand m => m.Base != null && MentionsHolder(m.Base) || m.Index != null && MentionsHolder(m.Index),
            _ => false
        };
        // the uses of the registers holding a by-value parameter's address: loads through it and copies to other registers keep
        // it private; a store through it changes it; a call handed it may write it; anything else (arithmetic, a spill) lets
        // the address escape, after which every call or store may change it
        void Uses(Instruction instruction)
        {
            if (holders.Count == 0) return;
            var before = escaped.Count;
            UsesCore(instruction);
            if (escaped.Count != before && System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_STRUCT_INIT_RVAS")?.Contains(method.UnderlyingPointer.ToString("X")) == true)
                Console.Error.WriteLine("Aggregate escape at " + instruction);
        }
        void UsesCore(Instruction instruction)
        {
            if (instruction.IsCall)
            {
                foreach (var argument in instruction.Operands.Skip(instruction.OpCode == OpCode.Call ? 2 : 1))
                    if (argument is Register { Name: var passed } && holders.TryGetValue(passed, out var handed)) { if (!IsReference(handed)) valueEpoch = ++epochs; }
                    else if (MentionsHolder(argument)) foreach (var h in holders.Values) escaped.Add(h);
                return;
            }
            for (var k = 0; k < instruction.Operands.Count; k++)
            {
                var operand = instruction.Operands[k];
                if (!MentionsHolder(operand)) continue;
                if (k == 0 && instruction.Destination != null && ReferenceEquals(operand, instruction.Destination))
                {
                    if (operand is Register) continue;   // the register is overwritten (Clobber)
                    if (operand is MemoryOperand { Base: Register { Name: var through }, Index: null } && holders.ContainsKey(through)) valueEpoch = ++epochs;
                    else foreach (var h in holders.Values) escaped.Add(h);
                    continue;
                }
                if (operand is MemoryOperand { Base: Register, Index: null } && instruction.OpCode == OpCode.Move) continue;   // a load
                if (operand is Register && instruction.OpCode == OpCode.Move && instruction.Operands.Count == 2 && k == 1
                    && instruction.Destination is Register { Name: var copyName } && !copyName.StartsWith("stack_", StringComparison.Ordinal)) continue;
                // the parameter's value copied whole into a slot (an argument assembled here before), not its address
                if (operand is Register && instruction.OpCode == OpCode.Move && instruction.Operands.Count == 2 && k == 1
                    && instruction.NativeWriteSize == 0 && instruction.Destination is Register { Name: var wholeName } && wholeName.StartsWith("stack_", StringComparison.Ordinal)) continue;
                if (operand is Register { Name: var used } && holders.TryGetValue(used, out var usedParameter)) escaped.Add(usedParameter);
                else foreach (var h in holders.Values) escaped.Add(h);
            }
        }
        var lastWholeWrite = (Instruction?)null;
        var generation = new Dictionary<string, int>();   // (gap-calls r8) writes per register, for heap regions in the call's block
        var inCallBlock = false;
        void Clobber(string name)
        {
            registers.Remove(name); addresses.Remove(name); holders.Remove(name);
            generation[name] = generation.TryGetValue(name, out var g) ? g + 1 : 1;
        }
        int ParameterRegion(int ordinal)
        {
            for (var n = 0; n < regions.Count; n++)
                if (regions[n].Parameter == ordinal && regions[n].Epoch == EpochFor(ordinal)) return n;
            var parameterType = method.Parameters[ordinal - (method.IsStatic ? 0 : 1)].ParameterType;
            if (parameterType is ByRefTypeAnalysisContext { ElementType: { } referent }) parameterType = referent;
            regions.Add(new Region(new Register(null, "parameter_" + ordinal), 0, parameterType, (int)TypeSizes.UnboxedSize(parameterType, 8), ordinal, EpochFor(ordinal)));
            return regions.Count - 1;
        }
        void Write(int at, IReadOnlyList<Byte> bytes) { for (var k = 0; k < bytes.Count; k++) memory[at + k] = bytes[k]; }
        Byte[] Read(int at, int width) => Enumerable.Range(0, width).Select(k => memory.TryGetValue(at + k, out var b) ? b : Byte.Unknown).ToArray();
        // the bytes a store writes: an untracked register's value becomes a scalar region of its own (it lives in `registers`)
        Byte[] StoredBytes(IOperand value, int width, int storeAt, Block storeBlock)
        {
            if (value is Register { Name: var stored } && !stored.StartsWith("stack_", StringComparison.Ordinal) && !registers.ContainsKey(stored)
                && !addresses.ContainsKey(stored) && !holders.ContainsKey(stored) && width is 1 or 2 or 4 or 8)
            {
                var scalar = regions.Count;
                regions.Add(new Region(new Register(null, stored), int.MinValue / 2, type, width, Scalar: true, FirstLoad: storeAt, StoreBlock: storeBlock));
                registers[stored] = Enumerable.Range(0, 8).Select(k => k < width ? new Byte(scalar, k) : Byte.Unknown).ToArray();
            }
            return Bytes(value, registers, width);
        }
        void NewRegion(Register slot, int at, TypeAnalysisContext t, int bytes)
        {
            var region = regions.Count;
            regions.Add(new Region(slot, at, t, bytes));
            Write(at, Enumerable.Range(0, bytes).Select(k => new Byte(region, k)).ToArray());
        }
        int? StackAddress(IOperand operand) => operand switch
        {
            Register r when addresses.TryGetValue(r.Name, out var a) => a,
            AddressOf { Target: Register slot } when Offset(slot, out var a) => a,
            _ => null
        };
        // (gap-calls r6) the state at the call: the blocks before it simulated back along every predecessor (up to 64 deep,
        // 4 predecessors, 192 blocks; a cycle or a limit is a state with nothing known). Where paths join, a byte stays known
        // when every path has the same byte, or when every path has the byte of the value its own slot S currently holds whole
        // (S intact on that path, the same slot, base and type everywhere): then it is the joined value of S, which the IL's
        // local S carries through the join (RadialBlur.Build: `rt = cond ? op_Implicit(2) : new RenderTargetIdentifier(tex)`)
        var memo = new Dictionary<Block, State>();
        var active = new HashSet<Block>();
        var budget = 192;
        State Empty() => new(new(), new(), new(), new(), ++epochs, ++epochs, new());
        State StartState(Block current, int depth)
        {
            if (current.Predecessors.Count == 0 && ReferenceEquals(current, method.ControlFlowGraph!.EntryBlock))
            {
                // the method's start: a by-value aggregate parameter is the address of the caller's copy, in its register
                var entry = Empty();
                for (var p = 0; p < method.Parameters.Count; p++)
                {
                    var ordinal = p + (method.IsStatic ? 0 : 1);
                    if (ordinal < method.ParameterOperands.Count && method.ParameterOperands[ordinal] is Register { Name: var held }
                        && !held.StartsWith("stack_", StringComparison.Ordinal)
                        && (NativeIndirectValueArgumentRecovery.IsIndirectAggregate(method.Parameters[p].ParameterType)
                            // a `ref T` parameter's referent likewise (T a struct; any call or store outside the stack may change it)
                            || method.Parameters[p].ParameterType is ByRefTypeAnalysisContext { ElementType: { IsValueType: true, IsEnumType: false } referent }
                                && !referent.HasAnyGenericParameters() && !TypeSizes.IsScalarValueType(referent)
                                && TypeSizes.UnboxedSize(referent, 8) is > 0 and <= 4096))
                        entry.Holders[held] = ordinal;
                }
                return entry;
            }
            if (depth >= 64 || current.Predecessors.Count is 0 or > 4) return Empty();
            var states = current.Predecessors.Select(p => EndState(p, depth + 1)).ToList();
            return states.Count == 1 ? states[0].Copy() : Merge(states);
        }
        State EndState(Block current, int depth)
        {
            if (memo.TryGetValue(current, out var known)) return known;
            if (budget <= 0 || !active.Add(current)) return Empty();
            budget--;
            (memory, registers, addresses, holders, epoch, valueEpoch, escaped) = StartState(current, depth);
            Simulate(current, current.Instructions.Count);
            active.Remove(current);
            return memo[current] = new State(memory, registers, addresses, holders, epoch, valueEpoch, escaped);
        }
        State Merge(List<State> states)
        {
            var merged = new Dictionary<int, Byte>();
            var joined = new Dictionary<(string, int, string, int), int>();
            bool Whole(Dictionary<int, Byte> m, int region) => Enumerable.Range(0, regions[region].Size)
                .All(k => m.TryGetValue(regions[region].Base + k, out var b) && b == new Byte(region, k));
            foreach (var (at, first) in states[0].Memory)
            {
                var bytes = states.Select(st => st.Memory.TryGetValue(at, out var b) ? b : Byte.Unknown).ToList();
                if (bytes.All(b => b == first)) { if (first != Byte.Unknown) merged[at] = first; continue; }
                if (bytes.Any(b => b.Region < 0 || regions[b.Region].Parameter >= 0 || regions[b.Region].Scalar || regions[b.Region].Heap) || bytes.Select(b => b.Offset).Distinct().Count() != 1) continue;
                var shapes = bytes.Select(b => regions[b.Region]).Select(r => (r.Slot.Name, r.Base, r.Type.FullName, r.Size)).Distinct().ToList();
                if (shapes.Count != 1 || !bytes.Select((b, n) => Whole(states[n].Memory, b.Region)).All(x => x)) continue;
                if (!joined.TryGetValue(shapes[0], out var region))
                {
                    var r = regions[bytes[0].Region];
                    joined[shapes[0]] = region = regions.Count;
                    regions.Add(new Region(new Register(null, r.Slot.Name), r.Base, r.Type, r.Size));
                }
                merged[at] = new Byte(region, first.Offset);
            }
            var mergedRegisters = new Dictionary<string, Byte[]>();
            foreach (var (name, held) in states[0].Registers)
                if (states.All(st => st.Registers.TryGetValue(name, out var other) && other.SequenceEqual(held))) mergedRegisters[name] = held;
            var mergedAddresses = new Dictionary<string, int>();
            foreach (var (name, address) in states[0].Addresses)
                if (states.All(st => st.Addresses.TryGetValue(name, out var other) && other == address)) mergedAddresses[name] = address;
            var mergedHolders = new Dictionary<string, int>();
            foreach (var (name, ordinal) in states[0].Holders)
                if (states.All(st => st.Holders.TryGetValue(name, out var other) && other == ordinal)) mergedHolders[name] = ordinal;
            return new State(merged, mergedRegisters, mergedAddresses, mergedHolders,
                states.All(st => st.Epoch == states[0].Epoch) ? states[0].Epoch : ++epochs,
                states.All(st => st.ValueEpoch == states[0].ValueEpoch) ? states[0].ValueEpoch : ++epochs,
                states.SelectMany(st => st.Escaped).ToHashSet());
        }
        (memory, registers, addresses, holders, epoch, valueEpoch, escaped) = StartState(block, 0);
        inCallBlock = true;
        Simulate(block, call != null ? block.Instructions.IndexOf(call) : EndOf(block));
        void Simulate(Block current, int end)
        {
            for (var index = 0; index < end; index++)
            {
                var instruction = current.Instructions[index];
                if (instruction.OpCode is OpCode.Nop or OpCode.Jump or OpCode.ConditionalJump) continue;
                Uses(instruction);
                if (instruction.IsCall)
                {
                    // (gap-calls r11) memcpy/memmove into the frame from a heap address in X1 (a register no frame address or
                    // parameter holder, in the call's block): afterwards the destination holds that heap region's bytes - a copy of
                    // a struct field of an object (SetPfxParam(closure.pfxParam) through memmove(sp+0xb8, &closure.pfxParam, 0xb0))
                    (int Destination, string Base, int Generation, int Count)? heapCopy = null;
                    if (inCallBlock && ReferenceEquals(current, block) && instruction.Operands[0] is Immediate copyTarget && copies.Contains(copyTarget.UnsignedValue)
                        && StackAddress(new Register(null, "X0")) is { } copyDestination && StackAddress(new Register(null, "X1")) == null
                        && !holders.ContainsKey("X1") && registers.TryGetValue("X2", out var countBytes) && countBytes.Take(8).All(b => b.Region == -1)
                        && countBytes.Take(8).Select((b, j) => (long)b.Offset << (8 * j)).Sum() is var copyCount and > 0 and <= 4096)
                        heapCopy = (copyDestination, "X1", generation.TryGetValue("X1", out var copyGeneration) ? copyGeneration : generation["X1"] = 0, (int)copyCount);
                    if (!Call(method, resolver, instruction, copies, regions, memory, registers, addresses, StackAddress, Read, Write, NewRegion)) memory.Clear();
                    epoch = ++epochs;
                    if (heapCopy is { } hc)
                    {
                        // the copy writes only the frame: the heap is as it was, so the region is of the epoch after the call
                        var copied = regions.Count;
                        regions.Add(new Region(new Register(null, hc.Base), int.MinValue / 2, type, 1 << 21, Epoch: epoch, Heap: true, Generation: hc.Generation, FirstLoad: index));
                        Write(hc.Destination, Enumerable.Range(0, hc.Count).Select(k => new Byte(copied, k)).ToArray());
                    }
                    foreach (var volatileName in registers.Keys.Concat(addresses.Keys).Concat(holders.Keys).Concat(generation.Keys).Where(Volatile).Distinct().ToList()) Clobber(volatileName);
                    if (instruction.Destination is Register { Name: var result } && !result.StartsWith("stack_", StringComparison.Ordinal)) Clobber(result);
                    continue;
                }
                var written = instruction.Destination;
                if (written is Register { Name: var slotName } slot && Offset(slot, out var at))
                {
                    // a store into stack memory
                    if (instruction.OpCode != OpCode.Move || instruction.Operands.Count != 2) { memory.Clear(); continue; }
                    var value = instruction.Operands[1];
                    if (value is DefaultStructValue zero && TypeSizes.UnboxedSize(zero.Type, 8) is var zeroSize and > 0)
                    { Write(at, Enumerable.Repeat(Byte.Constant(0), (int)zeroSize).ToArray()); lastWholeWrite = instruction; continue; }
                    // a whole field read through a stack slot base (`slice = data.SaveTime`, emitted for a ref argument)
                    if (value is MemoryOperand { Base: Register memoryBase, Index: null } fieldRead && Offset(memoryBase, out var fieldBase)
                        && instruction.NativeReadSize > 0)
                    { Write(at, Read(fieldBase + (int)fieldRead.Addend, instruction.NativeReadSize)); continue; }
                    if (instruction.NativeWriteSize == 0)
                    {
                        // a whole value: a region's complete copy, else nothing is known any more
                        if (value is Register source && Offset(source, out var from) && memory.TryGetValue(from, out var first) && first.Region >= 0
                            && first.Offset == 0 && regions[first.Region] is var r && Read(from, r.Size).Select((b, k) => b == new Byte(first.Region, k)).All(x => x))
                        { Write(at, Read(from, r.Size)); lastWholeWrite = instruction; }
                        // a whole parameter value (an earlier argument assembled here: `copy = source` / `copy = *destination`)
                        else if ((value is Register { Name: var holderName } ? (holderName, false) : value is MemoryOperand { Base: Register { Name: var derefName }, Index: null, Addend: 0 }
                                ? (derefName, true) : (null, false)) is ({ } holder, var dereferenced) && holders.TryGetValue(holder, out var wholeParameter)
                            && method.Parameters[wholeParameter - (method.IsStatic ? 0 : 1)].ParameterType is ByRefTypeAnalysisContext == dereferenced
                            && ParameterRegion(wholeParameter) is var wr)
                        { Write(at, Enumerable.Range(0, regions[wr].Size).Select(k => new Byte(wr, k)).ToArray()); lastWholeWrite = instruction; }
                        else memory.Clear();
                        continue;
                    }
                    Write(at, StoredBytes(value, instruction.NativeWriteSize, index, current));
                    continue;
                }
                if (written is MemoryOperand { Index: null } target)
                {
                    // a store through an address: into the stack when the base is a stack slot or holds a stack address
                    int? baseAddress = target.Base is Register b && Offset(b, out var direct) ? direct : target.Base != null ? StackAddress(target.Base) : null;
                    if (baseAddress is { } address && instruction.NativeWriteSize > 0)
                        Write(address + (int)target.Addend, StoredBytes(instruction.Operands[1], instruction.NativeWriteSize, index, current));
                    else if (baseAddress != null) memory.Clear();
                    else epoch = ++epochs;   // outside the stack: it may be the parameter's copy
                    continue;
                }
                if (written is not Register register) { memory.Clear(); epoch = ++epochs; continue; }
                var name = register.Name;
                var operandValue = instruction.Operands.Count > 1 ? instruction.Operands[1] : null;
                Byte[]? produced = null; int? addressValue = null; int? heldParameter = null;
                switch (instruction)
                {
                    case { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: Register addressed }] } when Offset(addressed, out var a):
                        addressValue = a; break;
                    case { OpCode: OpCode.Move, Operands: [_, Register source] } when Offset(source, out var from):
                        if (instruction.NativeReadSize is 1 or 2 or 4 or 8 or 16)
                            produced = Read(from, instruction.NativeReadSize).Concat(Enumerable.Repeat(Byte.Unknown, Math.Max(0, 8 - instruction.NativeReadSize))).ToArray();
                        break;
                    case { OpCode: OpCode.Move, Operands: [_, Register source] }:
                        if (addresses.TryGetValue(source.Name, out var copiedAddress)) addressValue = copiedAddress;
                        else if (registers.TryGetValue(source.Name, out var copied)) produced = copied;
                        if (holders.TryGetValue(source.Name, out var copiedParameter)) heldParameter = copiedParameter;
                        break;
                    case { OpCode: OpCode.Move, Operands: [_, Immediate] }:
                        produced = Bytes(operandValue!, registers, 8); break;
                    case { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Index: null } load] }:
                        int? loadBase = load.Base is Register lb && Offset(lb, out var d2) ? d2 : load.Base != null ? StackAddress(load.Base) : null;
                        if (loadBase is { } la && instruction.NativeReadSize is 1 or 2 or 4 or 8 or 16)
                            produced = Read(la + (int)load.Addend, instruction.NativeReadSize).Concat(Enumerable.Repeat(Byte.Unknown, Math.Max(0, 8 - instruction.NativeReadSize))).ToArray();
                        // a load from the parameter's copy: its bytes in the current epoch
                        else if (load.Base is Register pb && holders.TryGetValue(pb.Name, out var loadedParameter) && instruction.NativeReadSize is 1 or 2 or 4 or 8 or 16
                            && ParameterRegion(loadedParameter) is var pr && load.Addend >= 0 && load.Addend + instruction.NativeReadSize <= regions[pr].Size)
                            produced = Enumerable.Range(0, instruction.NativeReadSize).Select(k => new Byte(pr, (int)load.Addend + k))
                                .Concat(Enumerable.Repeat(Byte.Unknown, Math.Max(0, 8 - instruction.NativeReadSize))).ToArray();
                        // (gap-calls r8) a load through any other register, in the call's block: the heap bytes at that register's
                        // current value + offset in the current epoch
                        else if (inCallBlock && ReferenceEquals(current, block) && load.Base is Register { Name: var heapBase }
                            && !heapBase.StartsWith("stack_", StringComparison.Ordinal) && !addresses.ContainsKey(heapBase) && !holders.ContainsKey(heapBase)
                            && instruction.NativeReadSize is 1 or 2 or 4 or 8 or 16 && load.Addend is >= 0 and < 1 << 20)
                        {
                            var g = generation.TryGetValue(heapBase, out var known) ? known : generation[heapBase] = 0;
                            var hr = regions.FindIndex(r => r.Heap && r.Slot.Name == heapBase && r.Generation == g && r.Epoch == epoch);
                            if (hr < 0) { hr = regions.Count; regions.Add(new Region(new Register(null, heapBase), int.MinValue / 2, type, 1 << 21, Epoch: epoch, Heap: true, Generation: g, FirstLoad: index)); }
                            produced = Enumerable.Range(0, instruction.NativeReadSize).Select(k => new Byte(hr, (int)load.Addend + k))
                                .Concat(Enumerable.Repeat(Byte.Unknown, Math.Max(0, 8 - instruction.NativeReadSize))).ToArray();
                        }
                        break;
                    case { OpCode: OpCode.Add, Operands: [_, Register b, Immediate { Value: var add }] } when addresses.TryGetValue(b.Name, out var ba):
                        addressValue = ba + (int)add; break;
                    case { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext to, TypeAnalysisContext fromType, var converted] }
                        when to.FullName is "System.UInt64" or "System.Int64" && fromType.FullName is "System.UInt64" or "System.Int64":
                        if (converted is Register cr && registers.TryGetValue(cr.Name, out var cb)) produced = cb; break;
                    case { OpCode: OpCode.ShiftLeft, Operands: [_, Register shiftedRegister, Immediate { Value: var shift }] } when shift is > 0 and < 64 && shift % 8 == 0:
                        if (registers.TryGetValue(shiftedRegister.Name, out var sb) && sb.Length >= 8)
                            produced = Enumerable.Range(0, 8).Select(k => k < shift / 8 ? Byte.Constant(0) : sb[k - (int)shift / 8]).ToArray();
                        break;
                }
                Clobber(name);
                if (produced != null) registers[name] = produced;
                if (addressValue != null) addresses[name] = addressValue.Value;
                if (heldParameter != null) holders[name] = heldParameter.Value;
            }
        }
        // the copy, as it is when the call is made
        var copy = Read(destination, size);
        if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_STRUCT_INIT_RVAS")?.Split(',').Any(r => string.Equals(r.Trim(),
                method.UnderlyingPointer.ToString("X"), StringComparison.OrdinalIgnoreCase)) == true)
            Console.Error.WriteLine($"Aggregate argument [{method.FullName}] {storage} {type.FullName} holders={string.Join(",", holders.Select(h => h.Key + "=" + h.Value))} epoch={epoch} preds={block.Predecessors.Count} params={string.Join(",", method.ParameterOperands)} budget={budget}: " + string.Join(" ", copy.Select(b => b.Region >= 0
                ? $"{regions[b.Region].Slot.Name}:{(regions[b.Region].Scalar ? "scalar" : regions[b.Region].Heap ? "heap" : regions[b.Region].Type.Name)}#{b.Region}+{b.Offset}" : b.Region == -1 ? $"c{b.Offset:X}" : "?")));
        if (copy.Any(b => b.Region == -2)) return false;
        var tracingHeap = System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_STRUCT_INIT_RVAS")?.Split(',').Any(r => string.Equals(r.Trim(),
            method.UnderlyingPointer.ToString("X"), StringComparison.OrdinalIgnoreCase)) == true;
        // the base: the region of the parameter's type that the most bytes come from, at their own offsets
        var candidates = regions.Select((r, i) => (Region: r, Index: i, Count: copy.Where((b, k) => b.Region == i && b.Offset == k).Count()))
            .Where(c => !c.Region.Scalar && !c.Region.Heap && TrivialConstructorRecovery.SameType(c.Region.Type, type) && c.Count > 0 && (c.Region.Parameter >= 0 || c.Region.Base != destination))
            .OrderByDescending(c => c.Count).ToList();
        var baseRegion = candidates.Count > 0 ? candidates[0].Index : -1;
        // (gap-calls r8) the native lane stores into the copy's own slot name (its first bytes, `str w19, [sp, #8]`) are dead
        // under a whole write emitted after them; left in, they made the slot a local of the lane's type (an Int32 copy).
        // Removed walking back from the call while nothing in between may read the slot: no call, no memory read, no other
        // use of the slot than an address taken by a plain move
        void RemoveDeadLanes(int before)
        {
            for (var back = before - 1; back >= 0; back--)
            {
                var earlier = block.Instructions[back];
                if (earlier.OpCode is OpCode.Nop) continue;
                if (earlier is { OpCode: OpCode.Move, Operands: [Register { Name: var laneSlot }, var laneValue] } && laneSlot == storage.Name
                    && earlier.NativeWriteSize > 0 && earlier.NativeWriteSize < size && laneValue is Register or Immediate)
                {
                    earlier.OpCode = OpCode.Nop; earlier.SetOperands(); earlier.NativeWriteSize = 0;
                    continue;
                }
                if (earlier.IsCall || earlier.OpCode is not OpCode.Move) break;
                if (earlier.Operands.Any(o => o is MemoryOperand)) break;
                if (earlier.Operands.Skip(1).Any(o => o is Register { Name: var readName } && readName == storage.Name)) break;
                if (earlier.Operands[0] is Register { Name: var writtenName } && writtenName == storage.Name) break;
            }
        }
        // (gap-calls r8) a struct read whole from the heap: every byte comes from one heap region at contiguous offsets, memory
        // unchanged since (same epoch): `copy = *(T*)(base + c)`, which typing turns into the field read (this.param) or refuses.
        // The base register as it was at the loads: itself when not written since, else a copy taken right before the first load
        if (copy[0].Region >= 0 && regions[copy[0].Region] is { Heap: true } heap && heap.Epoch == epoch
            && copy.Select((b, k) => b.Region == copy[0].Region && b.Offset == copy[0].Offset + k).All(x => x))
        {
            IOperand heapBase = heap.Slot;
            if (!generation.TryGetValue(heap.Slot.Name, out var nowGeneration) || nowGeneration != heap.Generation)
            {
                var captured = new Register(null, "AGGBASE_" + System.Threading.Interlocked.Increment(ref captureCount));
                block.Instructions.Insert(heap.FirstLoad, new Instruction(-1, OpCode.Move, captured, new Register(null, heap.Slot.Name)));
                heapBase = captured;
            }
            var heapAt = call != null ? block.Instructions.IndexOf(call) : EndOf(block);
            RemoveDeadLanes(heapAt);
            block.Instructions.Insert(heapAt, new Instruction(-1, OpCode.Move, storage, new MemoryOperand((Register)heapBase, addend: copy[0].Offset)) { NativeReadSize = size });
            if (tracingHeap) Console.Error.WriteLine($"Aggregate emitted: heap {storage} = [{heapBase}+{copy[0].Offset:X}] ({size})");
            return true;
        }
        // or a struct field of another value, read whole: every byte comes from region r at one constant shift c, and r's type
        // has a field of the parameter's type at c (SetTime(ref data.SaveTime): the slice is SYSTEMDATA.SaveTime)
        if (baseRegion < 0 && copy[0].Region >= 0 && copy.Select((b, k) => b.Region == copy[0].Region && b.Offset == copy[0].Offset + k).All(x => x)
            && regions[copy[0].Region] is { Parameter: < 0, Scalar: false, Heap: false } whole && copy[0].Offset + size <= whole.Size
            && FieldsAt(whole.Type, new LocalVariable("layout-proof", whole.Slot, whole.Type), copy[0].Offset, method)
                .Any(f => f.Width == size && TrivialConstructorRecovery.SameType(f.Type, type))
            && Read(whole.Base, whole.Size).Select((b, k) => b == new Byte(copy[0].Region, k)).All(x => x)
            && !(whole.Base < destination + size && destination < whole.Base + whole.Size))
        {
            block.Instructions.Insert(call != null ? block.Instructions.IndexOf(call) : EndOf(block), new Instruction(-1, OpCode.Move, storage,
                new MemoryOperand(whole.Slot, addend: copy[0].Offset)) { NativeReadSize = size });
            return true;
        }
        // a parameter's value: unchanged since the loads (same epoch), and still in a register here, which stands for it
        IOperand? OperandOf(int region) => regions[region].Parameter < 0 ? regions[region].Slot
            : regions[region].Epoch == EpochFor(regions[region].Parameter) && holders.Where(h => h.Value == regions[region].Parameter).Select(h => h.Key).OrderBy(n => n, StringComparer.Ordinal).FirstOrDefault() is { } held
                ? method.Parameters[regions[region].Parameter - (method.IsStatic ? 0 : 1)].ParameterType is ByRefTypeAnalysisContext
                    ? new MemoryOperand(new Register(null, held)) : new Register(null, held)
                : null;
        bool Intact(int region) => regions[region].Scalar
            ? registers.TryGetValue(regions[region].Slot.Name, out var still) && still.Take(regions[region].Size).Select((b, k) => b == new Byte(region, k)).All(x => x)
            : regions[region].Parameter >= 0 ? OperandOf(region) != null
            : Read(regions[region].Base, regions[region].Size).Select((b, k) => b == new Byte(region, k)).All(x => x)
            && !(regions[region].Base < destination + size && destination < regions[region].Base + regions[region].Size);
        var tracing = System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_STRUCT_INIT_RVAS")?.Split(',').Any(r => string.Equals(r.Trim(),
            method.UnderlyingPointer.ToString("X"), StringComparison.OrdinalIgnoreCase)) == true;
        bool Refuse(string why) { if (tracing) Console.Error.WriteLine($"Aggregate refused {storage}: {why} escaped={string.Join(",", escaped)} epoch={epoch} valueEpoch={valueEpoch} base={(baseRegion >= 0 ? regions[baseRegion].Epoch : -1)}"); return false; }
        if (baseRegion >= 0 && !Intact(baseRegion)) return Refuse("base not intact");
        var proof = new LocalVariable("layout-proof", storage, type);
        var assignments = new List<(int Offset, int Width, IOperand Value)>();
        var snapshots = new Dictionary<int, Register>();
        var heapBases = new Dictionary<int, Register>();
        for (var k = 0; k < size;)
        {
            if (baseRegion >= 0 && copy[k].Region == baseRegion && copy[k].Offset == k) { k++; continue; }
            var matched = false;
            // the outermost field starting at k whose bytes are one whole value: another region of its type, or a constant
            foreach (var (fieldType, width) in FieldsAt(type, proof, k, method))
            {
                if (k + width > size) continue;
                var bytes = copy.Skip(k).Take(width).ToArray();
                if (bytes[0].Region >= 0 && bytes[0].Offset == 0 && regions[bytes[0].Region] is { Scalar: false } r && r.Size == width
                    && TrivialConstructorRecovery.SameType(r.Type, fieldType) && bytes.Select((b, j) => b == new Byte(bytes[0].Region, j)).All(x => x)
                    && Intact(bytes[0].Region))
                {
                    assignments.Add((k, width, OperandOf(bytes[0].Region)!)); k += width; matched = true; break;
                }
                if (bytes.All(b => b.Region == -1) && TypeSizes.IsScalarValueType(fieldType) && width <= 8
                    && Decode(bytes.Select((b, j) => (ulong)b.Offset << (8 * j)).Aggregate(0UL, (x, y) => x | y), fieldType) is { } constant)
                {
                    assignments.Add((k, width, constant)); k += width; matched = true; break;
                }
                // (gap-calls r9) a field whose bytes are one heap region's bytes at contiguous offsets (a Vector3 read from an object
                // into the copy by 8- and 4-byte loads), memory unchanged since: copy.f = *(F*)(base + c), through a temporary; the base
                // register as it was at the loads (itself when not written since, else a copy taken before the first load)
                if (bytes[0].Region >= 0 && regions[bytes[0].Region] is { Heap: true } fieldHeap && fieldHeap.Epoch == epoch
                    && bytes.Select((b, j) => b.Region == bytes[0].Region && b.Offset == bytes[0].Offset + j).All(x => x)
                    && (fieldType.IsValueType || width == 8))
                {
                    if (!heapBases.TryGetValue(bytes[0].Region, out var fieldBase))
                        heapBases[bytes[0].Region] = fieldBase = generation.TryGetValue(fieldHeap.Slot.Name, out var nowGen) && nowGen == fieldHeap.Generation
                            ? fieldHeap.Slot : new Register(null, "AGGBASE_" + System.Threading.Interlocked.Increment(ref captureCount));
                    assignments.Add((k, width, new MemoryOperand(fieldBase, addend: bytes[0].Offset))); k += width; matched = true; break;
                }
                // (gap-calls r8) a computed value stored whole into the field in the call's block, its register written since: a
                // snapshot of the register taken right after that store stands for it
                if (bytes[0].Region >= 0 && bytes[0].Offset == 0 && regions[bytes[0].Region] is { Scalar: true, FirstLoad: >= 0 } stored
                    && stored.Size == width && bytes.Select((b, j) => b == new Byte(bytes[0].Region, j)).All(x => x)
                    && (TypeSizes.IsScalarValueType(fieldType) || fieldType.IsEnumType || !fieldType.IsValueType && width == 8)
                    && (!stored.Slot.Name.StartsWith("V", StringComparison.Ordinal) || (fieldType.IsEnumType ? fieldType.EnumUnderlyingType : fieldType)?.FullName is "System.Single" or "System.Double")
                    && !Intact(bytes[0].Region))
                {
                    if (!snapshots.TryGetValue(bytes[0].Region, out var snapshot))
                        snapshots[bytes[0].Region] = snapshot = new Register(null, "AGGVAL_" + System.Threading.Interlocked.Increment(ref captureCount));
                    assignments.Add((k, width, snapshot)); k += width; matched = true; break;
                }
                // (gap-calls r8) a scalar field whose bytes a register holds at the call (its low bytes): a computed value stored
                // into the copy (a scalar region), or one loaded from the heap or the stack. A V register only into a float field;
                // (r9) an X register also into a float field (float bits loaded with ldr w / ldp w: the register's own load types
                // it; were it an integer, the IL would store I4 into an F field, which verify refuses - no conversion is emitted)
                if (width <= 8 && bytes.All(b => b.Region != -2) && !bytes.All(b => b.Region == -1)
                    && (TypeSizes.IsScalarValueType(fieldType) || fieldType.IsEnumType || !fieldType.IsValueType && width == 8)
                    && (fieldType.IsEnumType ? fieldType.EnumUnderlyingType : fieldType)?.FullName is var leafName
                    && registers.Where(h => h.Value.Length >= width && h.Value.Take(width).SequenceEqual(bytes)
                            && (!h.Key.StartsWith("V", StringComparison.Ordinal) || leafName is "System.Single" or "System.Double")
                            && (h.Key.StartsWith("V", StringComparison.Ordinal) || h.Key.StartsWith("X", StringComparison.Ordinal)))
                        .Select(h => h.Key).OrderBy(n => n, StringComparer.Ordinal).FirstOrDefault() is { } holding)
                {
                    assignments.Add((k, width, new Register(null, holding))); k += width; matched = true; break;
                }
            }
            if (!matched)
            {
                // padding: a byte no field covers is not part of the value
                if (FieldsAt(type, proof, k, method).Count == 0 && !Covered(type, proof, k, method)) { k++; continue; }
                return Refuse("byte " + k + " unexplained");
            }
        }
        if (baseRegion < 0 && assignments.Count == 0) return Refuse("nothing");
        // nothing new: the copy is already a whole move of the base
        if (assignments.Count == 0 && lastWholeWrite is { Operands: [Register lastTarget, Register lastSource] }
            && lastTarget.Name == storage.Name && baseRegion >= 0 && lastSource.Name == regions[baseRegion].Slot.Name) { proven = true; return Refuse("already whole"); }
        // the snapshots, right after their stores (from the last store back, so earlier positions hold)
        // and the heap bases captured before their first loads; from the last position back, so earlier positions hold
        // (gap-calls r10) a snapshot of a store made in an earlier block (it dominates the call: its bytes survived every join)
        // goes into that block right after the store
        foreach (var group in snapshots.Where(p => regions[p.Key].StoreBlock is { } other && !ReferenceEquals(other, block))
                     .GroupBy(p => regions[p.Key].StoreBlock!))
            foreach (var (region, snapshot) in group.OrderByDescending(p => regions[p.Key].FirstLoad))
                group.Key.Instructions.Insert(regions[region].FirstLoad + 1, new Instruction(-1, OpCode.Move, snapshot, new Register(null, regions[region].Slot.Name)));
        var inserts = snapshots.Where(p => regions[p.Key].StoreBlock is not { } other || ReferenceEquals(other, block))
            .Select(p => (At: regions[p.Key].FirstLoad + 1, Instruction: new Instruction(-1, OpCode.Move, p.Value, new Register(null, regions[p.Key].Slot.Name))))
            .Concat(heapBases.Where(p => p.Value.Name != regions[p.Key].Slot.Name)
                .Select(p => (At: regions[p.Key].FirstLoad, Instruction: new Instruction(-1, OpCode.Move, p.Value, new Register(null, regions[p.Key].Slot.Name)))))
            .OrderByDescending(p => p.At).ToList();
        foreach (var (insertAt, inserted) in inserts) block.Instructions.Insert(insertAt, inserted);
        var at2 = call != null ? block.Instructions.IndexOf(call) : EndOf(block);
        var emitted = new List<Instruction>
        {
            // (gap-calls r8) a ref parameter's referent read whole: the full width at offset 0 is the referent (ldobj), not its
            // first field (RadialBlur.Build: `copy = resultRT` became `copy = resultRT.m_Type`)
            new(-1, OpCode.Move, storage, baseRegion >= 0 ? OperandOf(baseRegion)! : new DefaultStructValue(type))
                { NativeReadSize = baseRegion >= 0 && OperandOf(baseRegion) is MemoryOperand ? size : 0 }
        };
        foreach (var a in assignments)
        {
            if (a.Value is MemoryOperand heapField)
            {
                // a heap field: loaded into a temporary at the call, then stored whole
                var temporary = new Register(null, "AGGFIELD_" + System.Threading.Interlocked.Increment(ref captureCount));
                emitted.Add(new Instruction(-1, OpCode.Move, temporary, heapField) { NativeReadSize = a.Width });
                emitted.Add(new Instruction(-1, OpCode.Move, new MemoryOperand(storage, addend: a.Offset), temporary) { NativeWriteSize = a.Width });
            }
            else emitted.Add(new Instruction(-1, OpCode.Move, new MemoryOperand(storage, addend: a.Offset), a.Value) { NativeWriteSize = a.Width });
        }
        RemoveDeadLanes(at2);
        block.Instructions.InsertRange(at2, emitted);
        if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_STRUCT_INIT_RVAS")?.Split(',').Any(r => string.Equals(r.Trim(),
                method.UnderlyingPointer.ToString("X"), StringComparison.OrdinalIgnoreCase)) == true)
            Console.Error.WriteLine("Aggregate emitted: " + string.Join(" ; ", emitted));
        return true;
    }

    private sealed record State(Dictionary<int, Byte> Memory, Dictionary<string, Byte[]> Registers, Dictionary<string, int> Addresses,
        Dictionary<string, int> Holders, int Epoch, int ValueEpoch, HashSet<int> Escaped)
    {
        public State Copy() => new(new(Memory), new(Registers), new(Addresses), new(Holders), Epoch, ValueEpoch, new(Escaped));
    }

    private static bool Call(MethodAnalysisContext method, Arm64CallingConventionResolver resolver, Instruction call, HashSet<ulong> copies,
        List<Region> regions, Dictionary<int, Byte> memory, Dictionary<string, Byte[]> registers, Dictionary<string, int> addresses,
        Func<IOperand, int?> stackAddress, Func<int, int, Byte[]> read, Action<int, IReadOnlyList<Byte>> write,
        Action<Register, int, TypeAnalysisContext, int> newRegion)
    {
        // (gap-calls r11) a call an earlier attempt resolved (virtual, interface, shared generic): its managed parameters
        MethodAnalysisContext? hinted = call.NativeAddress != 0 && method.ByValueCallHints is { } hints && hints.TryGetValue(call.NativeAddress, out var hint)
            ? hint : null;
        if (call.Operands[0] is not Immediate && hinted == null) return !call.Operands.Any(o => stackAddress(o) != null);
        var target = call.Operands[0] is Immediate immediateTarget ? immediateTarget : new Immediate(0);
        // (gap-calls r11) runtime helpers that write no caller memory through their arguments: the GC write barrier (field
        // address, value), class / method metadata initialisation and allocation (a class pointer) - stale argument registers
        // that still hold frame addresses are not handed over (UgFieldManager.StartSession's MatchingParam copy across
        // `ugNetManager = AddComponent<..>()`'s barrier)
        var keys = method.AppContext.GetOrCreateKeyFunctionAddresses();
        if (target.UnsignedValue != 0 && (target.UnsignedValue == keys.il2cpp_codegen_write_barrier || target.UnsignedValue == keys.il2cpp_codegen_initialize_method
                || target.UnsignedValue == keys.il2cpp_codegen_runtime_class_init || target.UnsignedValue == keys.il2cpp_runtime_class_init_actual
                || target.UnsignedValue == keys.il2cpp_codegen_object_new))
            return true;
        if (copies.Contains(target.UnsignedValue))
        {
            // memcpy/memmove(dst, src, n) between stack addresses
            if (stackAddress(new Register(null, "X0")) is not { } dst) return true;   // into the heap: the stack is untouched
            if (registers.TryGetValue("X2", out var n) && n.Take(8).All(b => b.Region == -1)
                && n.Take(8).Select((b, j) => (long)b.Offset << (8 * j)).Sum() is var count and > 0 and <= 4096)
            {
                write(dst, stackAddress(new Register(null, "X1")) is { } src ? read(src, (int)count)
                    : Enumerable.Repeat(Byte.Unknown, (int)count).ToArray());
                return true;
            }
            return false;
        }
        List<MethodAnalysisContext>? targets = null;
        if (hinted == null && (!method.AppContext.MethodsByAddress.TryGetValue(target.UnsignedValue, out targets) || targets.Count == 0))
            return !call.Operands.Skip(1).Any(o => stackAddress(o) != null);
        var callee = hinted ?? NewArmV8InstructionSet.RepresentativeCallee(targets!);
        var managed = resolver.ResolveForManaged(callee);
        var thisOffset = callee.IsStatic ? 0 : 1;
        var explained = new HashSet<string>();
        for (var p = 0; p < callee.Parameters.Count && p + thisOffset < managed.Length; p++)
        {
            if (managed[p + thisOffset] is not Register { Name: var argument } || stackAddress(new Register(null, argument)) is not { } address) continue;
            var parameter = callee.Parameters[p].ParameterType;
            if (parameter is ByRefTypeAnalysisContext { ElementType: { IsValueType: true } element } && !element.HasAnyGenericParameters()
                && TypeSizes.UnboxedSize(element, 8) is var elementSize and > 0 and <= 4096)
            {
                // the callee may rewrite the referent: afterwards it is a value of its own (the slot holding it)
                if ((callee.Parameters[p].Attributes & System.Reflection.ParameterAttributes.In) == 0)
                    newRegion(new Register(null, SlotName(address)), address, element, (int)elementSize);
                explained.Add(argument);
            }
            else if (NativeIndirectValueArgumentRecovery.IsIndirectAggregate(parameter)) explained.Add(argument);   // read only
        }
        // a struct method's receiver: it may write anything of it. A constructor's receiver is afterwards, like a ref argument's
        // referent, a value of its own (`new RenderTargetIdentifier(tex)` into a stack slot); any other method stops the run
        if (!callee.IsStatic && managed.Length > 0 && managed[0] is Register { Name: var receiver } && stackAddress(new Register(null, receiver)) is { } receiverAddress)
        {
            if (callee.DeclaringType is not { IsValueType: true, IsEnumType: false } receiverType || receiverType.HasAnyGenericParameters()
                || TypeSizes.UnboxedSize(receiverType, 8) is not (var receiverSize and > 0 and <= 4096)) return false;
            // (gap-calls r9) any other method of the struct (Vector2Int.get_y, Matrix4x4.MultiplyPoint on a local) may change its
            // receiver - and nothing else of the frame (`ref this`): afterwards the receiver is, like a ref argument's referent,
            // a value of its own type, whatever the method did (MirrorPlane: `worldToCameraMatrix * reflection` after
            // reflection.MultiplyPoint copies the local whole)
            newRegion(new Register(null, SlotName(receiverAddress)), receiverAddress, receiverType, (int)receiverSize);
            explained.Add(receiver);
        }
        // a struct returned into a stack slot
        if (call.Destination is Register returned && Offset(returned, out var at)
            && (call.NativeReturnStorageSize > 0 ? call.NativeReturnStorageSize : resolver.ReturnStorageSize(callee)) is var bytes and > 0 and <= 4096
            && callee.ReturnType is { IsValueType: true } returnType)
            newRegion(returned, at, returnType, (int)bytes);
        // any other stack address handed over may be written through
        return !managed.OfType<Register>().Any(r => !explained.Contains(r.Name) && stackAddress(r) != null);
    }

    private static Byte[] Bytes(IOperand value, Dictionary<string, Byte[]> registers, int width)
    {
        if (value is Immediate i)
            return Enumerable.Range(0, width).Select(k => k < 8 ? Byte.Constant((int)(i.UnsignedValue >> (8 * k))) : Byte.Constant(0)).ToArray();
        if (value is Register r && registers.TryGetValue(r.Name, out var held) && held.Length >= width) return held.Take(width).ToArray();
        return Enumerable.Repeat(Byte.Unknown, width).ToArray();
    }

    // the fields of `type` that start at `offset`, outermost first, with their sizes
    private static List<(TypeAnalysisContext Type, int Width)> FieldsAt(TypeAnalysisContext type, LocalVariable proof, int offset, MethodAnalysisContext method)
    {
        var result = new List<(TypeAnalysisContext, int)>();
        // the leaf first (any width), then walk its parents while they start at the same offset
        FieldReference? leaf = null;
        foreach (var width in new[] { 8, 4, 2, 1 })
            if (NestedFieldAccess.Find(type, proof, offset, width, method) is { } f && ChainOffset(f) == offset) { leaf = f; break; }
        if (leaf == null) return result;
        var links = new List<FieldReference>();
        for (var link = leaf; link != null; link = link.Parent) links.Insert(0, link);
        long start = 0;
        foreach (var link in links)
        {
            start += link.Offset;
            if (start != offset) continue;
            var t = link.Field.FieldType;
            var w = t.IsValueType ? (int)TypeSizes.UnboxedSize(t, 8) : 8;
            if (w > 0) result.Add((t, w));
        }
        return result;
    }

    // whether some scalar leaf covers the byte (a byte inside a field, not padding)
    private static bool Covered(TypeAnalysisContext type, LocalVariable proof, int offset, MethodAnalysisContext method)
    {
        for (var back = 1; back < 8 && back <= offset; back++)
            foreach (var width in new[] { 8, 4, 2 })
                if (width > back && NestedFieldAccess.Find(type, proof, offset - back, width, method) is { } f && ChainOffset(f) == offset - back)
                    return true;
        return false;
    }

    private static long ChainOffset(FieldReference access)
    {
        long total = 0;
        for (var link = access; link != null; link = link.Parent) total += link.Offset;
        return total;
    }

    private static IOperand? Decode(ulong bits, TypeAnalysisContext fieldType)
    {
        var type = fieldType.IsEnumType ? fieldType.EnumUnderlyingType : fieldType;
        return type?.FullName switch
        {
            "System.Boolean" when bits <= 1 => new Immediate((long)bits),
            "System.SByte" => new Immediate(unchecked((sbyte)bits)),
            "System.Int16" => new Immediate(unchecked((short)bits)),
            "System.Int32" => new Immediate(unchecked((int)bits)),
            "System.Byte" or "System.Char" or "System.UInt16" or "System.UInt32" or "System.Int64" or "System.UInt64"
                or "System.IntPtr" or "System.UIntPtr" => new Immediate(unchecked((long)bits)),
            "System.Single" when bits == 0 => new FloatLiteral(0),
            "System.Double" when bits == 0 => new DoubleLiteral(0),
            _ => null
        };
    }

    private static bool Volatile(string name)
        => name.Length > 1 && (name[0] == 'X' && int.TryParse(name.Substring(1), out var n) && n <= 18 || name[0] == 'V' && int.TryParse(name.Substring(1), out _));

    private static bool Offset(Register register, out int offset)
    {
        offset = 0;
        if (!register.Name.StartsWith("stack_", StringComparison.Ordinal)) return false;
        var text = register.Name.Substring(6); var negative = text.StartsWith("-", StringComparison.Ordinal);
        if (negative) text = text.Substring(1);
        if (!int.TryParse(text, NumberStyles.AllowHexSpecifier, CultureInfo.InvariantCulture, out var value) || value < 0) return false;
        offset = negative ? -value : value; return true;
    }

    private static string SlotName(int offset) => offset < 0 ? "stack_-" + (-offset).ToString("X") : "stack_" + offset.ToString("X");
}
