using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Analysis;

// (gap-verify r8) An untyped local (emitted as object) whose every definition is a read of one reference-typed field, a copy of a
// local of that type (or of another such untyped local), or the constant 0 - a null on the edge where the compiler knew it - holds
// that reference type: DebugMenuCell.OnSelect `item.updateInformation != null`, whose register is 0 on the path where item was
// null and the delegate otherwise ("stores I4 into a O local"). Only when no use treats it as anything but a reference value
// (arithmetic, a memory base, an address): those stay untyped. Typed together to a fixpoint (a copy chain v2 = v1).
public static class LateReferenceWebTyping
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var instructions = graph.Instructions.ToList();
        var defs = new Dictionary<LocalVariable, List<Instruction>>();
        foreach (var i in instructions)
            if (i.Destination is LocalVariable d && d.Type == null)
            {
                if (!defs.TryGetValue(d, out var list)) defs[d] = list = [];
                list.Add(i);
            }
        if (defs.Count == 0) return 0;
        var count = 0;
        for (var round = 0; round < 6; round++)
        {
            var grew = false;
            foreach (var (local, writes) in defs)
            {
                if (local.Type != null || local.ParameterIndex >= 0 || local.IsThis || local.IsReturnBuffer || method.ParameterLocals.Contains(local)) continue;
                TypeAnalysisContext? agreed = null;
                var ok = true;
                foreach (var write in writes)
                {
                    TypeAnalysisContext? type = null;
                    switch (write)
                    {
                        case { OpCode: OpCode.Move, NativeWriteSize: 0, Operands: [_, Immediate { Value: 0 }] }:
                            continue;
                        case { OpCode: OpCode.Move, NativeWriteSize: 0, NativeReadSize: 0 or 8, Operands: [_, FieldReference { Field.FieldType: { IsValueType: false } ft }] }:
                            type = ft; break;
                        case { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0, Operands: [_, LocalVariable source] } when !ReferenceEquals(source, local):
                            if (source.Type == null && defs.ContainsKey(source)) continue;   // the other web member, typed later
                            type = source.Type; break;
                    }
                    if (type is not { IsValueType: false } || type is PointerTypeAnalysisContext or ByRefTypeAnalysisContext or GenericParameterTypeAnalysisContext
                        || type.FullName == "System.Object") { ok = false; break; }
                    if (agreed == null) agreed = type;
                    else if (!ReferenceEquals(agreed, type) && agreed.FullName != type.FullName) { ok = false; break; }
                }
                if (!ok || agreed == null || !ReferenceUsesOnly(instructions, local)) continue;
                local.Type = agreed;
                grew = true;
                count++;
            }
            if (!grew) break;
        }
        return count + RunValueWebs(method, instructions, defs);
    }

    // (gap-verify r9) The struct form: an untyped local whose every definition is a whole copy (no native width) of a local of
    // one composite value type, or of another such untyped local, holds that struct - the copy the compiler made of a struct value
    // before handing it on: Viewer.SetCell `OnSelectModel((name, go), false)` (ValueTuple copy -> copy -> box), TransportAnalysisData
    // .Print (a copy of `this` passed by address to Marshal.SizeOf<T>(T)), Matrix4x4.op_Multiply's copied operand ("stores
    // V:... into a O local"). Uses limited to whole copies, call arguments (the value, or its address - the AAPCS64 indirect copy,
    // which NativeIndirectValueArgumentRecovery turns back into the value), the box operand and a return: anything reading part of
    // it (a field, memory, arithmetic) leaves it untyped.
    private static int RunValueWebs(MethodAnalysisContext method, List<Instruction> instructions, Dictionary<LocalVariable, List<Instruction>> defs)
    {
        var count = 0;
        for (var round = 0; round < 6; round++)
        {
            var grew = false;
            foreach (var (local, writes) in defs)
            {
                if (local.Type != null || local.ParameterIndex >= 0 || local.IsThis || local.IsReturnBuffer || method.ParameterLocals.Contains(local)) continue;
                TypeAnalysisContext? agreed = null;
                var ok = true;
                Instruction? pairStore = null;
                if (writes is [{ OpCode: OpCode.Move, NativeReadSize: > 0, NativeWriteSize: 0, Operands: [_, LocalVariable { Type: { } pairType } pairSource] } pairLoad]
                    && ProvenFrameCopy(method, instructions, local, pairLoad, pairSource, pairType) is { } proven)
                {
                    if (!ValueUsesOnly(instructions, local, proven)) continue;
                    local.Type = pairType;
                    grew = true;
                    count++;
                    continue;
                }
                foreach (var write in writes)
                {
                    if (write is not { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, LocalVariable source] } || ReferenceEquals(source, local)
                        || write.NativeWriteSize != 0 && (source.Type is not { } slotType || !ProvenSlotCopy(method, write, slotType)))
                    { ok = false; break; }
                    if (source.Type == null && defs.ContainsKey(source)) continue;
                    var type = source.Type;
                    if (type is not { IsValueType: true, IsEnumType: false } || TypeSizes.IsScalarValueType(type) || type.HasAnyGenericParameters()
                        || type is PointerTypeAnalysisContext or ByRefTypeAnalysisContext or GenericParameterTypeAnalysisContext) { ok = false; break; }
                    if (agreed == null) agreed = type;
                    else if (!ReferenceEquals(agreed, type) && agreed.FullName != type.FullName) { ok = false; break; }
                }
                if (!ok || agreed == null || !ValueUsesOnly(instructions, local, pairStore)) continue;
                local.Type = agreed;
                grew = true;
                count++;
            }
            if (!grew) break;
        }
        return count;
    }

    private static bool ValueUsesOnly(List<Instruction> instructions, LocalVariable local, Instruction? pairStore)
    {
        foreach (var i in instructions)
            for (var n = 0; n < i.Operands.Count; n++)
            {
                var operand = i.Operands[n];
                var isCall = i.OpCode is OpCode.Call or OpCode.CallVoid;
                if (n == (i.OpCode == OpCode.Call ? 1 : 0) && ReferenceEquals(operand, i.Destination) && operand is LocalVariable) continue;
                if (operand is LocalVariable plain)
                {
                    if (!ReferenceEquals(plain, local)) continue;
                    if (i is { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0 } && n == 1 || ReferenceEquals(i, pairStore) && n == 1) continue;
                    if (isCall && n >= (i.OpCode == OpCode.Call ? 2 : 1)) continue;
                    if (i.OpCode == OpCode.Box && n == 2) continue;
                    if (i.OpCode == OpCode.Return) continue;
                    return false;
                }
                if (operand is AddressOf { Target: LocalVariable target } && ReferenceEquals(target, local) && isCall && n >= (i.OpCode == OpCode.Call ? 2 : 1)) continue;
                if (Mentions(operand, local)) return false;
            }
        return true;
    }

    // every read is a plain operand of a copy, a call argument / receiver, a return or a zero compare
    private static bool ReferenceUsesOnly(List<Instruction> instructions, LocalVariable local)
    {
        foreach (var i in instructions)
            for (var n = 0; n < i.Operands.Count; n++)
            {
                var operand = i.Operands[n];
                if (n == (i.OpCode == OpCode.Call ? 1 : 0) && ReferenceEquals(operand, i.Destination) && operand is LocalVariable) continue;
                if (operand is LocalVariable plain)
                {
                    if (!ReferenceEquals(plain, local)) continue;
                    if (i.OpCode is OpCode.Move or OpCode.Call or OpCode.CallVoid or OpCode.Return) continue;
                    if (i is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var a, var b] } && (a is Immediate { Value: 0 } || b is Immediate { Value: 0 })) continue;
                    return false;
                }
                if (Mentions(operand, local)) return false;
            }
        return true;
    }

    private static bool Mentions(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        MemoryOperand m => m.Base != null && Mentions(m.Base, local) || m.Index != null && Mentions(m.Index, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Mentions(f.Parent, local),
        AddressOf a => Mentions(a.Target, local),
        ArrayAccess a => a.Array is LocalVariable arr && ReferenceEquals(arr, local) || Mentions(a.Index, local),
        ArrayLength a => a.Array is LocalVariable len && ReferenceEquals(len, local),
        _ => false
    };

    // A struct copied frame to frame through registers: the lift keeps the first register's move as the copy (`v82 = v77`
    // [read 8], `v84 = v82` [write 8]) once the other pieces are gone (`ldp x9, x8, [sp, #0x10]; stp x9, x8, [sp]`; a 32-byte
    // ValueTuple as ldp / str / ldp / stp / str). It is the whole value only when the native code proves it: the local's one use
    // is the move into a local of the same struct, and a byte-level replay of the straight-line native code from the load (frame
    // loads / stores off sp, any other write kills a register; a call, branch, write-back, non-frame store or a frame read of the
    // destination before it is complete ends the proof unproven) leaves every byte of the destination (at the store of this
    // register) holding the same byte of the source (at its load). Returns that store.
    private static Instruction? ProvenFrameCopy(MethodAnalysisContext method, List<Instruction> instructions, LocalVariable local, Instruction load,
        LocalVariable source, TypeAnalysisContext type)
    {
        if (type is not { IsValueType: true, IsEnumType: false } || TypeSizes.IsScalarValueType(type) || type.HasAnyGenericParameters()
            || TypeSizes.UnboxedSize(type, 8) <= 8 || TypeSizes.UnboxedSize(type, 8) > 256 || ReferenceEquals(source, local)
            || method.AppContext.Binary is not LibCpp2IL.NintendoSwitch.NsoFile nso) return null;
        var size = (int)TypeSizes.UnboxedSize(type, 8);
        var uses = instructions.Where(i => !ReferenceEquals(i, load) && i.Operands.Any(o => Mentions(o, local))).ToList();
        if (uses is not [{ OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: > 0, Operands: [LocalVariable { Type: { } storeType } destination, LocalVariable read] } store]
            || !ReferenceEquals(read, local) || ReferenceEquals(destination, local)
            || !ReferenceEquals(storeType, type) && storeType.FullName != type.FullName
            || method.ControlFlowGraph?.Blocks.FirstOrDefault(b => b.Instructions.Contains(load)) is not { } block || !block.Instructions.Contains(store)
            || load.NativeAddress == 0 || store.NativeAddress <= load.NativeAddress || store.NativeAddress - load.NativeAddress > 256) return null;
        if (Decode(nso, load.NativeAddress) is not { } loadNative || !IsLoad(loadNative.Mnemonic) || Moved(loadNative) is not { } loaded
            || Decode(nso, store.NativeAddress) is not { } storeNative || !IsStore(storeNative.Mnemonic) || Moved(storeNative) is not { } stored) return null;
        var name = local.Register.Name;
        var sourceBase = loaded.Where(x => string.Equals(Reg(x.Register)!.Value.Name, name, System.StringComparison.OrdinalIgnoreCase)).Select(x => (int?)x.Offset).FirstOrDefault();
        var destinationBase = stored.Where(x => string.Equals(Reg(x.Register)!.Value.Name, name, System.StringComparison.OrdinalIgnoreCase)).Select(x => (int?)x.Offset).FirstOrDefault();
        if (sourceBase is not { } from || destinationBase is not { } to) return null;
        return Replay(nso, load.NativeAddress, load.NativeAddress, store.NativeAddress, size, to, from) ? store : null;
    }

    // The slot form (ParticleToCanvas.OnWillRenderCanvases: `v545 @ stack_-200 = v460` [write 8], a 64-byte Matrix4x4 built as
    // four ldp / stp pairs and passed by address to op_Multiply): the definition is the native store of the destination's first
    // piece. Proven by the same replay, started at the head of the straight-line run of blocks that ends in the definition's
    // block, with the destination at the lowest frame offset that store writes and the source where those bytes came from.
    private static bool ProvenSlotCopy(MethodAnalysisContext method, Instruction write, TypeAnalysisContext type)
    {
        if (type is not { IsValueType: true, IsEnumType: false } || TypeSizes.IsScalarValueType(type) || type.HasAnyGenericParameters()
            || TypeSizes.UnboxedSize(type, 8) <= 8 || TypeSizes.UnboxedSize(type, 8) > 256 || write.NativeAddress == 0
            || method.AppContext.Binary is not LibCpp2IL.NintendoSwitch.NsoFile nso
            || method.ControlFlowGraph?.Blocks.FirstOrDefault(b => b.Instructions.Contains(write)) is not { } block) return false;
        for (var hop = 0; hop < 4 && block.Predecessors is [{ Successors.Count: 1 } single] && !ReferenceEquals(single, block); hop++) block = single;
        var start = block.Instructions.Where(i => i.NativeAddress != 0).Select(i => i.NativeAddress).DefaultIfEmpty(write.NativeAddress).Min();
        if (start > write.NativeAddress || write.NativeAddress - start > 512) start = write.NativeAddress;
        return Replay(nso, start, write.NativeAddress, write.NativeAddress, (int)TypeSizes.UnboxedSize(type, 8), null, null);
    }

    private static Arm64Instruction? Decode(LibCpp2IL.NintendoSwitch.NsoFile nso, ulong address)
    {
        if (nso.ReadOnlyMappedData(address, 4) is not { } word) return null;
        try { return Disassembler.Disassemble(word, address, new Disassembler.Options(true, true, false)).Single(); }
        catch { return null; }
    }

    // Byte-level replay of straight-line native code from `start`: frame loads / stores off sp move byte origins (the frame byte a
    // value held at the window start); any other register write forgets that register. Before `def`, anything it cannot follow
    // (a call, a branch, a non-frame store, a write-back) restarts the window; from `def` on it ends the proof unproven, as does a
    // frame read of the destination before it is complete or a store into the source. Proven when, at or after `end`, every byte
    // of [to, to + size) holds the same byte of [from, from + size). With `to` null, the definition at `def` is a store: `to` is
    // the lowest frame offset it writes and `from` the origin of that byte.
    private static bool Replay(LibCpp2IL.NintendoSwitch.NsoFile nso, ulong start, ulong def, ulong end, int size, int? to, int? from)
    {
        var registers = new Dictionary<string, int[]>();
        var memory = new Dictionary<int, int>();
        for (var address = start; address < def + 256; address += 4)
        {
            var before = address < def;
            if (Decode(nso, address) is not { } n) return false;
            var followed = true;
            if (n.Mnemonic is Arm64Mnemonic.B or Arm64Mnemonic.BL or Arm64Mnemonic.BLR or Arm64Mnemonic.BR or Arm64Mnemonic.RET
                    or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ
                || n.MemIndexMode is Arm64MemoryIndexMode.PreIndex or Arm64MemoryIndexMode.PostIndex) followed = false;
            else if (n.Mnemonic.ToString().StartsWith("ST"))
            {
                if (!IsStore(n.Mnemonic) || Moved(n) is not { } writes) followed = false;
                else
                {
                    foreach (var (register, offset) in writes)
                    {
                        var (key, width) = Reg(register)!.Value;
                        registers.TryGetValue(key, out var value);
                        for (var b = 0; b < width; b++) memory[offset + b] = value != null && b < value.Length ? value[b] : -1;
                    }
                    if (address == def && to == null)
                    {
                        to = writes.Min(w => w.Offset);
                        if (!memory.TryGetValue(to.Value, out var origin) || origin < 0) return false;
                        from = origin;
                    }
                }
            }
            else if (IsLoad(n.Mnemonic) && Moved(n) is { } reads)
            {
                foreach (var (register, offset) in reads)
                {
                    var (key, width) = Reg(register)!.Value;
                    if (!before && to is { } t && offset < t + size && t < offset + width) return false;
                    var value = new int[width];
                    for (var b = 0; b < width; b++) value[b] = memory.TryGetValue(offset + b, out var origin) ? origin : offset + b;
                    registers[key] = value;
                }
            }
            else
            {
                if (n.Op0Kind == Arm64OperandKind.Register && Reg(n.Op0Reg) is { } d) registers.Remove(d.Name);
                if (n.Mnemonic is Arm64Mnemonic.LDP or Arm64Mnemonic.LDPSW && Reg(n.Op1Reg) is { } d2) registers.Remove(d2.Name);
            }
            if (!followed)
            {
                if (!before) return false;
                registers.Clear();
                memory.Clear();
                continue;
            }
            if (address == def && to == null) return false;
            if (address >= end && to is { } dst && from is { } src)
            {
                if (src < dst + size && dst < src + size) return false;
                if (memory.Keys.Any(k => k >= src && k < src + size)) return false;
                if (Enumerable.Range(0, size).All(b => memory.TryGetValue(dst + b, out var origin) && origin == src + b)) return true;
            }
        }
        return false;
    }

    private static (string Name, int Width)? Reg(Arm64Register r) => r switch
    {
        >= Arm64Register.X0 and <= Arm64Register.X30 => ("X" + (r - Arm64Register.X0), 8),
        >= Arm64Register.W0 and <= Arm64Register.W30 => ("X" + (r - Arm64Register.W0), 4),
        >= Arm64Register.V0 and <= Arm64Register.V31 => ("V" + (r - Arm64Register.V0), 16),
        >= Arm64Register.D0 and <= Arm64Register.D31 => ("V" + (r - Arm64Register.D0), 8),
        >= Arm64Register.S0 and <= Arm64Register.S31 => ("V" + (r - Arm64Register.S0), 4),
        _ => null
    };
    private static bool FrameOperand(Arm64Instruction n) => n.MemBase == Arm64Register.X31 && n.MemIndexMode == Arm64MemoryIndexMode.Offset
        && n.MemAddendReg == Arm64Register.INVALID;
    private static bool IsLoad(Arm64Mnemonic m) => m is Arm64Mnemonic.LDR or Arm64Mnemonic.LDUR or Arm64Mnemonic.LDP;
    private static bool IsStore(Arm64Mnemonic m) => m is Arm64Mnemonic.STR or Arm64Mnemonic.STUR or Arm64Mnemonic.STP;
    // the registers a frame load / store moves, with their frame offsets
    private static List<(Arm64Register Register, int Offset)>? Moved(Arm64Instruction n)
    {
        if (!FrameOperand(n)) return null;
        var first = Reg(n.Op0Reg);
        if (first == null) return null;
        var list = new List<(Arm64Register, int)> { (n.Op0Reg, (int)n.MemOffset) };
        if (n.Mnemonic is Arm64Mnemonic.LDP or Arm64Mnemonic.STP)
        {
            if (Reg(n.Op1Reg) is not { } second || second.Width != first.Value.Width) return null;
            list.Add((n.Op1Reg, (int)n.MemOffset + first.Value.Width));
        }
        return list;
    }
}
