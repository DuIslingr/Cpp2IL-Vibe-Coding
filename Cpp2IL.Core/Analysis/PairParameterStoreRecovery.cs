using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-calls r15) A 9..16-byte struct parameter arrives in two X registers (AAPCS64: X[n] = bytes 0..7, X[n+1] = bytes 8..15).
// Stored or spilled as its two register halves - `stp x2, x3, [sp]` (UgNetworkManager.SetPlayerNameData's NetPlayerName,
// re-read byte by byte after CheckNGTrainerName(ref [sp])), `str x1, [x0, #0x30]; str w2, [x0, #0x38]` (a Nullable<Vector2>
// parameter into this._anchorPos), `str x20, [x0, #0x558]; str w19, [x0, #0x560]` (PlayerWork.set_unionSaveData's {bool, int,
// float}) - the two stores are the whole parameter written at once: `target = parameter`. Lifted half by half, the halves were
// 8-byte integers (the packed low half read back as a byte kept the next field's bits; the upper half's store into a field's
// middle had no field at all). Proven only from the native stores: one block, the low half an unmodified entry copy of X[n]
// stored 8 bytes wide at [B + a], the high half one of X[n+1] stored at [B + a + 8] exactly as wide as the struct's rest (a frame
// slot may take the whole 8-byte register: the spill's padding), the same base B and nothing written, called or stored between.
// Runs before Arm64HfaRecovery projects the pair's halves, so the entry copies are the entry registers themselves.
public static class PairParameterStoreRecovery
{
    public static bool Run(MethodAnalysisContext method, IOperand[] incoming)
    {
        if (method.ControlFlowGraph is not { } graph) return false;
        var pairs = Candidates(method, incoming).ToList();
        if (pairs.Count == 0) return false;
        var trace = Environment.GetEnvironmentVariable("CPP2IL_TRACE_ANALYSIS_RVAS")?.Contains(method.UnderlyingPointer.ToString("X")) == true;
        var changed = false;
        foreach (var block in graph.Blocks)
            for (var i = 0; i < block.Instructions.Count; i++)
            {
                if (Store(block.Instructions[i]) is not { } low || low.Width != 8) continue;
                foreach (var (operand, type, first, size) in pairs)
                {
                    if (Arm64HfaRecovery.EntryCopyOfAt(block, i, low.Value) != "X" + first) continue;
                    var j = Partner(block, i, low, first, size);
                    if (j < 0) continue;
                    // through a base: an object (a parameter, `this`, or what a call just returned) - not a computed element address
                    // (PlayerWork.SetItem: items[i] = item through madd x8, i, #12, array: its halves stay element lane stores)
                    if (low.Base != null && !ObjectBase(block, Math.Min(i, j), low.Base)) continue;
                    var at = Math.Min(i, j); var other = Math.Max(i, j);
                    IOperand target = low.Target is Register slot ? new Register(null, slot.Name)
                        : new MemoryOperand(((MemoryOperand)low.Target).Base, addend: ((MemoryOperand)low.Target).Addend);
                    // a frame slot: only when every other access of its bytes is a read of one whole field (or its address
                    // handed on whole) - those reads become the slot's fields; otherwise the halves stay as they were
                    List<(Instruction Read, MemoryOperand Field)>? reads = null;
                    if (low.Target is Register spill
                        && (reads = SlotFieldReads(graph, spill.Name, low.Offset, type, size, block.Instructions[i], block.Instructions[j])) == null)
                    {
                        if (trace) Console.Error.WriteLine($"Pair parameter spill not folded: {block.Instructions[i]} + {block.Instructions[j]} ({type.FullName})");
                        continue;
                    }
                    if (trace) Console.Error.WriteLine($"Pair parameter store: {block.Instructions[i]} + {block.Instructions[j]} -> {target} = {operand} ({type.FullName})");
                    foreach (var (read, field) in reads ?? []) read.SetOperand(1, field);
                    var removed = block.Instructions[other];
                    removed.OpCode = OpCode.Nop; removed.SetOperands(); removed.NativeReadSize = removed.NativeWriteSize = 0;
                    var kept = block.Instructions[at];
                    // a parameter held in a real register (a closed generic pair's X[n]): the stored register, an unmodified copy of it
                    // here (X[n] itself may be overwritten by then: CreateSlots b__2 stores x22 = X1 after a constructor call)
                    var value = operand.Name.StartsWith("pair_arg_", StringComparison.Ordinal) ? operand : new Register(null, low.Value);
                    kept.SetOperands(target, value); kept.NativeReadSize = 0;
                    // a frame slot takes the value whole (no width); through a base the struct's width finds the field it fills,
                    // nested ones included (PlayerWork.instance._saveData.unionSaveData)
                    kept.NativeWriteSize = target is MemoryOperand ? (int)size : 0;
                    changed = true;
                    break;
                }
            }
        return changed;
    }

    // (frame slot) the reads of the slot's bytes as fields of the slot's value: `x8 = [sp + a + 9]` (one byte) -> `x8 = [slot + 9]`,
    // the field there exactly as wide as the read. Null when any access of the bytes [a, a + size) other than the two half stores
    // is something else: a store, a read across fields or of a nested leaf, an address inside the value, any other use
    private static List<(Instruction, MemoryOperand)>? SlotFieldReads(ISILControlFlowGraph graph, string slot, long at, TypeAnalysisContext type, long size,
        Instruction lowStore, Instruction highStore)
    {
        var fields = TopFields(type);
        if (fields == null) return null;
        var reads = new List<(Instruction, MemoryOperand)>();
        bool Inside(IOperand operand, out long k)
        {
            k = 0;
            if (operand is not Register { Name: var name } || SlotOffset(name) is not { } offset) return false;
            k = offset - at;
            return k >= 0 && k < size;
        }
        bool Mentions(IOperand operand) => operand switch
        {
            Register => Inside(operand, out _),
            AddressOf a => Mentions(a.Target),
            MemoryOperand m => m.Base != null && Mentions(m.Base) || m.Index != null && Mentions(m.Index),
            _ => false,
        };
        foreach (var instruction in graph.Instructions)
        {
            if (ReferenceEquals(instruction, lowStore) || ReferenceEquals(instruction, highStore)) continue;
            for (var n = 0; n < instruction.Operands.Count; n++)
            {
                var operand = instruction.Operands[n];
                if (!Mentions(operand)) continue;
                // the value's address, whole (a ref argument, `&slot`)
                if (operand is AddressOf { Target: Register } whole && Inside(whole.Target, out var addressed) && addressed == 0 && n > 0 && !(n == 0 && instruction.Destination != null))
                    continue;
                // a read of exactly one field
                if (n == 1 && instruction is { OpCode: OpCode.Move, Operands.Count: 2, NativeReadSize: > 0 and var width, Destination: Register { Name: var to } }
                    && !to.StartsWith("stack_", StringComparison.Ordinal) && Inside(operand, out var k)
                    && fields.Any(f => f.Offset == k && f.Size == width))
                {
                    reads.Add((instruction, new MemoryOperand(new Register(null, slot), addend: k)));
                    continue;
                }
                return null;
            }
        }
        return reads;
    }

    // a struct's own fields (offset, size): references 8 bytes, value types their unboxed size; closed generics laid out per instance
    private static List<(long Offset, long Size)>? TopFields(TypeAnalysisContext type)
    {
        if (type is GenericInstanceTypeAnalysisContext)
            return ClosedGenericValueLayout.Fields(type, 8)?.Select(f => (f.Offset, f.Size)).ToList();
        var list = new List<(long, long)>();
        foreach (var field in type.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0))
        {
            if (field.Offset < 0 || field.FieldType.HasAnyGenericParameters()) return null;
            list.Add((field.Offset, field.FieldType.IsValueType ? TypeSizes.UnboxedSize(field.FieldType, 8) : 8));
        }
        return list;
    }

    // (a call ends its block: the walk goes on into a sole predecessor, up to four blocks back)
    private static bool ObjectBase(Block block, int index, string name)
    {
        if (Arm64HfaRecovery.EntryCopyOfAt(block, index, name) != null) return true;
        for (var depth = 0; depth < 4; depth++)
        {
            for (var k = index - 1; k >= 0; k--)
            {
                var instruction = block.Instructions[k];
                if (instruction.IsCall)
                {
                    if (instruction.Destination is Register { Name: var result } && result == name) return true;
                    // a callee-saved register (X19..X28) lives across the call
                    if (!(name.Length > 1 && name[0] == 'X' && int.TryParse(name.Substring(1), out var n) && n is >= 19 and <= 28)) return false;
                    continue;
                }
                if (instruction.Destination is Register { Name: var written } && written == name)
                {
                    // a reference loaded from memory (a field or an element of a reference array: ugOnlinePlayerDatas[i])
                    if (instruction is { OpCode: OpCode.Move, NativeReadSize: 8, Operands: [_, MemoryOperand { Base: Register { Name: var from } }] }
                        && !from.StartsWith("stack_", StringComparison.Ordinal)) return true;
                    if (instruction is not { OpCode: OpCode.Move, Operands: [_, Register { Name: var copied }] }) return false;
                    name = copied;
                }
            }
            if (block.Predecessors.Count != 1) return false;
            block = block.Predecessors[0];
            index = block.Instructions.Count;
        }
        return false;
    }

    private sealed record StoreShape(IOperand Target, string? Base, long Offset, int Width, string Value);

    // a store of a register: into a frame slot (`stack_<a>`, Base null) or through a register base
    private static StoreShape? Store(Instruction instruction)
    {
        if (instruction is not { OpCode: OpCode.Move, Operands: [var target, Register { Name: var value }], NativeWriteSize: > 0 and var width }
            || !value.StartsWith('X')) return null;
        if (target is Register slot && SlotOffset(slot.Name) is { } offset) return new StoreShape(slot, null, offset, width, value);
        if (target is MemoryOperand { Base: Register { Name: var b }, Index: null } memory && !b.StartsWith("stack_", StringComparison.Ordinal))
            return new StoreShape(memory, b, memory.Addend, width, value);
        return null;
    }

    // the store of X[first+1]'s entry value right after the right bytes, adjacent to the low half's store (only register moves
    // or arithmetic that writes neither the base nor a stored register in between)
    private static int Partner(Block block, int i, StoreShape low, int first, long size)
    {
        var rest = size - 8;
        for (var direction = -1; direction <= 1; direction += 2)
            for (var j = i + direction; j >= 0 && j < block.Instructions.Count && Math.Abs(j - i) <= 4; j += direction)
            {
                var candidate = block.Instructions[j];
                if (Store(candidate) is { } high && high.Base == low.Base && high.Offset == low.Offset + 8
                    && (high.Width == rest || low.Base == null && high.Width == 8 && rest is > 0 and < 8)
                    && Arm64HfaRecovery.EntryCopyOfAt(block, j, high.Value) == "X" + (first + 1))
                {
                    // nothing between the two writes the base or the stored registers, calls, or touches memory
                    var from = Math.Min(i, j) + 1; var to = Math.Max(i, j);
                    var clean = true;
                    for (var k = from; k < to && clean; k++)
                    {
                        var between = block.Instructions[k];
                        if (between.IsCall || between.OpCode is not (OpCode.Move or OpCode.Nop) || between.NativeWriteSize > 0 || between.NativeReadSize > 0
                            || between.Operands.Any(o => o is MemoryOperand)
                            || between.Destination is Register { Name: var d } && (d == low.Base || d == low.Value || d == high.Value || d.StartsWith("stack_", StringComparison.Ordinal)))
                            clean = false;
                    }
                    if (clean) return j;
                    // (gap-verify r4) a frame slot may still pair by the looser rule below
                    if (low.Base != null) return -1;
                    goto Far;
                }
                if (candidate.IsCall || candidate.Destination is MemoryOperand || candidate.Destination is Register { Name: var w } && (w == low.Base || w.StartsWith("stack_", StringComparison.Ordinal)))
                    break;
            }
        // (gap-verify r4) a frame slot whose high half the prologue stores early, paired with a callee-saved register save
        // (`stp x2, x23, [sp, #0x18]` ... `str x1, [sp, #0x10]`: AkEventPlayable.CreatePlayable's PlayableGraph, its m_Version
        // was lost and GetResolver(&graph) saw version 0): farther apart, when nothing between calls, touches the slot's bytes or
        // touches the slot's bytes (other frame stores, register copies and memory reads are fine)
        Far:
        if (low.Base == null)
            for (var direction = -1; direction <= 1; direction += 2)
                for (var j = i + direction; j >= 0 && j < block.Instructions.Count && Math.Abs(j - i) <= 32; j += direction)
                {
                    var candidate = block.Instructions[j];
                    if (Store(candidate) is { Base: null } high && high.Offset == low.Offset + 8
                        && (high.Width == rest || high.Width == 8 && rest is > 0 and < 8)
                        && Arm64HfaRecovery.EntryCopyOfAt(block, j, high.Value) == "X" + (first + 1))
                    {
                        var from = Math.Min(i, j) + 1; var to = Math.Max(i, j);
                        for (var k = from; k < to; k++)
                        {
                            var between = block.Instructions[k];
                            // (a stored register rewritten after its own store is fine: each store's value is checked to be the
                            // entry copy at that store - SetupLayout: `str x23, [sp]; adrp x23, ..; ldrb w8, [x23, ..]; str w22, [sp, #8]`)
                            if (between.IsCall || between.OpCode == OpCode.IndirectCall || between.Operands.Any(o => TouchesSlot(o, low.Offset, size)))
                                return -1;
                        }
                        return j;
                    }
                    if (candidate.IsCall || candidate.Operands.Any(o => TouchesSlot(o, low.Offset, size))) break;
                }
        return -1;
    }

    private static bool TouchesSlot(IOperand operand, long start, long size)
    {
        static bool In(string name, long start, long size) => SlotOffset(name) is { } k && k < start + size && k + 8 > start;
        return operand switch
        {
            Register r => In(r.Name, start, size),
            AddressOf { Target: Register t } => In(t.Name, start, size),
            MemoryOperand { Base: Register b } => In(b.Name, start, size),
            _ => false,
        };
    }

    // the method's pair parameters: (operand, type, first X register, size). A closed generic struct of 9..16 bytes that is no
    // HFA (Nullable<Vector2>) travels in a pair too, but ResolveForManaged gives it one register X[n]: only taken when no other
    // parameter uses X[n+1]
    private static IEnumerable<(Register Operand, TypeAnalysisContext Type, int First, long Size)> Candidates(MethodAnalysisContext method, IOperand[] incoming)
    {
        var integer = method.IsStatic ? 0 : 1;
        for (var p = 0; p < method.Parameters.Count && integer < 8; p++)
        {
            var type = method.Parameters[p].ParameterType;
            var ordinal = p + (method.IsStatic ? 0 : 1);
            if (incoming.Length <= ordinal) yield break;
            if (Arm64CallingConventionResolver.PairSize(type, generic: true) is var pairSize and > 0)
            {
                if (incoming[ordinal] is Register { Name: var name } storage && name.StartsWith("pair_arg_", StringComparison.Ordinal))
                {
                    yield return (storage, type, integer, pairSize);
                    integer += 2;
                }
                else integer = 8;
            }
            else if (incoming[ordinal] is Register { Name: var single } register && single == "X" + integer)
            {
                if (type is GenericInstanceTypeAnalysisContext && type.IsValueType && Arm64HfaLayout.Fields(type) == null
                    && ClosedGenericValueLayout.TryGet(type, 8) is { Size: >= 9 and <= 16 } layout
                    // (the trailing MethodInfo operand is no parameter: ResolveForManaged put it in X[n+1] for want of the pair)
                    && !incoming.Take(incoming.Length - 1).Any(o => o is Register { Name: var other } && other == "X" + (integer + 1)))
                    yield return (register, type, integer, layout.Size);
                // (gap-verify r4) such a struct occupies X[n] and X[n+1] (the resolver no longer gives X[n+1] to the next parameter)
                integer += Arm64CallingConventionResolver.GenericCallSitePair(type) ? 2 : 1;
            }
        }
    }

    private static long? SlotOffset(string name)
    {
        if (!name.StartsWith("stack_", StringComparison.Ordinal)) return null;
        var text = name.Substring(6); var negative = text.StartsWith("-", StringComparison.Ordinal);
        if (negative) text = text.Substring(1);
        return long.TryParse(text, System.Globalization.NumberStyles.AllowHexSpecifier, System.Globalization.CultureInfo.InvariantCulture, out var value) ? negative ? -value : value : null;
    }
}
