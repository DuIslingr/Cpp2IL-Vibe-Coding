using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.Elf;

namespace Cpp2IL.Core.Analysis;

// Reassemble complete, byte-covered stack copies from a proven large return.
// A single vector load is NOT an assignment of the entire returned struct.
public static class WholeStackValueCopyRecovery
{

    public static int Run(MethodAnalysisContext method)
    {
        if (method.AppContext.InstructionSet is not NewArmV8InstructionSet) return 0;
        var graph = method.ControlFlowGraph!;
        if (graph.Instructions.Any(i => i.OpCode == OpCode.IndirectJump)) return 0;
        if(method.AppContext.InstructionSet.CallingConventionResolver is not Arm64CallingConventionResolver resolver)return 0;
        var changed = 0;
        foreach (var block in graph.Blocks.ToArray())
        foreach (var call in block.Instructions.ToArray())
        {
            if (call is not { OpCode: OpCode.Call, Operands: [Immediate address, Register storage, ..] }
                || !Offset(storage, out _) || !method.AppContext.MethodsByAddress.TryGetValue(address.UnsignedValue, out var targets)
                || targets.Count == 0) continue;
            var size = call.NativeReturnStorageSize>0?call.NativeReturnStorageSize:resolver.ReturnStorageSize(targets[0]);
            if (size is <= 16 or > 4096 || call.NativeReturnStorageSize<=0 && targets.Any(t => !resolver.ReturnsViaHiddenBuffer(t)
                    || resolver.HiddenReturnBufferRegister(t)?.Name != "X8"
                    || resolver.ReturnStorageSize(t) != size)) continue;
            // (BDSP fork) the returned type, for the fields a piecewise copy changes on the way (one type for folded callees)
            var returned = targets.All(t => TrivialConstructorRecovery.SameType(t.ReturnType, targets[0].ReturnType)) ? targets[0].ReturnType : null;
            if (Recover(graph, block, block.Instructions.IndexOf(call) + 1, storage, (int)size,
                slot=>method.AppContext.Binary is ElfFile elf&&elf.IsGlobalOffsetTableEntry(slot), returned)) changed++;
        }
        return changed;
    }

    public static bool Recover(ISILControlFlowGraph graph, Block firstBlock, int start, Register storage, int size)
        =>Recover(graph,firstBlock,start,storage,size,null);

    // One byte of a register or of stack memory, as far as the copy proof can tell: a byte of the source struct (its offset
    // inside it), a constant byte, or anything else.
    private readonly record struct ByteValue(byte Kind, int Value)
    {
        public static readonly ByteValue Unknown = new(0, 0);
        public static ByteValue Source(int offset) => new(1, offset);
        public static ByteValue Constant(int value) => new(2, value & 0xff);
    }

    // (BDSP fork) A byte-level model of the copy: registers hold bytes of the source struct (any width, any alignment: clang
    // copies SYSTEMDATA with ldur/stur x8 at +0x34, +0x3c, ...), constants, or shifted/zero-extended forms of them (a field set on
    // the way: `data.PenaltyTime.saveCount = 0` became `ldr w10, [src+0x1c]; lsl x10, x10, #32; str x10, [dst+0x18]`). When
    // every destination byte is written, the destination is the source struct with the bytes that differ forming whole scalar
    // fields of constant value: `dst = src; dst.f = c; ...`. Anything else - unknown bytes, a field half changed, a value moved
    // from elsewhere, a read of the destination while it is built - is not proven and stays as it was.
    public static bool Recover(ISILControlFlowGraph graph, Block firstBlock, int start, Register storage, int size,
        Func<ulong,bool>? readableGot, TypeAnalysisContext? type = null)
    {
        if (size is <= 0 or > 4096 || !Offset(storage, out var basis)) return false;
        var registers = new Dictionary<string, ByteValue[]>();
        var memory = new Dictionary<int, ByteValue>();
        var stores = new List<Instruction>();
        var reads = new List<(int Offset, int Width, Instruction At)>();
        var producers = new List<Instruction>();
        var visited = new HashSet<Block>();
        int? destination = null;
        var block = firstBlock;
        var scanned = 0;
        ByteValue[]? Bytes(IOperand operand) => operand switch
        {
            Register r when registers.TryGetValue(r.Name, out var held) => held,
            Immediate i => Enumerable.Range(0, 8).Select(k => ByteValue.Constant((int)(i.UnsignedValue >> (8 * k)))).ToArray(),
            _ => null
        };
        while (visited.Add(block))
        {
            for (var index = start; index < block.Instructions.Count && ++scanned <= 128; index++)
            {
                var instruction = block.Instructions[index];
                if (instruction.OpCode is OpCode.Nop or OpCode.Jump) continue;
                if (instruction.IsCall || instruction.Destination is not { } written) return false;
                if (written is Register slot && Offset(slot, out var target))
                {
                    // a store into stack memory
                    if (instruction.OpCode != OpCode.Move || instruction.Operands.Count != 2
                        || instruction.NativeWriteSize is not (1 or 2 or 4 or 8 or 16) || Bytes(instruction.Operands[1]) is not { } value
                        || value.Length < instruction.NativeWriteSize) return false;
                    var width = instruction.NativeWriteSize;
                    if ((long)target < (long)basis + size && (long)basis < (long)target + width) return false;   // the source changes
                    for (var k = 0; k < width; k++)
                    {
                        if (value[k].Kind == 0) return false;
                        if (value[k].Kind != 1) continue;
                        var proposed = target + k - value[k].Value;
                        destination ??= proposed;
                        if (destination != proposed) return false;
                    }
                    if (destination is not { } d || target < d || target + width > d + size) return false;
                    for (var k = 0; k < width; k++) memory[target + k] = value[k];
                    stores.Add(instruction);
                    if (memory.Count != size) continue;
                    // the destination is complete; nothing in the window may have read it while it was being built
                    if (reads.Any(r => r.Offset < d + size && d < r.Offset + r.Width
                            && block.Instructions.IndexOf(r.At) is var at && (at < 0 || at > block.Instructions.IndexOf(stores[0])))) return false;
                    if (!Rewrite(graph, block, index, storage, size, d, memory, stores, type)) return false;
                    // the arithmetic that only fed the replaced stores (lsl of a loaded field) goes too: DCE keeps conversions
                    for (var k = producers.Count - 1; k >= 0; k--)
                        if (producers[k].Destination is Register r && !LiveAfter(graph, producers[k], r.Name))
                        { producers[k].OpCode = OpCode.Nop; producers[k].SetOperands(); producers[k].NativeReadSize = 0; }
                    return true;
                }
                if (written is not Register register) return false;          // a store through a pointer: may alias anything
                var name = register.Name;
                registers.Remove(name);
                switch (instruction)
                {
                    case { OpCode: OpCode.Move, Operands: [_, Register source] } when Offset(source, out var offset):
                        if (instruction.NativeReadSize is not (1 or 2 or 4 or 8 or 16)) break;
                        reads.Add((offset, instruction.NativeReadSize, instruction));
                        var delta = (long)offset - basis;
                        if (delta < 0 || delta + instruction.NativeReadSize > size) break;
                        var loaded = new ByteValue[Math.Max(8, instruction.NativeReadSize)];
                        for (var k = 0; k < loaded.Length; k++)
                            loaded[k] = k < instruction.NativeReadSize ? ByteValue.Source((int)delta + k) : ByteValue.Unknown;
                        registers[name] = loaded;
                        break;
                    case { OpCode: OpCode.Move, Operands: [_, Register or Immediate] }:
                        if (Bytes(instruction.Operands[1]) is { } copied && instruction.NativeReadSize == 0) registers[name] = copied;
                        break;
                    case { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext to, TypeAnalysisContext from, var value] }
                        when to.FullName is "System.UInt64" or "System.Int64" && from.FullName is "System.UInt64" or "System.Int64":
                        if (Bytes(value) is { } converted) { registers[name] = converted; producers.Add(instruction); }
                        break;
                    case { OpCode: OpCode.ShiftLeft, Operands: [_, var value, Immediate { Value: var shift }] } when shift is > 0 and < 64 && shift % 8 == 0:
                        if (Bytes(value) is { Length: 8 } shifted)
                        {
                            registers[name] = Enumerable.Range(0, 8).Select(k => k < shift / 8 ? ByteValue.Constant(0) : shifted[k - (int)shift / 8]).ToArray();
                            producers.Add(instruction);
                        }
                        break;
                    case { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: null, Index: null, Scale: 0 } cell] }
                        when instruction.NativeReadSize == 8 && readableGot?.Invoke(unchecked((ulong)cell.Addend)) == true:
                        break;
                    default:
                        // any other register computation: its result is unknown; reading memory other than the stack might
                        // still be fine, but a load through a register base could read the destination - refuse those
                        if (stores.Count != 0 && instruction.Sources.Any(o => o is MemoryOperand)) return false;
                        break;
                }
            }
            if (scanned > 128 || stores.Count != 0 || block.Successors.Count != 1
                || block.Successors[0].Predecessors.Count != 1) return false;
            block = block.Successors[0]; start = 0;
        }
        return false;
    }

    // whether the register's value at this instruction can still be read: a read on some path before it is written again
    private static bool LiveAfter(ISILControlFlowGraph graph, Instruction at, string name)
    {
        Block? home = null; var position = -1;
        foreach (var candidate in graph.Blocks) { position = candidate.Instructions.IndexOf(at); if (position >= 0) { home = candidate; break; } }
        if (home == null) return true;
        var seen = new HashSet<Block>();
        var work = new Stack<(Block Block, int From)>();
        work.Push((home, position + 1));
        while (work.Count > 0)
        {
            var (block, from) = work.Pop();
            var killed = false;
            for (var k = from; k < block.Instructions.Count; k++)
            {
                var instruction = block.Instructions[k];
                if (Reads(instruction, name) || instruction.OpCode == OpCode.Return && instruction.Operands.Count == 0 && name is "X0" or "V0") return true;
                if (instruction.Destination is Register w && w.Name == name) { killed = true; break; }
            }
            if (killed) continue;
            if (block.Successors.Count == 0) continue;
            foreach (var next in block.Successors) if (seen.Add(next)) work.Push((next, 0));
        }
        return false;
    }

    private static bool Rewrite(ISILControlFlowGraph graph, Block block, int completing, Register storage, int size, int destination,
        Dictionary<int, ByteValue> memory, List<Instruction> stores, TypeAnalysisContext? type)
    {
        var fields = new List<(long Offset, int Width, IOperand Value)>();
        for (var b = 0; b < size;)
        {
            var value = memory[destination + b];
            if (value.Kind == 1 && value.Value == b) { b++; continue; }
            // a changed byte starts a whole scalar field of the struct, every byte of it a constant
            if (type is not { IsValueType: true } || type.HasAnyGenericParameters()
                || (type.Attributes & System.Reflection.TypeAttributes.LayoutMask) == System.Reflection.TypeAttributes.ExplicitLayout) return false;
            var proof = new LocalVariable("layout-proof", storage, type);
            (FieldAnalysisContext Field, int Width)? leaf = null;
            foreach (var width in new[] { 8, 4, 2, 1 })
                if (b + width <= size && NestedFieldAccess.Find(type, proof, b, width) is { } access && ChainOffset(access) == b
                    && TypeSizes.IsScalarValueType(access.Field.FieldType) && TypeSizes.UnboxedSize(access.Field.FieldType, 8) == width)
                { leaf = (access.Field, width); break; }
            if (leaf is not { } f) return false;
            ulong bits = 0;
            for (var k = 0; k < f.Width; k++)
            {
                var piece = memory[destination + b + k];
                if (piece.Kind != 2) return false;
                bits |= (ulong)piece.Value << (8 * k);
            }
            if (Decode(bits, f.Width, f.Field.FieldType) is not { } constant) return false;
            fields.Add((b, f.Width, constant));
            b += f.Width;
        }
        var whole = block.Instructions[completing];
        // (gap-memory r14, F7) every other frame slot INSIDE the destination that is read after the copy (PiaPluginSession.
        // GetConstantIdList: the result copied whole into sp+0x20, then `ldp x9, x8, [sp, #0x20]; ldr w8, [sp, #0x30]` read
        // sp+0x28 / sp+0x30 for the return buffer) is StackAnalyzer's own register, which only the replaced piece stores
        // defined: it would read its value from before the copy (the zeroing before the call). Define it from the copy's
        // source at its offset, at the one width all its loads use; a slot read any other way, at several widths or past the
        // end refuses the whole rewrite. Address-taken slots are the F4 case below.
        // Only for a destination whose address is never taken: through &dest a call writes the slots (a struct enumerator's
        // MoveNext(&e) sets e.current, which the later lane read must see - StackFieldRecovery folds those reads).
        var innerSlots = new List<(string Slot, int Inner, int Width)>();
        // (gap-memory r17, F13 half 2: NotificationEventInt.ExchangePtrToStruct) an address of the destination that is computed and
        // never used (`add x8, sp, #0x30` whose only use, &ev + 0x18, StackAnalyzer already resolved to its own slot) takes nothing
        // (2026-12-04 gap-boot) a destination whose address IS taken still has its inner slots defined when no read of them is
        // reachable from an instruction taking the address (FieldConnector.SetupOperation / SwitchingOperation: the Nullable<
        // LOCATION_WORK> return copied to the local, its hasValue byte at +0x14 read by `ldrb w8, [sp, #0x5c]` BEFORE
        // `add x0, sp, #0x48` hands &location to get_Value): no call can have written through &dest before that read
        var liveAddresses = LiveAddressInstructions(graph, SlotName(destination));
        var afterAddress = liveAddresses.Count == 0 ? null : ReachableFrom(graph, liveAddresses);
        for (var inner = 1; inner < size; inner++)
        {
            var slot = SlotName(destination + inner);
            if (AddressTaken(graph, slot) || !graph.Instructions.Any(i => Reads(i, slot)) || !LiveAfter(graph, whole, slot)) continue;
            if (afterAddress != null && graph.Instructions.Where(i => Reads(i, slot)).Any(afterAddress.Contains)) continue;
            var widths = new HashSet<int>();
            foreach (var reader in graph.Instructions.Where(i => Reads(i, slot)))
            {
                if (reader is not { OpCode: OpCode.Move, Operands: [Register, Register { Name: var read }] } || read != slot
                    || reader.NativeReadSize is not (1 or 2 or 4 or 8 or 16)) return false;
                widths.Add(reader.NativeReadSize);
            }
            if (widths.Count != 1 || inner + widths.First() > size) return false;
            innerSlots.Add((slot, inner, widths.First()));
        }
        var destinationRegister = new Register(null, SlotName(destination));
        whole.SetOperands(destinationRegister, storage);
        whole.NativeReadSize = whole.NativeWriteSize = 0;
        foreach (var obsolete in stores.Where(s => !ReferenceEquals(s, whole)))
        { obsolete.OpCode = OpCode.Nop; obsolete.SetOperands(); obsolete.NativeReadSize = obsolete.NativeWriteSize = 0; }
        var serial = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        block.Instructions.InsertRange(completing + 1, fields.Select(f => new Instruction(serial++, OpCode.Move,
            new MemoryOperand(destinationRegister, addend: f.Offset), f.Value) { NativeWriteSize = f.Width }));
        block.Instructions.InsertRange(completing + 1 + fields.Count, innerSlots.Select(f => new Instruction(serial++, OpCode.Move,
            new Register(null, f.Slot), new MemoryOperand(storage, addend: f.Inner)) { NativeReadSize = f.Width }));
        // (gap-verify F4) a frame slot inside the copy whose ADDRESS is taken on its own (`add x19, x8, #8; bl
        // OkurimonoIdFlagInit(ref data.receiveFlag)`) is StackAnalyzer's separate register, which the whole copy did not define:
        // the callee got the slot's older value (the zeroing before the copy: null). Define it from the copy's SOURCE (same bytes;
        // a read inside the destination would stop the later copy-back of the destination being recognised whole) - the field at
        // its offset, a whole 8-byte field starting exactly there - so the ref passes data.field's value and the reload after
        // the call reads what the callee wrote.
        if (type is { IsValueType: true } && !type.HasAnyGenericParameters()
            && (type.Attributes & System.Reflection.TypeAttributes.LayoutMask) != System.Reflection.TypeAttributes.ExplicitLayout)
        {
            var proof = new LocalVariable("layout-proof", storage, type);
            var defined = new List<Instruction>();
            for (var inner = 8; inner + 8 <= size; inner += 8)
            {
                var slot = SlotName(destination + inner);
                if (!AddressTaken(graph, slot)) continue;
                long width;
                // (gap-memory r17, F13 half 2) the slot is a struct FIELD of the copy whose address a call takes (&ev.stringParam,
                // a 16-byte CppArray { int count; IntPtr ptr }, the receiver of ToStr): all of the field's bytes
                if (OuterFieldAt(type, inner) is { } outer && outer > 8 && inner + outer <= size) width = outer;
                else if (NestedFieldAccess.Find(type, proof, inner, 8) is { } access && ChainOffset(access) == inner
                    && (access.Field.FieldType.IsValueType ? TypeSizes.UnboxedSize(access.Field.FieldType, 8) : 8) == 8) width = 8;
                else continue;
                if (width != 8 && width != 16) continue;
                defined.Add(new Instruction(serial++, OpCode.Move, new Register(null, slot), new MemoryOperand(storage, addend: inner))
                    { NativeReadSize = (int)width });
            }
            block.Instructions.InsertRange(completing + 1 + fields.Count + innerSlots.Count, defined);
        }
        return true;
    }

    // the size of the outermost field of a (non-generic) struct starting exactly at `offset` (a nested struct field: its whole size)
    private static long? OuterFieldAt(TypeAnalysisContext type, long offset, int depth = 0)
    {
        if (depth > 6 || type.HasAnyGenericParameters() || type is GenericInstanceTypeAnalysisContext) return null;
        foreach (var f in type.Fields)
        {
            if (f.IsStatic || (f.Attributes & System.Reflection.FieldAttributes.Literal) != 0) continue;
            var ft = f.FieldType;
            var size = !ft.IsValueType ? 8 : TypeSizes.UnboxedSize(ft.IsEnumType ? ft.EnumUnderlyingType ?? ft : ft, 8);
            if (size <= 0 || offset < f.Offset || offset >= f.Offset + size) continue;
            if (offset == f.Offset) return size;
            return ft.IsValueType && !ft.IsEnumType && !TypeSizes.IsScalarValueType(ft) ? OuterFieldAt(ft, offset - f.Offset, depth + 1) : null;
        }
        return null;
    }

    // every instruction strictly after one of `from` on some path (the rest of its block, then every block reachable from it)
    private static HashSet<Instruction> ReachableFrom(ISILControlFlowGraph graph, List<Instruction> from)
    {
        var result = new HashSet<Instruction>();
        var seen = new HashSet<Block>();
        var work = new Stack<Block>();
        foreach (var block in graph.Blocks)
        foreach (var start in from)
        {
            var at = block.Instructions.IndexOf(start);
            if (at < 0) continue;
            for (var k = at + 1; k < block.Instructions.Count; k++) result.Add(block.Instructions[k]);
            foreach (var next in block.Successors) work.Push(next);
        }
        while (work.TryPop(out var block))
        {
            if (!seen.Add(block)) continue;
            foreach (var i in block.Instructions) result.Add(i);
            foreach (var next in block.Successors) work.Push(next);
        }
        return result;
    }

    // the instructions taking an address of the slot that something uses: a `Move r, &slot` whose register is overwritten in its
    // block before any read of it (and is not read by the instructions between) takes nothing
    private static List<Instruction> LiveAddressInstructions(ISILControlFlowGraph graph, string slot)
    {
        var live = new List<Instruction>();
        foreach (var block in graph.Blocks)
        for (var n = 0; n < block.Instructions.Count; n++)
        {
            var i = block.Instructions[n];
            if (!i.Operands.Any(o => o is AddressOf { Target: Register { Name: var t } } && t == slot)) continue;
            if (i is not { OpCode: OpCode.Move, Operands: [Register { Name: var held }, AddressOf] }) { live.Add(i); continue; }
            var dead = false;
            for (var m = n + 1; m < block.Instructions.Count; m++)
            {
                var later = block.Instructions[m];
                bool Mentions(IOperand o) => o is Register { Name: var r } && r == held || o is MemoryOperand mo && (mo.Base is Register { Name: var b } && b == held || mo.Index is Register { Name: var x } && x == held);
                var operands = later.Operands.ToList();
                var writes = operands.Count > 0 && later.Destination is Register { Name: var d } && d == held;
                if (operands.Skip(writes ? 1 : 0).Any(Mentions)) break;
                if (writes) { dead = true; break; }
                if (later.IsCall && held.Length is 2 or 3 && held[0] == 'X' && int.TryParse(held.AsSpan(1), out var number) && number <= 17)
                { dead = true; break; }
            }
            if (!dead) live.Add(i);
        }
        return live;
    }

    private static bool AddressTaken(ISILControlFlowGraph graph, string slot)
        => graph.Instructions.Any(i => i.Operands.Any(o => o is AddressOf { Target: Register { Name: var n } } && n == slot));

    private static long ChainOffset(FieldReference access)
    {
        long total = 0;
        for (var link = access; link != null; link = link.Parent) total += link.Offset;
        return total;
    }

    private static IOperand? Decode(ulong bits, int width, TypeAnalysisContext fieldType)
    {
        var type = fieldType.IsEnumType ? fieldType.EnumUnderlyingType : fieldType;
        if (type == null) return null;
        return type.FullName switch
        {
            "System.Boolean" when bits <= 1 => new Immediate((long)bits),
            "System.SByte" => new Immediate(unchecked((sbyte)bits)),
            "System.Int16" => new Immediate(unchecked((short)bits)),
            "System.Int32" => new Immediate(unchecked((int)bits)),
            "System.Byte" or "System.Char" or "System.UInt16" or "System.UInt32" or "System.Int64" or "System.UInt64"
                or "System.IntPtr" or "System.UIntPtr" => new Immediate(unchecked((long)bits)),
            // (gap-verify r2, shape F) any finite float constant field written on the way (DendouiriWork.SetReturnPlayerPosition:
            // TownMapLocation.posX/Y/Z = -116, 1, 884 packed two per `stp x8, x9`); NaN payloads are not carried by the literal
            "System.Single" when !float.IsNaN(BitConverter.Int32BitsToSingle(unchecked((int)(uint)bits)))
                => new FloatLiteral(BitConverter.Int32BitsToSingle(unchecked((int)(uint)bits))),
            "System.Double" when !double.IsNaN(BitConverter.Int64BitsToDouble(unchecked((long)bits)))
                => new DoubleLiteral(BitConverter.Int64BitsToDouble(unchecked((long)bits))),
            _ => null
        };
    }

    private static bool Reads(Instruction instruction, string name) => instruction.Sources.Any(operand => operand switch
    {
        Register r => r.Name == name,
        AddressOf { Target: Register r } => r.Name == name,
        MemoryOperand m => m.Base is Register b && b.Name == name || m.Index is Register i && i.Name == name,
        _ => false
    }) || instruction.OpCode == OpCode.Throw && instruction.Operands.Any(o => o is Register r && r.Name == name);

    private static bool Offset(Register register, out int offset)
    {
        offset = 0;
        if (!register.Name.StartsWith("stack_", StringComparison.Ordinal)) return false;
        var value = register.Name.Substring(6); var negative = value.StartsWith("-", StringComparison.Ordinal);
        if (negative) value = value.Substring(1);
        if (!int.TryParse(value, NumberStyles.AllowHexSpecifier, CultureInfo.InvariantCulture, out var magnitude) || magnitude < 0) return false;
        offset = negative ? -magnitude : magnitude; return true;
    }

    private static string SlotName(int offset) => offset < 0 ? "stack_-" + (-offset).ToString("X") : "stack_" + offset.ToString("X");
}
