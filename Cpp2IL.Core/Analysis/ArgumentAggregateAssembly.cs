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

    private sealed record Region(Register Slot, int Base, TypeAnalysisContext Type, int Size);

    public static bool Run(MethodAnalysisContext method, Block block, Instruction call, Register storage, TypeAnalysisContext type)
    {
        if (method.AppContext.InstructionSet.CallingConventionResolver is not Arm64CallingConventionResolver resolver
            || !Offset(storage, out var destination) || type.HasAnyGenericParameters()) return false;
        var size = (int)TypeSizes.UnboxedSize(type, 8);
        if (size is <= 8 or > 4096) return false;
        // the straight-line run that ends with the call
        var chain = new List<Block> { block };
        for (var current = block; chain.Count < 16 && current.Predecessors.Count == 1 && current.Predecessors[0].Successors.Count == 1;)
        {
            current = current.Predecessors[0];
            if (chain.Contains(current)) break;
            chain.Insert(0, current);
        }
        var copies = NativeStructCopyRecovery.CopyAddresses();
        var regions = new List<Region>();
        var memory = new Dictionary<int, Byte>();
        var registers = new Dictionary<string, Byte[]>();
        var addresses = new Dictionary<string, int>();
        var lastWholeWrite = (Instruction?)null;
        void Clobber(string name) { registers.Remove(name); addresses.Remove(name); }
        void Write(int at, IReadOnlyList<Byte> bytes) { for (var k = 0; k < bytes.Count; k++) memory[at + k] = bytes[k]; }
        Byte[] Read(int at, int width) => Enumerable.Range(0, width).Select(k => memory.TryGetValue(at + k, out var b) ? b : Byte.Unknown).ToArray();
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
        foreach (var current in chain)
        {
            var end = ReferenceEquals(current, block) ? current.Instructions.IndexOf(call) : current.Instructions.Count;
            for (var index = 0; index < end; index++)
            {
                var instruction = current.Instructions[index];
                if (instruction.OpCode is OpCode.Nop or OpCode.Jump or OpCode.ConditionalJump) continue;
                if (instruction.IsCall)
                {
                    if (!Call(method, resolver, instruction, copies, regions, memory, registers, addresses, StackAddress, Read, Write, NewRegion)) memory.Clear();
                    foreach (var volatileName in registers.Keys.Concat(addresses.Keys).Where(Volatile).ToList()) Clobber(volatileName);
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
                        else memory.Clear();
                        continue;
                    }
                    Write(at, Bytes(value, registers, instruction.NativeWriteSize));
                    continue;
                }
                if (written is MemoryOperand { Index: null } target)
                {
                    // a store through an address: into the stack when the base is a stack slot or holds a stack address
                    int? baseAddress = target.Base is Register b && Offset(b, out var direct) ? direct : target.Base != null ? StackAddress(target.Base) : null;
                    if (baseAddress is { } address && instruction.NativeWriteSize > 0)
                        Write(address + (int)target.Addend, Bytes(instruction.Operands[1], registers, instruction.NativeWriteSize));
                    else if (baseAddress != null) memory.Clear();
                    continue;
                }
                if (written is not Register register) { memory.Clear(); continue; }
                var name = register.Name;
                var operandValue = instruction.Operands.Count > 1 ? instruction.Operands[1] : null;
                Byte[]? produced = null; int? addressValue = null;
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
                        break;
                    case { OpCode: OpCode.Move, Operands: [_, Immediate] }:
                        produced = Bytes(operandValue!, registers, 8); break;
                    case { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Index: null } load] }:
                        int? loadBase = load.Base is Register lb && Offset(lb, out var d2) ? d2 : load.Base != null ? StackAddress(load.Base) : null;
                        if (loadBase is { } la && instruction.NativeReadSize is 1 or 2 or 4 or 8 or 16)
                            produced = Read(la + (int)load.Addend, instruction.NativeReadSize).Concat(Enumerable.Repeat(Byte.Unknown, Math.Max(0, 8 - instruction.NativeReadSize))).ToArray();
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
            }
        }
        // the copy, as it is when the call is made
        var copy = Read(destination, size);
        if (copy.Any(b => b.Region == -2)) return false;
        // the base: the region of the parameter's type that the most bytes come from, at their own offsets
        var candidates = regions.Select((r, i) => (Region: r, Index: i, Count: copy.Where((b, k) => b.Region == i && b.Offset == k).Count()))
            .Where(c => TrivialConstructorRecovery.SameType(c.Region.Type, type) && c.Count > 0 && c.Region.Base != destination).OrderByDescending(c => c.Count).ToList();
        var baseRegion = candidates.Count > 0 ? candidates[0].Index : -1;
        // or a struct field of another value, read whole: every byte comes from region r at one constant shift c, and r's type
        // has a field of the parameter's type at c (SetTime(ref data.SaveTime): the slice is SYSTEMDATA.SaveTime)
        if (baseRegion < 0 && copy[0].Region >= 0 && copy.Select((b, k) => b.Region == copy[0].Region && b.Offset == copy[0].Offset + k).All(x => x)
            && regions[copy[0].Region] is var whole && copy[0].Offset + size <= whole.Size
            && FieldsAt(whole.Type, new LocalVariable("layout-proof", whole.Slot, whole.Type), copy[0].Offset, method)
                .Any(f => f.Width == size && TrivialConstructorRecovery.SameType(f.Type, type))
            && Read(whole.Base, whole.Size).Select((b, k) => b == new Byte(copy[0].Region, k)).All(x => x)
            && !(whole.Base < destination + size && destination < whole.Base + whole.Size))
        {
            block.Instructions.Insert(block.Instructions.IndexOf(call), new Instruction(-1, OpCode.Move, storage,
                new MemoryOperand(whole.Slot, addend: copy[0].Offset)) { NativeReadSize = size });
            return true;
        }
        bool Intact(int region) => Read(regions[region].Base, regions[region].Size).Select((b, k) => b == new Byte(region, k)).All(x => x)
            && !(regions[region].Base < destination + size && destination < regions[region].Base + regions[region].Size);
        if (baseRegion >= 0 && !Intact(baseRegion)) return false;
        var proof = new LocalVariable("layout-proof", storage, type);
        var assignments = new List<(int Offset, int Width, IOperand Value)>();
        for (var k = 0; k < size;)
        {
            if (baseRegion >= 0 && copy[k].Region == baseRegion && copy[k].Offset == k) { k++; continue; }
            var matched = false;
            // the outermost field starting at k whose bytes are one whole value: another region of its type, or a constant
            foreach (var (fieldType, width) in FieldsAt(type, proof, k, method))
            {
                if (k + width > size) continue;
                var bytes = copy.Skip(k).Take(width).ToArray();
                if (bytes[0].Region >= 0 && bytes[0].Offset == 0 && regions[bytes[0].Region] is var r && r.Size == width
                    && TrivialConstructorRecovery.SameType(r.Type, fieldType) && bytes.Select((b, j) => b == new Byte(bytes[0].Region, j)).All(x => x)
                    && Intact(bytes[0].Region))
                {
                    assignments.Add((k, width, r.Slot)); k += width; matched = true; break;
                }
                if (bytes.All(b => b.Region == -1) && TypeSizes.IsScalarValueType(fieldType) && width <= 8
                    && Decode(bytes.Select((b, j) => (ulong)b.Offset << (8 * j)).Aggregate(0UL, (x, y) => x | y), fieldType) is { } constant)
                {
                    assignments.Add((k, width, constant)); k += width; matched = true; break;
                }
            }
            if (!matched)
            {
                // padding: a byte no field covers is not part of the value
                if (FieldsAt(type, proof, k, method).Count == 0 && !Covered(type, proof, k, method)) { k++; continue; }
                return false;
            }
        }
        if (baseRegion < 0 && assignments.Count == 0) return false;
        // nothing new: the copy is already a whole move of the base
        if (assignments.Count == 0 && lastWholeWrite is { Operands: [Register lastTarget, Register lastSource] }
            && lastTarget.Name == storage.Name && baseRegion >= 0 && lastSource.Name == regions[baseRegion].Slot.Name) return false;
        var at2 = block.Instructions.IndexOf(call);
        var emitted = new List<Instruction>
        {
            new(-1, OpCode.Move, storage, baseRegion >= 0 ? regions[baseRegion].Slot : new DefaultStructValue(type))
        };
        emitted.AddRange(assignments.Select(a => new Instruction(-1, OpCode.Move, new MemoryOperand(storage, addend: a.Offset), a.Value) { NativeWriteSize = a.Width }));
        block.Instructions.InsertRange(at2, emitted);
        return true;
    }

    private static bool Call(MethodAnalysisContext method, Arm64CallingConventionResolver resolver, Instruction call, HashSet<ulong> copies,
        List<Region> regions, Dictionary<int, Byte> memory, Dictionary<string, Byte[]> registers, Dictionary<string, int> addresses,
        Func<IOperand, int?> stackAddress, Func<int, int, Byte[]> read, Action<int, IReadOnlyList<Byte>> write,
        Action<Register, int, TypeAnalysisContext, int> newRegion)
    {
        if (call.Operands[0] is not Immediate target) return !call.Operands.Any(o => stackAddress(o) != null);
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
        if (!method.AppContext.MethodsByAddress.TryGetValue(target.UnsignedValue, out var targets) || targets.Count == 0)
            return !call.Operands.Skip(1).Any(o => stackAddress(o) != null);
        var callee = NewArmV8InstructionSet.RepresentativeCallee(targets);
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
        if (!callee.IsStatic && managed.Length > 0 && managed[0] is Register { Name: var receiver } && stackAddress(new Register(null, receiver)) != null)
            return false;   // a struct method's receiver: it may write anything of it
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
