using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) `return GetX(i);` where GetX returns `ref T` and T comes back through the hidden buffer (X8): clang copies the
// referenced struct into the buffer in 8/16-byte pieces that cross field boundaries (ContestWork.GetSelectCapsuleData:
// ldp x10, x8, [x0, #8]; ldr x9, [x0]; stp x9, x10, [x19]; str x8, [x19, #0x10]) - lifted as stores of partial fields, the
// reference itself was returned ("stores M into V"). When, between the call and the RET, every byte of the buffer is written
// with the byte at the same offset of the referenced struct and nothing else happens (no call, no other store), the method
// returns the dereferenced value: X0 = *ref before the RET, the piece stores go. Before SSA, before the pieces are typed.
public static class ByRefReturnCopyRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.AppContext.InstructionSet is not NewArmV8InstructionSet || method.ControlFlowGraph is not { } graph
            || method.AppContext.InstructionSet.CallingConventionResolver is not Arm64CallingConventionResolver resolver
            || resolver.HiddenReturnBufferRegister(method) is not { Name: "X8" }
            || method.ReturnType is not { IsValueType: true } returned || returned.IsEnumType || returned.HasAnyGenericParameters()) return 0;
        var size = returned is GenericInstanceTypeAnalysisContext
            ? ClosedGenericValueLayout.TryGet(returned, 8)?.Size ?? 0 : TypeSizes.UnboxedSize(returned, 8);
        if (size is <= 16 or > 512) return 0;
        var count = 0;
        // (gap-typetail) the same copy from ANY base pointer, in the returning block itself: `return arr[i]` of a 116-byte struct
        // (SkyColorSettings.GetProperty: ldp/ldr from [x9 + 0x20 ...], stp/str to [x8 ...], ret)
        foreach (var block in graph.Blocks.ToArray())
            if (block.Instructions.FindIndex(i => i.OpCode == OpCode.Return) is var ret and >= 0 && RecoverBlockCopy(graph, block, ret, (int)size)) count++;
        foreach (var block in graph.Blocks.ToArray())
            for (var index = 0; index < block.Instructions.Count; index++)
            {
                var call = block.Instructions[index];
                if (call is not { OpCode: OpCode.Call, Operands: [Immediate address, Register { Name: "X0" }, ..] }
                    || !method.AppContext.MethodsByAddress.TryGetValue(address.UnsignedValue, out var targets) || targets.Count == 0
                    || !targets.All(t => t.ReturnType is ByRefTypeAnalysisContext { ElementType: var element }
                        && TrivialConstructorRecovery.SameType(element, returned))) continue;
                if (Recover(graph, block, index, (int)size)) count++;
            }
        return count;
    }

    private static bool Recover(ISILControlFlowGraph graph, Block start, int callIndex, int size)
    {
        var pointers = new HashSet<string> { "X0" };
        var bytes = new Dictionary<string, int[]>();          // register -> source offset of each byte (-1 unknown)
        var covered = new bool[size];
        var stores = new List<Instruction>();
        var block = start; var from = callIndex + 1;
        var visited = new HashSet<Block>();
        var scanned = 0;
        while (visited.Add(block))
        {
            for (var i = from; i < block.Instructions.Count && ++scanned <= 96; i++)
            {
                var instruction = block.Instructions[i];
                if (instruction.OpCode is OpCode.Nop or OpCode.Jump) continue;
                if (instruction.OpCode == OpCode.Return)
                {
                    if (covered.Any(c => !c) || pointers.Count == 0) return false;
                    foreach (var store in stores) { store.OpCode = OpCode.Nop; store.SetOperands(); store.NativeReadSize = store.NativeWriteSize = 0; }
                    var holder = pointers.Contains("X0") ? "X0" : pointers.OrderBy(p => p).First();
                    // the full width marks the whole referent (MetadataResolver leaves it a dereference, not field +0)
                    block.Instructions.Insert(i, new Instruction(-1, OpCode.Move, new Register(null, "X0"),
                        new MemoryOperand(new Register(null, holder))) { NativeReadSize = size });
                    return true;
                }
                if (instruction.IsCall || instruction.Destination is not { } written) return false;
                if (written is MemoryOperand { Base: Register target, Index: null } destination)
                {
                    var width = instruction.NativeWriteSize;
                    if (instruction.OpCode != OpCode.Move || width is not (1 or 2 or 4 or 8 or 16)
                        || instruction.Operands[1] is not Register value || !bytes.TryGetValue(value.Name, out var held) || held.Length < width
                        || destination.Addend < 0 || destination.Addend + width > size
                        || EntryCopyOf(graph, block, i, target.Name) != "X8") return false;
                    for (var k = 0; k < width; k++)
                    {
                        if (held[k] != destination.Addend + k) return false;
                        covered[destination.Addend + k] = true;
                    }
                    stores.Add(instruction);
                    continue;
                }
                if (written is not Register register) return false;
                pointers.Remove(register.Name); bytes.Remove(register.Name);
                switch (instruction)
                {
                    case { OpCode: OpCode.Move, Operands: [_, Register source] }:
                        if (pointers.Contains(source.Name)) pointers.Add(register.Name);
                        if (bytes.TryGetValue(source.Name, out var copied)) bytes[register.Name] = copied;
                        break;
                    case { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: Register b, Index: null } load] }
                        when pointers.Contains(b.Name) && instruction.NativeReadSize is 1 or 2 or 4 or 8 or 16:
                        bytes[register.Name] = Enumerable.Range(0, System.Math.Max(8, instruction.NativeReadSize))
                            .Select(k => k < instruction.NativeReadSize ? (int)load.Addend + k : -1).ToArray();
                        break;
                    default:
                        if (instruction.Sources.Any(o => o is MemoryOperand)) return false;
                        break;
                }
            }
            if (scanned > 96 || block.Successors.Count != 1 || block.Successors[0].Predecessors.Count != 1) return false;
            block = block.Successors[0]; from = 0;
        }
        return false;
    }

    // (gap-typetail) The straight run of loads and stores ending at the RET: every byte of the buffer (X8 at entry) stored, in
    // order, from a register loaded from [P + B + k] for one base register P (one constant B over all bytes), P not changed
    // before its last load, no call, nothing else reading memory, X0 untouched. The pieces go; X0 = [P + B] (the whole value,
    // NativeReadSize = size) is read where the run starts, while P still holds the source address. A read that later typing
    // cannot name (no T[] element, field or ref of the return type there) stays a refused full-width memory read.
    private static bool RecoverBlockCopy(ISILControlFlowGraph graph, Block block, int ret, int size)
    {
        static bool Plain(Instruction i) => i.OpCode is OpCode.Nop
            || i is { OpCode: OpCode.Move, Operands: [Register, Register or StackOffset or Immediate] };
        static bool Load(Instruction i) => i is { OpCode: OpCode.Move, Operands: [Register, MemoryOperand { Base: Register, Index: null }] };
        static bool Store(Instruction i) => i is { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: Register, Index: null }, Register] };
        var start = ret;
        while (start > 0 && block.Instructions[start - 1] is var prev && (Plain(prev) || Load(prev) || Store(prev))) start--;
        var first = block.Instructions.Skip(start).Take(ret - start).FirstOrDefault(Load);
        if (first?.Operands[1] is not MemoryOperand { Base: Register { Name: var p } }) return false;
        start = block.Instructions.IndexOf(first);
        var bytes = new Dictionary<string, int[]>();
        var covered = new bool[size];
        var stores = new List<Instruction>();
        long? b = null; var pointerAlive = true;
        for (var i = start; i < ret; i++)
        {
            var instruction = block.Instructions[i];
            if (instruction.OpCode == OpCode.Nop) continue;
            if (instruction.Operands.Any(o => o is Register { Name: "X0" })) return false;
            if (Store(instruction))
            {
                var destination = (MemoryOperand)instruction.Operands[0];
                var value = (Register)instruction.Operands[1];
                var width = instruction.NativeWriteSize;
                if (width is not (1 or 2 or 4 or 8 or 16) || !bytes.TryGetValue(value.Name, out var held) || held.Length < width
                    || destination.Addend < 0 || destination.Addend + width > size
                    || EntryCopyOf(graph, block, i, ((Register)destination.Base!).Name) != "X8") return false;
                for (var k = 0; k < width; k++)
                {
                    if (held[k] < 0) return false;
                    var offset = held[k] - (destination.Addend + k);
                    if (b != null && b != offset) return false;
                    b = offset; covered[destination.Addend + k] = true;
                }
                stores.Add(instruction);
                continue;
            }
            if (instruction.Destination is not Register written) return false;
            int[]? loaded = null;
            if (Load(instruction))
            {
                var load = (MemoryOperand)instruction.Operands[1];
                if (((Register)load.Base!).Name != p || !pointerAlive || instruction.NativeReadSize is not (1 or 2 or 4 or 8 or 16)) return false;
                loaded = Enumerable.Range(0, System.Math.Max(8, instruction.NativeReadSize))
                    .Select(k => k < instruction.NativeReadSize ? (int)load.Addend + k : -1).ToArray();
            }
            else if (!Plain(instruction)) return false;
            bytes.Remove(written.Name);
            if (loaded != null) bytes[written.Name] = loaded;
            else if (instruction.Operands[1] is Register copied && bytes.TryGetValue(copied.Name, out var copy)) bytes[written.Name] = copy;
            if (written.Name == p) pointerAlive = false;
        }
        if (b == null || covered.Any(c => !c) || b < 0) return false;
        foreach (var store in stores) { store.OpCode = OpCode.Nop; store.SetOperands(); store.NativeReadSize = store.NativeWriteSize = 0; }
        block.Instructions.Insert(start, new Instruction(-1, OpCode.Move, new Register(null, "X0"),
            new MemoryOperand(new Register(null, p), null, b.Value, 0)) { NativeReadSize = size });
        return true;
    }

    // the entry register whose value `name` holds at (block, index): register moves back through every predecessor; null if
    // any path writes it otherwise or a call clobbers it (X0-X18), "" for paths that only loop back
    private static string? EntryCopyOf(ISILControlFlowGraph graph, Block block, int index, string name)
        => EntryCopyOf(block, index, name, new HashSet<(Block, string)>());

    private static string? EntryCopyOf(Block block, int index, string name, HashSet<(Block, string)> visiting)
    {
        for (var k = index - 1; k >= 0; k--)
        {
            var i = block.Instructions[k];
            if (i.IsCall && name.Length > 1 && name[0] == 'X' && int.TryParse(name.Substring(1), out var n) && n <= 18) return null;
            if (i.Destination is Register { Name: var w } && w == name)
            {
                if (i is not { OpCode: OpCode.Move, Operands: [_, Register { Name: var source }] }) return null;
                name = source;
            }
        }
        if (block.Predecessors.Count == 0) return name;
        if (!visiting.Add((block, name))) return "";
        string? found = "";
        foreach (var predecessor in block.Predecessors)
        {
            var r = EntryCopyOf(predecessor, predecessor.Instructions.Count, name, visiting);
            if (r == null) return null;
            if (r == "") continue;
            if (found != "" && found != r) return null;
            found = r;
        }
        return found;
    }
}
