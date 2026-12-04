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

// (gap-e2e) A large struct local built in the frame and moved with libc calls (ZukanWork.Reset: `ZUKAN_WORK zukan =
// PlayerWork.zukan; zukan.get_status = new ...; ...; PlayerWork.zukan = zukan;` is memset(&local, 0, 264), get_zukan into the
// hidden buffer B, memcpy(&local, &B, 264), 8-byte field stores into the local's slots, memcpy(&B, &local, 264) for the
// setter). The slot model saw each 8-byte field as an independent frame local and the memcpy as reading only the first, so
// the field stores were dead and went - the setter got the zero-initialised struct back. Before SSA:
//   - a memcpy(dst, src, n) whose source is a frame region of KNOWN type T and size n (the hidden return buffer of a call
//     returning T, or a region proven so by an earlier such copy) is `dst = src` (one whole-slot move) and makes dst a region
//     of type T;
//   - a memset(dst, 0, n) of such a region is `dst = default(T)`;
//   - inside a region made by a copy, every slot access below its start is that field's bytes: [dst + k] of the same width
//     (and a narrower access of the start slot itself is [dst + 0]).
// The calls' X0 result must be dead (written before any read after the call). Regions are only the copy destinations; a
// region whose bytes are touched any other way (an address taken inside it other than for the GC barrier of a field store,
// an access crossing its end) is left alone.
public static class StackMemcpyAggregateRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.AppContext.InstructionSet is not NewArmV8InstructionSet || method.ControlFlowGraph is not { } graph
            || method.AppContext.InstructionSet.CallingConventionResolver is not Arm64CallingConventionResolver resolver) return 0;
        var copies = NativeImportRecovery.AddressesNamed("memcpy", "memmove").ToHashSet();
        var sets = NativeImportRecovery.AddressesNamed("memset").ToHashSet();
        if (copies.Count == 0) return 0;
        var barrier = method.AppContext.GetOrCreateKeyFunctionAddresses().il2cpp_codegen_write_barrier;

        // frame regions of known type: hidden return buffers of calls (operand 1 a stack slot register)
        var known = new Dictionary<int, (TypeAnalysisContext Type, long Size)>();
        foreach (var call in graph.Instructions)
        {
            if (call is not { OpCode: OpCode.Call, Operands: [Immediate target, Register storage, ..] } || !Offset(storage, out var at)
                || !method.AppContext.MethodsByAddress.TryGetValue(target.UnsignedValue, out var callees) || callees.Count == 0) continue;
            var callee = NewArmV8InstructionSet.RepresentativeCallee(callees);
            if (!callees.All(c => TrivialConstructorRecovery.SameType(c.ReturnType, callee.ReturnType)) || !resolver.ReturnsViaHiddenBuffer(callee)
                || callee.ReturnType is not { IsValueType: true } returned || returned.HasAnyGenericParameters()) continue;
            var size = resolver.ReturnStorageSize(callee);
            if (size <= 16) continue;
            if (known.TryGetValue(at, out var other) && (!TrivialConstructorRecovery.SameType(other.Type, returned) || other.Size != size)) { known[at] = (null!, -1); continue; }
            known[at] = (returned, size);
        }
        foreach (var bad in known.Where(k => k.Value.Size < 0).Select(k => k.Key).ToList()) known.Remove(bad);
        if (Environment.GetEnvironmentVariable("CPP2IL_TRACE_COPYCHAIN") == "1")
            Console.Error.WriteLine($"memcpy known {method.FullName}: {string.Join(", ", known.Select(k => $"{k.Key}={k.Value.Type?.FullName}/{k.Value.Size}"))}");
        if (known.Count == 0) return 0;

        // the libc calls with their constant arguments
        DominatorInfo? dominators = null;
        var calls = new List<(Block Block, Instruction Call, bool Copy, int Destination, int? Source, long Size)>();
        foreach (var block in graph.Blocks)
        foreach (var call in block.Instructions)
        {
            if (call is not { OpCode: OpCode.Call or OpCode.CallVoid, Operands: [Immediate target, ..] }) continue;
            var copy = copies.Contains(target.UnsignedValue);
            if (!copy && !sets.Contains(target.UnsignedValue)) continue;
            var index = block.Instructions.IndexOf(call);
            if (Environment.GetEnvironmentVariable("CPP2IL_TRACE_COPYCHAIN") == "1")
                Console.Error.WriteLine($"memcpy site {method.FullName} {call}: X0 {Last(block, index, "X0")} X1 {Last(block, index, "X1")} X2 {Last(block, index, "X2")} dead {ResultDead(graph, block, index)}");
            if (Last(block, index, "X0") is not { Operands: [_, AddressOf { Target: Register dst }] } || !Offset(dst, out var d)
                || SizeArgument(graph, block, index, ref dominators) is not { Value: > 16 and <= 4096 } n) continue;
            int? s = null;
            if (copy)
            {
                if (Last(block, index, "X1") is not { Operands: [_, AddressOf { Target: Register src }] } || !Offset(src, out var sv)) continue;
                s = sv;
            }
            else if (Last(block, index, "X1") is not { Operands: [_, Immediate { Value: 0 }] }) continue;
            if (!ResultDead(graph, block, index)) continue;
            calls.Add((block, call, copy, d, s, n.Value));
        }
        // copies from known regions make known regions, until nothing changes
        var regions = new Dictionary<int, (TypeAnalysisContext Type, long Size)>();
        // where each region becomes the struct (its copy): field slots are rewritten only after it - before it the frame bytes
        // are something else (the zero-initialisation the copy overwrites: DataStoreMetaInfoInt.ExchangePtrToStruct)
        var made = new Dictionary<int, (Block Block, Instruction Call)>();
        for (var grew = true; grew;)
        {
            grew = false;
            foreach (var c in calls.Where(c => c.Copy))
            {
                var source = known.TryGetValue(c.Source!.Value, out var k) ? k : regions.TryGetValue(c.Source.Value, out var r) ? r : default;
                if (source.Type == null || source.Size != c.Size || regions.ContainsKey(c.Destination) || known.ContainsKey(c.Destination)) continue;
                regions[c.Destination] = source;
                made[c.Destination] = (c.Block, c.Call);
                grew = true;
            }
        }
        if (regions.Count == 0) return 0;
        // regions must not overlap one another or a known buffer
        foreach (var (start, (_, size)) in regions.ToList())
            if (regions.Concat(known).Any(o => o.Key != start && o.Key < start + size && start < o.Key + o.Value.Size))
            {
                if (Environment.GetEnvironmentVariable("CPP2IL_TRACE_COPYCHAIN") == "1") Console.Error.WriteLine($"memcpy region {method.FullName} {start} refused: overlaps");
                regions.Remove(start);
            }
        if (regions.Count == 0) return 0;

        // slot accesses inside each region: every one must be rewritable (a plain register-slot move of a width that stays inside)
        var instructions = graph.Instructions.ToList();
        bool Inside(int k, out int start) { foreach (var (s0, (_, size)) in regions) if (k >= s0 && k < s0 + size) { start = s0; return true; } start = 0; return false; }
        var barrierAddresses = new HashSet<Instruction>();
        foreach (var block in graph.Blocks)
        for (var i = 0; i < block.Instructions.Count; i++)
        {
            var instruction = block.Instructions[i];
            foreach (var operand in instruction.Operands)
            {
                if (operand is AddressOf { Target: Register r } && Offset(r, out var k) && Inside(k, out var s0) && k != s0)
                {
                    // the GC barrier of a field store: `x0 = &slot; slot = x1; bl write_barrier`
                    if (instruction.Destination is Register { Name: "X0" } && barrier != 0
                        && block.Instructions.Skip(i + 1).Take(3).Any(n => n is { OpCode: OpCode.Call or OpCode.CallVoid, Operands: [Immediate { UnsignedValue: var t }, ..] } && t == barrier))
                    { barrierAddresses.Add(instruction); continue; }
                    // (gap-misc) or kept in another register that only ever reaches the barrier's first argument (TvWork.Initialize:
                    // `add x20, x25, #8` before the array allocation, `mov x0, x20; bl write_barrier` after it)
                    if (instruction is { OpCode: OpCode.Move, Operands: [Register keeper, AddressOf] } && barrier != 0
                        && MixedWidthStackLoadRecovery.Harmless(block, i + 1, keeper.Name, barrier, [], 0))
                    { barrierAddresses.Add(instruction); continue; }
                    if (Environment.GetEnvironmentVariable("CPP2IL_TRACE_COPYCHAIN") == "1") Console.Error.WriteLine($"memcpy region {method.FullName} {s0} refused by address {instruction}");
                    regions.Remove(s0);
                }
                if (operand is MemoryOperand { Base: Register mb } && Offset(mb, out var mk) && Inside(mk, out var ms))
                {
                    if (Environment.GetEnvironmentVariable("CPP2IL_TRACE_COPYCHAIN") == "1") Console.Error.WriteLine($"memcpy region {method.FullName} {ms} refused by memory {instruction}");
                    regions.Remove(ms);
                }
            }
            // every narrower access inside a region must be exactly one leaf field of its type (an 8-byte store of two packed
            // floats would stay an unresolvable [slot + k]: MysteryGiftWork.ResetReceivedFlag) - else the region is left alone
            for (var slot = 0; slot < instruction.Operands.Count; slot++)
            {
                if (instruction.Operands[slot] is not Register r || !Offset(r, out var k) || !Inside(k, out var s0)) continue;
                var width = slot == 0 && instruction.Destination != null ? instruction.NativeWriteSize : instruction.NativeReadSize;
                if (k == s0 && (width == 0 || width >= regions[s0].Size)) continue;
                // (accesses of no native width - address bookkeeping, copies - are left as they are by the rewrite too)
                if (width <= 0 || k + width > s0 + regions[s0].Size) continue;
                // (a constant stored over several whole leaves and padding is split by the lane passes later: strh wzr over two bools)
                if (!SlotLeaf.Exact(regions[s0].Type, k - s0, width)
                    && !(slot == 0 && instruction.Operands.Count == 2 && instruction.Operands[1] is Immediate && SlotLeaf.WholeLeaves(regions[s0].Type, k - s0, width)))
                {
                    if (Environment.GetEnvironmentVariable("CPP2IL_TRACE_COPYCHAIN") == "1") Console.Error.WriteLine($"memcpy region {method.FullName} {s0} refused by {instruction} (k {k - s0} w {width})");
                    regions.Remove(s0);
                }
            }
        }
        if (regions.Count == 0) return 0;

        var count = 0;
        // the calls
        foreach (var c in calls)
        {
            if (c.Copy)
            {
                var target = regions.ContainsKey(c.Destination) ? regions[c.Destination] : known.TryGetValue(c.Destination, out var kd) ? kd : default;
                var source = regions.TryGetValue(c.Source!.Value, out var rs) ? rs : known.TryGetValue(c.Source.Value, out var ks) ? ks : default;
                if (source.Type == null || source.Size != c.Size || !regions.ContainsKey(c.Destination) && !regions.ContainsKey(c.Source.Value)) continue;
                if (target.Type != null && !TrivialConstructorRecovery.SameType(target.Type, source.Type)) continue;
                c.Call.OpCode = OpCode.Move;
                c.Call.SetOperands(new Register(null, SlotName(c.Destination)), new Register(null, SlotName(c.Source.Value)));
            }
            else
            {
                if (!regions.TryGetValue(c.Destination, out var region) || region.Size != c.Size) continue;
                c.Call.OpCode = OpCode.Move;
                c.Call.SetOperands(new Register(null, SlotName(c.Destination)), new DefaultStructValue(region.Type));
            }
            c.Call.NativeReadSize = c.Call.NativeWriteSize = 0;
            c.Call.ImplicitDefinition = null;
            c.Block.CalculateBlockType();
            count++;
        }
        // the field slots, where the copy dominates them
        var dominance = new DominatorInfo(graph);
        foreach (var block in graph.Blocks)
        foreach (var instruction in block.Instructions)
            for (var slot = 0; slot < instruction.Operands.Count; slot++)
            {
                if (instruction.Operands[slot] is not Register r || !Offset(r, out var k) || !Inside(k, out var s0)) continue;
                var (home, copy) = made[s0];
                if (ReferenceEquals(home, block) ? block.Instructions.IndexOf(instruction) <= block.Instructions.IndexOf(copy) : !dominance.Dominates(home, block)) continue;
                var width = slot == 0 && instruction.Destination != null ? instruction.NativeWriteSize : instruction.NativeReadSize;
                if (k == s0 && (width == 0 || width >= regions[s0].Size)) continue;   // the whole value
                if (width <= 0 || k + width > s0 + regions[s0].Size) continue;
                instruction.SetOperand(slot, new MemoryOperand(new Register(null, SlotName(s0)), addend: k - s0));
            }
        return count;
    }

    // (gap-misc) memcpy's X2: an immediate, or a register holding one - set earlier in the block, or (a callee-saved register
    // reused for both copies of a round trip: TvWork.Initialize `mov w19, #0x90`) by its only definition in the method, which
    // dominates the call
    private static Immediate? SizeArgument(ISILControlFlowGraph graph, Block block, int index, ref DominatorInfo? dominators)
    {
        var name = "X2";
        for (var hops = 0; hops < 4; hops++)
        {
            var definition = Last(block, index, name);
            if (definition is { OpCode: OpCode.Move, Operands: [_, Immediate value] }) return value;
            if (definition is { OpCode: OpCode.Move, Operands: [_, Register next] })
            {
                name = next.Name; index = block.Instructions.IndexOf(definition); continue;
            }
            if (definition != null || hops == 0) return null;
            // no write of it before the call in this block (Last stops at a call: only a callee-saved register survives one)
            if (!CalleeSaved(name)) return null;
            var writes = graph.Blocks.SelectMany(b => b.Instructions.Select(i => (Block: b, Instruction: i)))
                .Where(x => x.Instruction.Destination is Register { Name: var w } && w == name).ToList();
            if (writes is not [{ Instruction: { OpCode: OpCode.Move, Operands: [_, Immediate only] } } single]) return null;
            dominators ??= new DominatorInfo(graph);
            if (ReferenceEquals(single.Block, block) ? single.Block.Instructions.IndexOf(single.Instruction) >= index
                : !dominators.Dominates(single.Block, block)) return null;
            return only;
        }
        return null;
    }

    private static bool CalleeSaved(string register)
        => register.Length >= 3 && register[0] == 'X' && int.TryParse(register.AsSpan(1), out var n) && n >= 19 && n <= 28;

    // the last instruction in `block` before `index` writing register `name` (straight-line only)
    private static Instruction? Last(Block block, int index, string name)
    {
        for (var k = index - 1; k >= 0; k--)
        {
            var i = block.Instructions[k];
            if (i.IsCall) return null;
            if (i.Destination is Register { Name: var n } && n == name) return i;
        }
        return null;
    }

    // X0 (the returned pointer) written before it is read after the call, along the fall-through successor(s)
    private static bool ResultDead(ISILControlFlowGraph graph, Block block, int index)
    {
        bool Check(Block b, int from, int depth)
        {
            for (var k = from; k < b.Instructions.Count; k++)
            {
                var i = b.Instructions[k];
                if (i.Sources.Any(o => Mentions(o, "X0"))) return false;
                if (i.Destination is Register { Name: "X0" }) return true;
                if (i.IsCall) return true;   // a call's arguments were checked above as sources; it then clobbers X0
            }
            if (depth > 4 || b.Successors.Count == 0) return b.Instructions.LastOrDefault()?.OpCode != OpCode.Return;
            return b.Successors.All(s => s != graph.ExitBlock && Check(s, 0, depth + 1));
        }
        return Check(block, index + 1, 0);
    }

    private static bool Mentions(IOperand operand, string name) => operand switch
    {
        Register r => r.Name == name,
        MemoryOperand m => m.Base is Register b && b.Name == name || m.Index is Register x && x.Name == name,
        AddressOf { Target: Register t } => t.Name == name,
        _ => false,
    };

    private static string SlotName(int offset) => offset < 0 ? "stack_-" + (-offset).ToString("X") : "stack_" + offset.ToString("X");

    private static bool Offset(Register register, out int offset)
    {
        offset = 0;
        if (!register.Name.StartsWith("stack_", StringComparison.Ordinal)) return false;
        var value = register.Name.Substring(6); var negative = value.StartsWith("-", StringComparison.Ordinal);
        if (negative) value = value.Substring(1);
        if (!int.TryParse(value, NumberStyles.AllowHexSpecifier, CultureInfo.InvariantCulture, out var magnitude) || magnitude < 0) return false;
        offset = negative ? -magnitude : magnitude; return true;
    }
}

// (gap-e2e) whether bytes [offset, offset + width) of a struct are exactly one leaf field (scalar or reference) of it
internal static class SlotLeaf
{
    public static bool Exact(TypeAnalysisContext type, long offset, int width)
    {
        if (width <= 0) return false;
        var probe = new LocalVariable("slot-leaf-probe", new Register(null, "slot-leaf-probe"), type);
        if (NestedFieldAccess.Find(type, probe, offset, width) is not { } leaf) return false;
        long start = 0;
        for (var level = leaf; level != null; level = level.Parent) start += level.Offset;
        var leafType = leaf.Field.FieldType;
        var leafSize = leafType.IsValueType ? TypeSizes.UnboxedSize(leafType, 8) : 8;
        return start == offset && leafSize == width;
    }

    // ... or whole leaves and padding only: every leaf the bytes touch lies wholly inside them (two ints, or a bool, a ushort and
    // the padding between them, in one 8-byte store)
    public static bool WholeLeaves(TypeAnalysisContext type, long offset, int width)
    {
        if (Exact(type, offset, width)) return true;
        if (ConstantStoreLaneRecovery.LeafRanges(type) is not { } leaves) return false;
        var touched = leaves.Where(l => l.Offset < offset + width && offset < l.Offset + l.Size).ToList();
        return touched.Count > 0 && touched.All(l => l.Offset >= offset && l.Offset + l.Size <= offset + width);
    }
}
