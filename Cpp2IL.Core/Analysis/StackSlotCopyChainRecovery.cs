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

// (gap-e2e) A large struct passed by value is passed as a pointer to a frame copy, and clang builds that copy slot by slot from
// another frame copy, itself copied slot by slot from the local the method built field by field (EncountDataWork.Create:
// `ENC_SV_DATA data = default; data.X = ...; PlayerWork.Enc_SV_Data = data;` - data at stack_-70, a temp at stack_-C0, the
// argument at stack_-110, each 0x50 bytes moved as `Move X9, stack_S+k; Move stack_D+k, X9`). The slot model saw ten
// unrelated 8-byte locals per copy, and the argument's slots, never read as such, died: the setter got a zero struct.
// Before SSA: for a call whose by-value parameter T (more than 16 bytes) is passed as &stack_A, the stores covering [A, A+n)
// in the call's block (each the copy of the slot at the same offset of ONE other region S, loaded in that block and not
// written in between) become one whole move `stack_A = stack_S`, and S is a region of T in turn - its own covering copy is
// found the same way, back through single-predecessor blocks. The region where the chain ends (built in place) gets every slot
// access inside it as [stack_R + k]: the struct's bytes. Any piece of another shape, a slot of the range read or written
// between, an address taken inside a region: nothing changes.
public static class StackSlotCopyChainRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.AppContext.InstructionSet is not NewArmV8InstructionSet || method.ControlFlowGraph is not { } graph
            || method.AppContext.InstructionSet.CallingConventionResolver is not Arm64CallingConventionResolver resolver) return 0;
        var count = 0;
        foreach (var block in graph.Blocks.ToList())
        foreach (var call in block.Instructions.ToList())
        {
            if (call is not { OpCode: OpCode.Call or OpCode.CallVoid, Operands: [Immediate target, ..] }
                || !method.AppContext.MethodsByAddress.TryGetValue(target.UnsignedValue, out var callees) || callees.Count == 0) continue;
            var callee = NewArmV8InstructionSet.RepresentativeCallee(callees);
            var operands = resolver.ResolveForManaged(callee);
            for (var p = 0; p < callee.Parameters.Count; p++)
            {
                var ordinal = p + (callee.IsStatic ? 0 : 1);
                if (ordinal >= operands.Length || operands[ordinal] is not Register { Name: var argumentRegister } || !argumentRegister.StartsWith("X")
                    || callee.Parameters[p].ParameterType is not { IsValueType: true, IsEnumType: false } type || TypeSizes.IsScalarValueType(type)
                    || type.HasAnyGenericParameters() || type is GenericInstanceTypeAnalysisContext) continue;
                var size = TypeSizes.UnboxedSize(type, 8);
                if (size is <= 16 or > 1024) continue;
                var index = block.Instructions.IndexOf(call);
                if (Environment.GetEnvironmentVariable("CPP2IL_TRACE_COPYCHAIN") == "1")
                    Console.Error.WriteLine($"copychain {call} param {p} {type.Name} reg {argumentRegister} last {Last(block, index, argumentRegister)}");
                if (Last(block, index, argumentRegister) is not { Operands: [_, AddressOf { Target: Register argument }] } || !Offset(argument, out var a)) continue;
                count += Chain(graph, block, index, a, size, type);
            }
        }
        return count;
    }

    // the chain of whole copies ending in region `destination` (written before `before` in `block`); returns how many it made
    private static int Chain(ISILControlFlowGraph graph, Block block, int before, int destination, long size, TypeAnalysisContext type)
    {
        var made = 0;
        var regions = new List<int>();
        for (var depth = 0; depth < 4; depth++)
        {
            if (FindCopy(graph, ref block, ref before, destination, size) is not var (source, pieces, lastPiece) || pieces == null) break;
            // the whole move at the last piece; the others go
            foreach (var piece in pieces.Where(x => !ReferenceEquals(x, lastPiece))) { piece.OpCode = OpCode.Nop; piece.SetOperands(); piece.NativeWriteSize = 0; }
            lastPiece!.SetOperands(new Register(null, SlotName(destination)), new Register(null, SlotName(source)));
            lastPiece.NativeWriteSize = lastPiece.NativeReadSize = 0;
            regions.Add(destination);
            made++;
            destination = source;
            before = block.Instructions.IndexOf(lastPiece);
        }
        if (made == 0) return 0;
        // the region the chain ends at: built in place - every narrower slot access inside it is the struct's bytes
        var root = destination;
        if (graph.Instructions.Any(i => i.Operands.Any(o => o is AddressOf { Target: Register r } && Offset(r, out var k) && k >= root && k < root + size))) return made;
        foreach (var instruction in graph.Instructions)
            for (var slot = 0; slot < instruction.Operands.Count; slot++)
            {
                if (instruction.Operands[slot] is not Register r || !Offset(r, out var k) || k < root || k >= root + size) continue;
                var width = slot == 0 && instruction.Destination != null ? instruction.NativeWriteSize : instruction.NativeReadSize;
                if (k == root && (width == 0 || width >= size)) continue;
                if (width <= 0 || k + width > root + size) continue;
                instruction.SetOperand(slot, new MemoryOperand(new Register(null, SlotName(root)), addend: k - root));
            }
        // the region's type for the typing passes: when one block's stores write every byte of it, a dead `stack_R = default(T)`
        // before the first of them (the struct is then exactly those stores; nothing else names its type)
        foreach (var b in graph.Blocks)
        {
            var stores = b.Instructions.Where(i => i is { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: Register { Name: var n } } m, _] }
                && n == SlotName(root) && i.NativeWriteSize > 0).ToList();
            if (stores.Count == 0) continue;
            var bytes = new bool[size];
            foreach (var st in stores)
            {
                var m = (MemoryOperand)st.Operands[0];
                for (var k = 0; k < st.NativeWriteSize && m.Addend + k < size; k++) if (m.Addend + k >= 0) bytes[m.Addend + k] = true;
            }
            if (!bytes.All(x => x)) continue;
            var at = b.Instructions.IndexOf(stores[0]);
            b.Instructions.Insert(at, new Instruction(stores[0].Index, OpCode.Move, new Register(null, SlotName(root)), new DefaultStructValue(type))
                { NativeAddress = stores[0].NativeAddress });
            break;
        }
        return made;
    }

    // the stores covering [destination, destination + size) before `before` (in `block`, else back through single predecessors when
    // the block holds none of them), each `Move stack_D+k, Xr` with Xr last written by `Move Xr, stack_S+k` (same width, S fixed)
    private static (int Source, List<Instruction>? Pieces, Instruction? Last)? FindCopy(ISILControlFlowGraph graph, ref Block block, ref int before, int destination, long size)
    {
        for (var hop = 0; hop < 4; hop++)
        {
            var pieces = new List<Instruction>();
            int? source = null;
            var covered = new bool[size];
            var bad = false;
            for (var n = before - 1; n >= 0 && !bad && !covered.All(x => x); n--)
            {
                var store = block.Instructions[n];
                if (store.IsCall) break;
                // an address computed into a register (the argument pointer itself) touches no slot
                if (store is { OpCode: OpCode.Move, Operands: [Register { Name: var addressTo }, AddressOf] } && !addressTo.StartsWith("stack_", StringComparison.Ordinal)) continue;
                if (store is not { OpCode: OpCode.Move, Operands: [Register { Name: var to } d, var value] } || !Offset(d, out var k) || k < destination || k >= destination + size)
                {
                    // a write of a destination slot after the copy, or any access between its pieces: not one plain copy
                    var touches = store.Operands.Any(o => Touches(o, destination, size));
                    var writes = store.Destination is { } w && Touches(w, destination, size);
                    if (writes || touches && pieces.Count > 0) bad = true;
                    continue;
                }
                var width = store.NativeWriteSize;
                // bytes a later piece already writes: this store is overwritten
                if (width is 1 or 2 or 4 or 8 && k + width <= destination + size && Enumerable.Range(0, width).All(b => covered[k - destination + b])) continue;
                if (width is not (1 or 2 or 4 or 8) || k + width > destination + size || value is not Register { Name: var from }
                    || LoadOf(block, n, from) is not { } load || load.Operands[1] is not Register sr || !Offset(sr, out var sk) || load.NativeReadSize != width)
                { bad = true; break; }
                var s = sk - (k - destination);
                if (source != null && source != s) { bad = true; break; }
                source = s;
                for (var b = 0; b < width; b++) covered[k - destination + b] = true;
                pieces.Add(store);
            }
            var here = block;
            if (!bad && pieces.Count > 0 && covered.All(x => x) && source is { } src && (src + size <= destination || destination + size <= src))
            {
                // the source unchanged from its first load to the last piece
                var firstLoad = pieces.Select(p => LoadOf(here, here.Instructions.IndexOf(p), ((Register)p.Operands[1]).Name)!)
                    .Select(l => here.Instructions.IndexOf(l)).Min();
                var lastAt = here.Instructions.IndexOf(pieces[0]);
                if (Enumerable.Range(firstLoad, lastAt - firstLoad + 1).Select(x => here.Instructions[x])
                        .Any(x => x.Destination is { } w && Touches(w, src, size))) return null;
                return (src, pieces, pieces[0]);
            }
            if (Environment.GetEnvironmentVariable("CPP2IL_TRACE_COPYCHAIN") == "1")
                Console.Error.WriteLine($"  findcopy dst {destination} pieces {pieces.Count} bad {bad} source {source} covered {covered.Count(x => x)}/{size}");
            if (pieces.Count > 0 || bad) return null;
            // no piece here: back to the immediate dominator, when nothing in the blocks it dominates (but this one's subtree) touches
            // the destination (a class-init check between the copy and its use)
            var dominance = new DominatorInfo(graph);
            var current = block;
            var dominators = graph.Blocks.Where(x => !ReferenceEquals(x, current) && dominance.Dominates(x, current)).ToList();
            var idom = dominators.FirstOrDefault(x => dominators.All(o => dominance.Dominates(o, x)));
            if (idom == null || idom == graph.EntryBlock) return null;
            if (graph.Blocks.Where(x => !ReferenceEquals(x, idom) && dominance.Dominates(idom, x) && !dominance.Dominates(current, x))
                    .SelectMany(x => x.Instructions).Any(i => i.Operands.Any(o => Touches(o, destination, size)))) return null;
            block = idom;
            before = block.Instructions.Count;
        }
        return null;
    }

    private static bool Touches(IOperand operand, int start, long size) => operand switch
    {
        Register r => Offset(r, out var k) && k >= start && k < start + size,
        AddressOf { Target: Register t } => Offset(t, out var k2) && k2 >= start && k2 < start + size,
        MemoryOperand { Base: Register b } => Offset(b, out var k3) && k3 >= start && k3 < start + size,
        _ => false,
    };

    // the load that last wrote register `name` before position `at` in `block`, when nothing else wrote it between
    private static Instruction? LoadOf(Block block, int at, string name)
    {
        for (var n = at - 1; n >= 0; n--)
        {
            var i = block.Instructions[n];
            if (i.IsCall) return null;
            if (i.Destination is Register { Name: var w } && w == name)
                return i is { OpCode: OpCode.Move, Operands: [_, Register { Name: var src }] } && src.StartsWith("stack_", StringComparison.Ordinal) ? i : null;
        }
        return null;
    }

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
