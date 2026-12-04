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
        _barrier = method.AppContext.GetOrCreateKeyFunctionAddresses().il2cpp_codegen_write_barrier;
        var count = 0;
        foreach (var block in graph.Blocks.ToList())
        foreach (var call in block.Instructions.ToList())
        {
            MethodAnalysisContext callee;
            if (call is { OpCode: OpCode.Call or OpCode.CallVoid, Operands: [Immediate target, ..] }
                && method.AppContext.MethodsByAddress.TryGetValue(target.UnsignedValue, out var callees) && callees.Count > 0)
                callee = NewArmV8InstructionSet.RepresentativeCallee(callees);
            // (2026-12-04 gap-boot r4) an interface call, not resolved before SSA: its method from the inlined lookup
            else if (call.OpCode == OpCode.IndirectCall && InterfaceCallee(method, graph, block, block.Instructions.IndexOf(call)) is { } resolved)
                callee = resolved;
            else continue;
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
                count += Chain(method.AppContext, graph, block, index, a, size, type);
            }
        }
        return count;
    }

    // the chain of whole copies ending in region `destination` (written before `before` in `block`); returns how many it made
    private static int Chain(ApplicationAnalysisContext app, ISILControlFlowGraph graph, Block block, int before, int destination, long size, TypeAnalysisContext type)
    {
        // packed pieces (several leaves in one store) whose value is a known constant: stored as that immediate
        var constants = new Dictionary<Instruction, long>();
        // the chain first, nothing changed yet
        var hops = new List<(int Destination, int Source, List<Instruction> Pieces, Instruction Last, Block Block)>();
        for (var depth = 0; depth < 4; depth++)
        {
            if (FindCopy(graph, ref block, ref before, destination, size) is not var (source, pieces, lastPiece) || pieces == null) break;
            hops.Add((destination, source, pieces, lastPiece!, block));
            destination = source;
            before = block.Instructions.IndexOf(lastPiece!);
        }
        // frame structs whose address a call receives (filled by ref, `SetupSealTemplate(ref data)`): the register an AddressOf wrote,
        // passed straight on to a call (GC write barriers aside, which take field addresses of structs built in place)
        var addressTaken = new HashSet<int>();
        foreach (var b in graph.Blocks)
        for (var n = 0; n < b.Instructions.Count; n++)
        {
            var call = b.Instructions[n];
            if (!call.IsCall || call.Operands.Count < 2 || call.Operands[0] is not Immediate) continue;
            foreach (var argument in call.Operands.Skip(1).OfType<Register>())
                if (Last(b, n, argument.Name) is { Operands: [_, AddressOf { Target: Register ar }] } && Offset(ar, out var ak)
                    && !(n + 1 <= b.Instructions.Count && IsBarrierLike(call)))
                    addressTaken.Add(ak);
        }
        // hidden return buffers of calls (`Call f, stack_B, ..`): a value read from one is a copy of the returned struct, which the
        // whole-copy passes model (MysteryGiftWork: data = PlayerWork.MysteryGiftData; data.f = ..)
        var returnBuffers = new List<(int Start, long Size)>();
        foreach (var c in graph.Instructions)
            if (c is { OpCode: OpCode.Call, Operands: [Immediate, Register storage, ..] } && Offset(storage, out var bs))
                returnBuffers.Add((bs, 4096));
        // the region it ends at must be built in ONE block by plain slot stores covering all of it, and be touched nowhere else
        // but by the chain's own loads (then it is exactly that struct); else one hop shorter
        List<Instruction>? wholeRootDrop = null; List<Action>? wholeRootApply = null;
        while (hops.Count > 0)
        {
            var root = hops[^1].Source;
            var loads = hops[^1].Pieces.Select(p => LoadOf(hops[^1].Block, hops[^1].Block.Instructions.IndexOf(p), ((Register)p.Operands[1]).Name)).ToHashSet();
            constants.Clear();
            if (WholeRoot(app, graph, root, size, type, loads!, constants) is { } plan) { (wholeRootDrop, wholeRootApply) = plan; break; }
            constants.Clear();
            Block? home = null; var bytes = new bool[size]; var ok = true; Instruction? first = null;
            // (gap-verify r4) or a root built across blocks: one block (home) whose stores cover every byte (the `stp xzr` zeroing of
            // `var p = new TrainerSimpleParam()`), dominating every other block storing to it - exact leaf stores there (fields set in
            // branches and after) - and the chain's loads; stores in blocks home does not dominate only constants (a prologue zero)
            var spread = MultiBlockRoot(graph, root, size, loads!, hops[^1].Block);
            foreach (var b in graph.Blocks)
            foreach (var i in b.Instructions)
            {
                if (!i.Operands.Any(o => Touches(o, root, size))) continue;
                if (loads.Contains(i)) continue;
                // (gap-verify r4) an address inside it only GC write barriers use (in a root built across blocks)
                if (spread != null && i is { OpCode: OpCode.Move, Operands: [Register { Name: var addressRegister }, AddressOf { Target: Register }] }
                    && !addressRegister.StartsWith("stack_", StringComparison.Ordinal) && BarrierOnly(graph, b, b.Instructions.IndexOf(i), addressRegister)) continue;
                if (i is { OpCode: OpCode.Move, Operands: [Register { Name: var n } r, _] } && Offset(r, out var k) && i.NativeWriteSize is 1 or 2 or 4 or 8
                    && k >= root && k + i.NativeWriteSize <= root + size && !i.Operands.Skip(1).Any(o => Touches(o, root, size))
                    && (spread is { } sp ? sp.Allowed(b, i) : home == null || ReferenceEquals(home, b))
                    // each store exactly one leaf field (a packed pair would stay an unresolvable [slot + k]) - or whole leaves and
                    // padding when its value is a known constant (the lane passes split it later): a copy of a slot written once,
                    // with a constant
                    && (SlotLeaf.Exact(type, k - root, i.NativeWriteSize)
                        || SlotLeaf.WholeLeaves(type, k - root, i.NativeWriteSize) && ConstantPiece(app, graph, b, i) is { } constantValue
                           && constants.TryAdd(i, constantValue)))
                {
                    // a value loaded from heap memory makes this a heap-to-frame copy (HeapFieldStackCopy's): not ours
                    // (gap-verify r4) - in a root built across blocks an exact leaf store of a heap field's value is a field assignment
                    // (HeapFieldStackCopy, which turns heap struct copies into whole moves, ran before)
                    if (i.Operands[1] is Register { Name: var vn } && HeapLoadOf(b, b.Instructions.IndexOf(i), vn)
                        && !(spread != null && SlotLeaf.Exact(type, k - root, i.NativeWriteSize))) { ok = false; continue; }
                    // ... and a value loaded from a frame struct whose address is taken (a struct a call filled by ref): a copy of
                    // that struct, which the existing copy passes model whole
                    if (i.Operands[1] is Register { Name: var fn } && LoadOf(b, b.Instructions.IndexOf(i), fn) is { Operands: [_, Register fromSlot] }
                        && Offset(fromSlot, out var fromOffset) && (addressTaken.Any(z => z <= fromOffset && fromOffset < z + size)
                            || returnBuffers.Any(rb => rb.Start <= fromOffset && fromOffset < rb.Start + rb.Size)
                            // ... or from a slot that itself holds a copied value (loaded from memory or another slot): the root is then
                            // a copy of some struct, not one built in place
                            || !PrimarySlot(graph, fromSlot.Name))) { ok = false; continue; }
                    home = spread?.Home ?? b; first ??= i;
                    for (var x = 0; x < i.NativeWriteSize; x++) bytes[k - root + x] = true;
                    continue;
                }
                if (Environment.GetEnvironmentVariable("CPP2IL_TRACE_COPYCHAIN") == "1") Console.Error.WriteLine($"  root {root} refused by {i}");
                ok = false;
            }
            if (Environment.GetEnvironmentVariable("CPP2IL_TRACE_COPYCHAIN") == "1") Console.Error.WriteLine($"  root {root} ok {ok} home {home?.ID} covered {bytes.Count(x => x)}/{size}");
            if (ok && home != null && bytes.All(x => x)) break;
            hops.RemoveAt(hops.Count - 1);
        }
        if (hops.Count == 0) return 0;
        foreach (var hop in hops)
        {
            foreach (var piece in hop.Pieces.Where(x => !ReferenceEquals(x, hop.Last))) { piece.OpCode = OpCode.Nop; piece.SetOperands(); piece.NativeWriteSize = 0; }
            hop.Last.SetOperands(new Register(null, SlotName(hop.Destination)), new Register(null, SlotName(hop.Source)));
            hop.Last.NativeWriteSize = hop.Last.NativeReadSize = 0;
        }
        foreach (var (piece, value) in constants) piece.SetOperand(1, new Immediate(value));
        foreach (var fieldCopy in wholeRootApply ?? []) fieldCopy();
        foreach (var dropped in wholeRootDrop ?? []) { dropped.OpCode = OpCode.Nop; dropped.SetOperands(); dropped.NativeReadSize = dropped.NativeWriteSize = 0; }
        var rootRegion = hops[^1].Source;
        Instruction? firstStore = null;
        var rootHome = wholeRootDrop == null ? MultiBlockRoot(graph, rootRegion, size, null, hops[^1].Block)?.Home : null;
        foreach (var instruction in graph.Instructions)
            for (var slot = 0; slot < instruction.Operands.Count; slot++)
            {
                if (instruction.Operands[slot] is not Register r || !Offset(r, out var k) || k < rootRegion || k >= rootRegion + size) continue;
                var width = slot == 0 && instruction.Destination != null ? instruction.NativeWriteSize : instruction.NativeReadSize;
                if (width <= 0 || k + width > rootRegion + size) continue;
                if (slot == 0 && (rootHome == null || rootHome.Instructions.Contains(instruction))) firstStore ??= instruction;
                instruction.SetOperand(slot, new MemoryOperand(new Register(null, SlotName(rootRegion)), addend: k - rootRegion));
            }
        // the type for the typing passes: a dead `stack_R = default(T)` before the stores (they write every byte of it); a root
        // set by a whole move has its type from that move (and a default before its later field stores would undo it)
        if (wholeRootDrop == null && firstStore != null && graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(firstStore)) is { } storeBlock)
        {
            var at = storeBlock.Instructions.Where(x => x.Operands.Count > 0 && x.Operands[0] is MemoryOperand { Base: Register { Name: var bn } } && bn == SlotName(rootRegion))
                .Select(x => storeBlock.Instructions.IndexOf(x)).Min();
            storeBlock.Instructions.Insert(at, new Instruction(firstStore.Index, OpCode.Move, new Register(null, SlotName(rootRegion)), new DefaultStructValue(type))
                { NativeAddress = firstStore.NativeAddress });
        }
        return hops.Count;
    }

    // (2026-12-04 gap-boot r4: PokemonMoveRelativePoke's `opt = RELARIVE_POKE_OPTION.Factory(); opt.m_node = ..; ...` and, in the
    // loop, `opt.m_vpos = ..; opt.m_vposSub = ..` before each copy) a root that is not built from nothing but set by ONE whole move
    // `stack_R = stack_S` (the hidden-return copy WholeStackValueCopyRecovery made), with field stores anywhere around it. Every
    // other access of its bytes must be: the chain's own loads; the inner-slot definitions that pass put right after the move
    // (`stack_R+k = [stack_S + k]`, the same bytes: dropped); exact leaf stores (or constant whole-leaf ones) and exact leaf reads,
    // in any block; constant stores no read sees before the move (the frame zeroing: dropped); a run of stores in one block copying
    // a struct FIELD whole from another frame struct in pieces (`opt.m_offset = v`: one store of the field); an address of a
    // slot inside it used only by GC write barriers. Returns the instructions to drop, or null.
    private static (List<Instruction> Drop, List<Action> Apply)? WholeRoot(ApplicationAnalysisContext app, ISILControlFlowGraph graph, int root, long size, TypeAnalysisContext type,
        HashSet<Instruction?> loads, Dictionary<Instruction, long> constants)
    {
        var trace = Environment.GetEnvironmentVariable("CPP2IL_TRACE_COPYCHAIN") == "1";
        var wholes = new List<(Block Block, Instruction Move)>();
        foreach (var b in graph.Blocks)
        foreach (var i in b.Instructions)
            if (i is { OpCode: OpCode.Move, Operands: [Register d, Register s], NativeReadSize: 0, NativeWriteSize: 0 } && Offset(d, out var dk) && dk == root
                && Offset(s, out var sk) && (sk + size <= root || root + size <= sk))
                wholes.Add((b, i));
        if (wholes is not [var (home, whole)]) return null;
        var source = ((Register)whole.Operands[1]).Name;
        Offset((Register)whole.Operands[1], out var sourceOffset);
        var drop = new List<Instruction>();
        var fieldCopies = new HashSet<Instruction>();
        var apply = new List<Action>();
        foreach (var b in graph.Blocks)
        for (var n = 0; n < b.Instructions.Count; n++)
        {
            var i = b.Instructions[n];
            if (ReferenceEquals(i, whole) || loads.Contains(i) || fieldCopies.Contains(i) || !i.Operands.Any(o => Touches(o, root, size))) continue;
            // the inner-slot definitions right after the move: the bytes it just wrote
            if (ReferenceEquals(b, home) && i is { OpCode: OpCode.Move, Operands: [Register inner, MemoryOperand { Base: Register { Name: var fromName }, Index: null, Addend: var from }] }
                && fromName == source && Offset(inner, out var ik) && ik - root == from && i.NativeWriteSize == 0
                && Enumerable.Range(b.Instructions.IndexOf(whole) + 1, Math.Max(0, n - b.Instructions.IndexOf(whole) - 1)).Select(x => b.Instructions[x])
                    .All(x => x.OpCode == OpCode.Nop || x.Destination is not Register w || !Touches(w, root, size) && !Touches(w, sourceOffset, size) || drop.Contains(x)))
            { drop.Add(i); continue; }
            // an address inside it, only for GC write barriers (`add x20, x8, #0x28; ...; mov x0, x20; bl barrier`) or never used
            if (i is { OpCode: OpCode.Move, Operands: [Register { Name: var addressRegister }, AddressOf { Target: Register at }] } && !addressRegister.StartsWith("stack_", StringComparison.Ordinal)
                && Touches(at, root, size))
            {
                if (BarrierOnly(graph, b, n, addressRegister)) continue;
                if (trace) Console.Error.WriteLine($"  whole root {root} refused by address {i}");
                return null;
            }
            if (i is { OpCode: OpCode.Move, Operands: [Register to, var value] } && Offset(to, out var k) && k >= root && i.NativeWriteSize is 1 or 2 or 4 or 8
                && k + i.NativeWriteSize <= root + size && !Touches(value, root, size))
            {
                var width = i.NativeWriteSize;
                if (value is Immediate && !ReadBefore(graph, b, n, whole, root, size)) { drop.Add(i); if (trace) Console.Error.WriteLine($"  whole root: dead {i}"); continue; }
                if (SlotLeaf.Exact(type, k - root, width)) continue;
                if (SlotLeaf.WholeLeaves(type, k - root, width) && ConstantPiece(app, graph, b, i) is { } constantValue && constants.TryAdd(i, constantValue))
                { if (trace) Console.Error.WriteLine($"  whole root: constant {constantValue} {i}"); continue; }
                if (FieldCopy(app, graph, b, n, root, type) is { } copy)
                { foreach (var piece in copy.Pieces) fieldCopies.Add(piece); apply.Add(copy.Apply); if (trace) Console.Error.WriteLine($"  whole root: field copy {i}"); continue; }
                if (trace) Console.Error.WriteLine($"  whole root {root} refused by store {i}");
                return null;
            }
            if (i is { OpCode: OpCode.Move, Operands: [Register { Name: var readInto }, Register read] } && !readInto.StartsWith("stack_", StringComparison.Ordinal)
                && Offset(read, out var rk) && SlotLeaf.Exact(type, rk - root, i.NativeReadSize)) continue;
            if (trace) Console.Error.WriteLine($"  whole root {root} refused by {i}");
            return null;
        }
        return (drop, apply);
    }

    // the pieces of `x.f = v` (f a struct field of the root's type, v a frame struct of f's type) around the store at `at`: stores in
    // this block covering exactly f's bytes, each of a register loaded in this block from v's bytes at the same offset and width
    // (`ldur x8, [x29, #-0x50]; stur x8, [sp, #0x3c]; ldur w9, [x29, #-0x48]; str w9, [sp, #0x44]`), nothing writing v or f
    // between the first load and the last store. The last store becomes the whole `stack_R+fo = stack_V` (a struct-width write
    // the rewrite turns into [stack_R + fo]); the others go. Null when not that shape.
    private static (List<Instruction> Pieces, Action Apply)? FieldCopy(ApplicationAnalysisContext app, ISILControlFlowGraph graph, Block block, int at, int root, TypeAnalysisContext type)
    {
        if (block.Instructions[at] is not { Operands: [Register first, _] } || !Offset(first, out var firstOffset)) return null;
        // the innermost struct field (not a scalar) holding the store's bytes
        (long Offset, long Size, TypeAnalysisContext Type)? field = null;
        var owner = type; long ownerStart = 0; long relative = firstOffset - root; var storeWidth = block.Instructions[at].NativeWriteSize;
        for (var depth = 0; depth < 6 && owner is { IsValueType: true } && !owner.HasAnyGenericParameters() && owner is not GenericInstanceTypeAnalysisContext; depth++)
        {
            var holder = owner.Fields.Where(x => !x.IsStatic && (x.Attributes & System.Reflection.FieldAttributes.Literal) == 0 && x.Offset >= 0
                && x.FieldType.IsValueType && !x.FieldType.IsEnumType && !TypeSizes.IsScalarValueType(x.FieldType)
                && x.Offset <= relative && relative + storeWidth <= x.Offset + TypeSizes.UnboxedSize(x.FieldType, 8)).ToList();
            if (holder is not [var h]) break;
            field = (ownerStart + h.Offset, TypeSizes.UnboxedSize(h.FieldType, 8), h.FieldType);
            ownerStart += h.Offset; relative -= h.Offset; owner = h.FieldType;
        }
        var probe = new LocalVariable("field-copy-probe", new Register(null, "field-copy-probe"), type);
        if (field is { } candidate && (NestedFieldAccess.Find(type, probe, candidate.Offset, (int)candidate.Size) is not { } whole
                || whole.Field.FieldType != candidate.Type)) return null;
        if (field is not { } f || f.Size is <= 0 or > 64) return null;
        var covered = new bool[f.Size];
        var pieces = new List<Instruction>();
        var loadsAt = new List<int>();
        string? sourceName = null; int? sourceOffset = null;
        for (var n = 0; n < block.Instructions.Count; n++)
        {
            var store = block.Instructions[n];
            if (store is not { OpCode: OpCode.Move, Operands: [Register to, Register { Name: var valueName }] } || !Offset(to, out var k)) continue;
            var inner = k - root - f.Offset;
            if (inner < 0 || inner >= f.Size) continue;
            var width = store.NativeWriteSize;
            if (width is not (1 or 2 or 4 or 8) || inner + width > f.Size || Enumerable.Range(0, width).Any(x => covered[inner + x])) return null;
            // the value: a load of the source struct's bytes at the same inner offset and width
            int loadAt = -1; long baseOffset = 0;
            for (var m = n - 1; m >= 0; m--)
            {
                var d = block.Instructions[m];
                if (d.IsCall || d.OpCode == OpCode.IndirectCall) return null;
                if (d.Destination is not Register { Name: var dn } || dn != valueName) continue;
                if (d.NativeReadSize != width) return null;
                if (d is { OpCode: OpCode.Move, Operands: [_, Register slot] } && Offset(slot, out var so)) baseOffset = so - inner;
                else if (d is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: Register b, Index: null, Addend: var addend }] } && Offset(b, out var bo) && addend == inner)
                    baseOffset = bo;
                else return null;
                loadAt = m;
                break;
            }
            if (loadAt < 0) return null;
            if (sourceOffset != null && sourceOffset != baseOffset) return null;
            sourceOffset = (int)baseOffset;
            sourceName = SlotName((int)baseOffset);
            for (var x = 0; x < width; x++) covered[inner + x] = true;
            pieces.Add(store);
            loadsAt.Add(loadAt);
        }
        if (sourceName == null || sourceOffset is not { } src || !covered.All(x => x) || !pieces.Contains(block.Instructions[at])) return null;
        // the source is a frame struct of the field's type (OfType)
        var fieldStart = root + (int)f.Offset;
        if (src < fieldStart + f.Size && fieldStart < src + f.Size
            || !OfType(app, graph, sourceName, f.Type)) return null;
        var firstLoad = loadsAt.Min();
        var last = pieces.Select(p => block.Instructions.IndexOf(p)).Max();
        for (var n = firstLoad; n <= last; n++)
        {
            var x = block.Instructions[n];
            if (pieces.Contains(x)) continue;
            if (x.IsCall || x.OpCode == OpCode.IndirectCall || x.Destination is Register w && (Touches(w, src, f.Size) || Touches(w, fieldStart, f.Size))) return null;
        }
        var lastStore = block.Instructions[last];
        return (pieces, () =>
        {
            foreach (var piece in pieces.Where(p => !ReferenceEquals(p, lastStore))) { piece.OpCode = OpCode.Nop; piece.SetOperands(); piece.NativeReadSize = piece.NativeWriteSize = 0; }
            lastStore.SetOperands(new Register(null, SlotName(fieldStart)), new Register(null, sourceName));
            lastStore.NativeReadSize = 0;
            lastStore.NativeWriteSize = (int)f.Size;
        });
    }

    // a frame struct proven to be of `type`: set to default(T), the hidden return buffer of a call returning T, or the receiver
    // (&stack_V in X0) of a call of T's own instance method (`Vector3..ctor(&v, x, y, z)`)
    private static bool OfType(ApplicationAnalysisContext app, ISILControlFlowGraph graph, string slot, TypeAnalysisContext type)
    {
        foreach (var b in graph.Blocks)
        for (var n = 0; n < b.Instructions.Count; n++)
        {
            var x = b.Instructions[n];
            if (x is { OpCode: OpCode.Move, Operands: [Register { Name: var vn }, DefaultStructValue { Type: var vt }] } && vn == slot && TrivialConstructorRecovery.SameType(vt, type))
                return true;
            if (x is not { OpCode: OpCode.Call or OpCode.CallVoid, Operands: [Immediate target, ..] } || !app.MethodsByAddress.TryGetValue(target.UnsignedValue, out var callees)
                || callees.Count == 0) continue;
            if (x is { OpCode: OpCode.Call, Operands: [_, Register { Name: var buffer }, ..] } && buffer == slot && callees.All(c => TrivialConstructorRecovery.SameType(c.ReturnType, type)))
                return true;
            if (callees.All(c => !c.IsStatic && TrivialConstructorRecovery.SameType(c.DeclaringType, type))
                && Last(b, n, "X0") is { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: Register { Name: var receiver } }] } && receiver == slot)
                return true;
        }
        return false;
    }

    // a read of the region reachable from position `at` of `block` before the whole move `whole` writes it again
    private static bool ReadBefore(ISILControlFlowGraph graph, Block block, int at, Instruction whole, int root, long size)
    {
        var seen = new HashSet<Block>();
        var work = new Stack<(Block Block, int From)>();
        work.Push((block, at + 1));
        while (work.Count > 0)
        {
            var (b, from) = work.Pop();
            var stopped = false;
            for (var k = from; k < b.Instructions.Count && !stopped; k++)
            {
                var i = b.Instructions[k];
                if (ReferenceEquals(i, whole)) { stopped = true; continue; }
                for (var o = 0; o < i.Operands.Count; o++)
                    if (Touches(i.Operands[o], root, size) && !(o == 0 && i.Destination is Register && i.OpCode == OpCode.Move)) return true;
            }
            if (stopped) continue;
            foreach (var next in b.Successors) if (seen.Add(next)) work.Push((next, 0));
        }
        return false;
    }

    // every use of the address in `name` (from position `at` of `block` until it is written again) is by a GC write barrier: the
    // barrier call itself, or `mov x0, name` whose next call in the block is the barrier
    private static bool BarrierOnly(ISILControlFlowGraph graph, Block block, int at, string name, int depth = 0)
    {
        var callerSaved = name.StartsWith("X", StringComparison.Ordinal) && int.TryParse(name.AsSpan(1), out var number) && number <= 18;
        var seen = new HashSet<Block>();
        var work = new Stack<(Block Block, int From)>();
        work.Push((block, at + 1));
        while (work.Count > 0)
        {
            var (b, from) = work.Pop();
            var killed = false;
            for (var k = from; k < b.Instructions.Count && !killed; k++)
            {
                var i = b.Instructions[k];
                var isCall = i.IsCall || i.OpCode == OpCode.IndirectCall;
                var reads = i.Operands.Select((o, x) => (o, x)).Any(p => p.o is Register { Name: var rn } && rn == name && !(p.x == 0 && i.Destination is Register && !isCall)
                    || p.o is MemoryOperand { Base: Register { Name: var mb } } && mb == name);
                if (reads)
                {
                    if (isCall && !IsBarrierLike(i)) return false;
                    // (gap-verify r4) spilled to a frame slot of its own (`str x8, [sp, #0x18]` before a loop, `ldr x0, [sp, #0x18]`
                    // before each barrier: StartLoadAllCharacter's &simpleParam.modelID): every reload of that slot is barrier-only
                    if (!isCall && i is { OpCode: OpCode.Move, Operands: [Register { Name: var spill } spillSlot, Register] } && Offset(spillSlot, out var spillAt)
                        && i.NativeWriteSize == 8 && depth < 2 && SpillBarrierOnly(graph, i, spill, spillAt, depth)) { }
                    else if (!isCall)
                    {
                        if (i is not { OpCode: OpCode.Move, Operands: [Register { Name: "X0" }, Register] }) return false;
                        var next = b.Instructions.Skip(k + 1).FirstOrDefault(x => x.IsCall || x.OpCode == OpCode.IndirectCall || x.Destination is Register { Name: "X0" });
                        if (next == null || !next.IsCall || !IsBarrierLike(next)) return false;
                    }
                }
                if (i.Destination is Register { Name: var w } && w == name || isCall && callerSaved) killed = true;
            }
            if (killed) continue;
            foreach (var next in b.Successors) if (seen.Add(next)) work.Push((next, 0));
        }
        return true;
    }

    // (gap-verify r4) the slot `spill` written only by `write` (8 bytes, no other access of its bytes but whole 8-byte reloads, its
    // address never taken), each reload's register used only by GC write barriers
    private static bool SpillBarrierOnly(ISILControlFlowGraph graph, Instruction write, string spill, int spillAt, int depth)
    {
        if (AddressTaken(graph, spillAt, 8)) return false;
        foreach (var b in graph.Blocks)
        for (var n = 0; n < b.Instructions.Count; n++)
        {
            var i = b.Instructions[n];
            if (ReferenceEquals(i, write) || !i.Operands.Any(o => Touches(o, spillAt - 7, 15))) continue;
            if (i is { OpCode: OpCode.Move, Operands: [Register { Name: var into }, Register { Name: var from }] } && from == spill && i.NativeReadSize == 8
                && !into.StartsWith("stack_", StringComparison.Ordinal) && BarrierOnly(graph, b, n, into, depth + 1)) continue;
            return false;
        }
        return true;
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
                // (gap-verify r4) a call cannot write frame bytes whose address is never taken (BattleCharacterSystem
                // .StartLoadAllCharacter: the TrainerSimpleParam copy is spilled to sp slots around the Tuple`3 allocation, then
                // reloaded into the argument area): scanned past; else the copy ends here
                if (store.IsCall) { if (AddressTaken(graph, destination, size)) break; continue; }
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
                // (2026-12-04 gap-boot r4: ParticleMoveRelativePoke) a field store into the source between the loads (`str w0, [sp, #0x34]`
                // = opt.m_vposSub between `ldp x9, x8, [sp, #0x40]` and `ldp x9, x8, [sp, #0x30]`) is fine when no piece loaded its
                // bytes before it: the whole move at the last piece reads the same bytes
                var pieceLoads = pieces.Select(p => LoadOf(here, here.Instructions.IndexOf(p), ((Register)p.Operands[1]).Name)!).ToList();
                for (var x = firstLoad; x <= lastAt; x++)
                {
                    if (here.Instructions[x].Destination is not { } w || !Touches(w, src, size)) continue;
                    if (w is not Register wr || !Offset(wr, out var wk) || here.Instructions[x].NativeWriteSize is not (1 or 2 or 4 or 8)) return null;
                    var ww = here.Instructions[x].NativeWriteSize;
                    if (pieceLoads.Any(l => here.Instructions.IndexOf(l) < x && Offset((Register)l.Operands[1], out var lk)
                            && lk < wk + ww && wk < lk + l.NativeReadSize)) return null;
                }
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
            if (Environment.GetEnvironmentVariable("CPP2IL_TRACE_COPYCHAIN") == "1")
                Console.Error.WriteLine($"  findcopy idom of {current.ID}: {idom?.ID} touched by {graph.Blocks.Where(x => idom != null && !ReferenceEquals(x, idom) && dominance.Dominates(idom, x) && !dominance.Dominates(current, x)).SelectMany(x => x.Instructions).FirstOrDefault(i => i.Operands.Any(o => Touches(o, destination, size)))}");
            if (idom == null || idom == graph.EntryBlock) return null;
            if (graph.Blocks.Where(x => !ReferenceEquals(x, idom) && dominance.Dominates(idom, x) && !dominance.Dominates(current, x))
                    .SelectMany(x => x.Instructions).Any(i => i.Operands.Any(o => Touches(o, destination, size)))) return null;
            block = idom;
            before = block.Instructions.Count;
        }
        return null;
    }

    // (2026-12-04 gap-boot r4: BattleSequenceSystem.BTL_SEQ_FUNC_DEF_PokemonMoveRelativePoke, `pViewSystem.SeqComFunc_MoveRelativePoke(
    // model, frame, opt, false)` with opt a 48-byte RELARIVE_POKE_OPTION) the method an interface call reaches, before SSA: the
    // dispatch `IndirectCall Xt` with `Xt = [Xb]` (the VirtualInvokeData's method pointer) and Xb, on every path, either the
    // result of the slow lookup `Call helper(obj, interface, slot)` - X1 loaded from the interface class cell `[Xc]`, Xc a GOT
    // entry holding the class's metadata usage, X2 the slot - or the fast path's `Add Xb, Xk, vtable` (the inlined
    // interface_offsets match, `+ slot` added in that block). All slow paths must agree on interface and slot.
    internal static MethodAnalysisContext? InterfaceCallee(MethodAnalysisContext method, ISILControlFlowGraph graph, Block block, int at)
    {
        if (block.Instructions[at] is not { OpCode: OpCode.IndirectCall, Operands: [Register { Name: var targetName }, ..] }
            || Last(block, at, targetName) is not { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: Register { Name: var dataName }, Index: null, Addend: 0 }] } load
            || load.NativeReadSize != 8) return null;
        var layout = RuntimeMetadataLayout.For(method);
        if (!layout.IsVerified64 || ReachingDefinitions(graph, block, block.Instructions.IndexOf(load), dataName) is not { Count: > 0 } sources) return null;
        TypeAnalysisContext? declaring = null; long? slot = null; var fast = new List<(Block Block, int Index)>();
        foreach (var (b, k) in sources)
        {
            var definition = b.Instructions[k];
            if (definition is { OpCode: OpCode.Add, Operands: [_, Register, Immediate { Value: var vtable }] } && vtable == layout.VTable) { fast.Add((b, k)); continue; }
            if (definition is not { OpCode: OpCode.Call, Operands: [Immediate, Register { Name: "X0" }, ..] } || dataName != "X0"
                || ReachingDefinitions(graph, b, k, "X2") is not { Count: > 0 } slots
                || slots.Select(s => s.Block.Instructions[s.Index]).Any(s => s is not { OpCode: OpCode.Move, Operands: [_, Immediate] })
                || slots.Select(s => ((Immediate)s.Block.Instructions[s.Index].Operands[1]).Value).Distinct().ToList() is not [var thisSlot]
                || InterfaceClassAt(method, graph, b, k) is not { } thisInterface) return null;
            if (slot != null && (slot != thisSlot || !ReferenceEquals(declaring, thisInterface))) return null;
            slot = thisSlot; declaring = thisInterface;
        }
        if (slot is not { } s1 || declaring == null || s1 is < 0 or > ushort.MaxValue
            || !(declaring is GenericInstanceTypeAnalysisContext { GenericType.IsInterface: true } || declaring.IsInterface)) return null;
        // each fast path adds the same slot to the matched interface offset in its block (folded away for slot 0)
        foreach (var (b, k) in fast)
            if (s1 != 0 && !b.Instructions.Take(k).Any(i => i is { OpCode: OpCode.Add, Operands: [Register, Register, Immediate { Value: var added }] } && added == s1))
                return null;
        return InterfaceDispatchRecovery.ResolveInterfaceSlot(declaring, (int)s1);
    }

    // the interface class X1 holds at the slow lookup call: `X1 = [Xc]`, Xc loaded from one GOT entry on every path
    private static TypeAnalysisContext? InterfaceClassAt(MethodAnalysisContext method, ISILControlFlowGraph graph, Block block, int at)
    {
        if (ReachingDefinitions(graph, block, at, "X1") is not { Count: > 0 } classes) return null;
        ulong? got = null;
        foreach (var (b, k) in classes)
        {
            if (b.Instructions[k] is not { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: Register { Name: var cell }, Index: null, Addend: 0 }] }
                || ReachingDefinitions(graph, b, k, cell) is not { Count: > 0 } cells) return null;
            foreach (var (cb, ck) in cells)
            {
                if (cb.Instructions[ck] is not { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: null, Index: null } entry] } || cb.Instructions[ck].NativeReadSize != 8) return null;
                var address = unchecked((ulong)entry.Addend);
                if (got != null && got != address) return null;
                got = address;
            }
        }
        var binary = method.AppContext.Binary;
        if (got is not { } g || !binary.TryMapVirtualAddressToRaw(g, out _)) return null;
        var usage = binary.ReadPointerAtVirtualAddress(g);
        return usage == 0 || method.AppContext.LibCpp2IlContext.GetTypeGlobalByAddress(usage) is not { } global ? null : method.AppContext.ResolveIl2CppType(global);
    }

    // the instructions whose write of `name` reaches position `at` of `block` (every path back; a call in between ends a
    // caller-saved register's value, and is its definition only as X0 of a Call); null when one path reaches the entry or
    // the walk is too long
    private static List<(Block Block, int Index)>? ReachingDefinitions(ISILControlFlowGraph graph, Block block, int at, string name)
    {
        var found = new List<(Block, int)>();
        var seen = new HashSet<Block>();
        var work = new Stack<(Block Block, int Before)>();
        work.Push((block, at));
        var callerSaved = name.StartsWith("V", StringComparison.Ordinal)
            || name.StartsWith("X", StringComparison.Ordinal) && int.TryParse(name.AsSpan(1), out var number) && number <= 18;
        while (work.Count > 0)
        {
            var (b, before) = work.Pop();
            var done = false;
            for (var k = before - 1; k >= 0 && !done; k--)
            {
                var instruction = b.Instructions[k];
                if (instruction.IsCall || instruction.OpCode == OpCode.IndirectCall)
                {
                    if (name == "X0" && instruction.OpCode == OpCode.Call && instruction.Operands is [Immediate, Register { Name: "X0" }, ..]) { found.Add((b, k)); done = true; continue; }
                    if (callerSaved) return null;
                }
                if (instruction.Destination is Register { Name: var written } && written == name) { found.Add((b, k)); done = true; }
            }
            if (done) continue;
            if (b.Predecessors.Count == 0 || seen.Count > 96) return null;
            foreach (var p in b.Predecessors) if (seen.Add(p)) work.Push((p, p.Instructions.Count));
        }
        return found;
    }

    // (gap-verify r4) an address of a byte of [start, start + size) anywhere in the method
    private static bool AddressTaken(ISILControlFlowGraph graph, int start, long size)
        => graph.Instructions.Any(i => i.Operands.Any(o => o is AddressOf { Target: Register t } && Offset(t, out var k) && k >= start && k < start + size));

    private sealed record Spread(Block Home, DominatorInfo Dominance)
    {
        public bool Allowed(Block block, Instruction store)
            => ReferenceEquals(block, Home) || Dominance.Dominates(Home, block)
               || store.Operands[1] is Immediate || store.Operands[1] is Register { Name: var v } && ConstantRegister(block, block.Instructions.IndexOf(store), v);
    }

    private static bool ConstantRegister(Block block, int at, string name)
    {
        for (var n = at - 1; n >= 0; n--)
        {
            var i = block.Instructions[n];
            if (i.IsCall) return false;
            if (i.Destination is Register { Name: var w } && w == name) return i is { OpCode: OpCode.Move, Operands: [_, Immediate] };
        }
        return false;
    }

    // (gap-verify r4) the root's stores spread over several blocks: the one block whose plain slot stores alone cover all its bytes
    // and that dominates the chain's load block and every other block with a non-constant store to it; null when there is none or
    // the root is stored to in one block only (the plain rule)
    private static Spread? MultiBlockRoot(ISILControlFlowGraph graph, int root, long size, HashSet<Instruction?>? loads, Block loadBlock)
    {
        var storeBlocks = new List<Block>();
        var covering = new List<Block>();
        foreach (var b in graph.Blocks)
        {
            var covered = new bool[size]; var any = false;
            foreach (var i in b.Instructions)
            {
                if (i is not { OpCode: OpCode.Move, Operands: [Register r, _] } || !Offset(r, out var k) || k < root || k >= root + size) continue;
                any = true;
                if (i.NativeWriteSize is 1 or 2 or 4 or 8 && k + i.NativeWriteSize <= root + size)
                    for (var x = 0; x < i.NativeWriteSize; x++) covered[k - root + x] = true;
            }
            if (!any) continue;
            storeBlocks.Add(b);
            if (covered.All(x => x)) covering.Add(b);
        }
        var trace = Environment.GetEnvironmentVariable("CPP2IL_TRACE_COPYCHAIN") == "1";
        if (trace) Console.Error.WriteLine($"  spread root {root}: covering {string.Join(",", covering.Select(b => b.ID))} store blocks {string.Join(",", storeBlocks.Select(b => b.ID))} load block {loadBlock.ID}");
        if (covering.Count == 0 || storeBlocks.Count < 2) return null;
        var dominance = new DominatorInfo(graph);
        // the covering block nearest the loads: it dominates them and every other covering block that does dominates it (a frame
        // zeroing in the prologue, then `new T()` again in the loop)
        var candidates = covering.Where(c => ReferenceEquals(c, loadBlock) || dominance.Dominates(c, loadBlock)).ToList();
        var home = candidates.FirstOrDefault(c => candidates.All(o => ReferenceEquals(o, c) || dominance.Dominates(o, c)));
        if (home == null) { if (trace) Console.Error.WriteLine("  spread: no covering block dominating the loads"); return null; }
        return new Spread(home, dominance);
    }

    private static bool Touches(IOperand operand, int start, long size) => operand switch
    {
        Register r => Offset(r, out var k) && k >= start && k < start + size,
        AddressOf { Target: Register t } => Offset(t, out var k2) && k2 >= start && k2 < start + size,
        MemoryOperand { Base: Register b } => Offset(b, out var k3) && k3 >= start && k3 < start + size,
        _ => false,
    };

    // a call of the GC write barrier: (x0 = field address, x1 = value), nothing returned - recognised by its key function address
    private static ulong _barrier;
    private static bool IsBarrierLike(Instruction call) => call.Operands[0] is Immediate { UnsignedValue: var t } && t == _barrier && t != 0;

    // the stored value is a constant: an immediate, a register last set to one, or a register loaded from a frame slot written
    // exactly once in the method, with such a constant
    private static long? ConstantPiece(ApplicationAnalysisContext app, ISILControlFlowGraph graph, Block block, Instruction store)
    {
        long? Constant(Block b, int at, IOperand value, int depth)
        {
            if (value is Immediate immediate) return immediate.Value;
            if (depth > 2 || value is not Register { Name: var name }) return null;
            for (var n = at - 1; n >= 0; n--)
            {
                var i = b.Instructions[n];
                if (i.IsCall) return null;
                if (i.Destination is not Register { Name: var w } || w != name) continue;
                if (i is { OpCode: OpCode.Move, Operands: [_, Immediate set] }) return set.Value;
                if (i is not { OpCode: OpCode.Move, Operands: [_, Register slot] } || !slot.Name.StartsWith("stack_", StringComparison.Ordinal)
                    || i.NativeReadSize != store.NativeWriteSize) return null;
                if (!Offset(slot, out var so)) return null;
                var width = store.NativeWriteSize;
                // (2026-12-04 gap-boot r4) a frame struct around the slot that a call may write through its address (the Vector3
                // constructor on &v after `v = default`): its bytes are not the constant stored before
                if (WrittenThroughAddress(app, graph, so)) return null;
                // every write of the bytes [so, so + width): the ones of exactly this slot and width give the value (one write -
                // followed through - or the same immediate every time); narrower ones (this slot or ones inside it) must all be
                // zero, and then only a zero value is known
                var all = graph.Blocks.SelectMany(x => x.Instructions.Select(y => (x, y)))
                    .Where(p => p.y.Destination is Register dr && Offset(dr, out var dk) && dk < so + width && so < dk + System.Math.Max(1, p.y.NativeWriteSize)).ToList();
                var full = all.Where(p => ((Register)p.y.Destination!).Name == slot.Name && p.y.NativeWriteSize == width).ToList();
                var partial = all.Except(full).ToList();
                if (full.Count == 0 || partial.Any(p => p.y.Operands[1] is not Immediate { Value: 0 }
                        || !Offset((Register)p.y.Destination!, out var pk) || pk < so || pk + p.y.NativeWriteSize > so + width)) return null;
                long? whole = full.Count == 1 ? Constant(full[0].x, full[0].x.Instructions.IndexOf(full[0].y), full[0].y.Operands[1], depth + 1)
                    : full.All(p => p.y.Operands[1] is Immediate) && full.Select(p => ((Immediate)p.y.Operands[1]).Value).Distinct().Count() == 1
                        ? ((Immediate)full[0].y.Operands[1]).Value : null;
                return partial.Count > 0 && whole != 0 ? null : whole;
            }
            return null;
        }
        return Constant(block, block.Instructions.IndexOf(store), store.Operands[1], 0);
    }

    // (2026-12-04 gap-boot r4) a call may write frame byte `at` through an address it is handed: a struct method's receiver or a
    // `ref` argument whose referent covers it, or any frame address within 256 bytes below it handed to a call whose target is
    // not known (an indirect call, an unmapped address); a by-value aggregate's copy and GC write barriers write nothing of ours
    private static bool WrittenThroughAddress(ApplicationAnalysisContext app, ISILControlFlowGraph graph, int at)
    {
        var resolver = app.InstructionSet.CallingConventionResolver as Arm64CallingConventionResolver;
        foreach (var b in graph.Blocks)
        for (var n = 0; n < b.Instructions.Count; n++)
        {
            var call = b.Instructions[n];
            if (!call.IsCall && call.OpCode != OpCode.IndirectCall || IsBarrierLike(call)) continue;
            int? AddressIn(string register) => Last(b, n, register) is { Operands: [_, AddressOf { Target: Register t }] } && Offset(t, out var tk) ? tk : null;
            MethodAnalysisContext? callee = call.Operands is [Immediate target, ..] && app.MethodsByAddress.TryGetValue(target.UnsignedValue, out var callees)
                && callees.Count > 0 ? NewArmV8InstructionSet.RepresentativeCallee(callees) : null;
            if (callee == null || resolver == null)
            {
                foreach (var register in new[] { "X0", "X1", "X2", "X3", "X4", "X5", "X6", "X7", "X8" })
                    if (AddressIn(register) is { } t && t <= at && at - t < 256) return true;
                continue;
            }
            var managed = resolver.ResolveForManaged(callee);
            var thisOffset = callee.IsStatic ? 0 : 1;
            if (!callee.IsStatic && callee.DeclaringType is { IsValueType: true } receiver && managed.Length > 0 && managed[0] is Register { Name: var r0 }
                && AddressIn(r0) is { } rt && rt <= at && at < rt + Math.Max(1, TypeSizes.UnboxedSize(receiver, 8))) return true;
            for (var p = 0; p < callee.Parameters.Count && p + thisOffset < managed.Length; p++)
                if (callee.Parameters[p].ParameterType is ByRefTypeAnalysisContext { ElementType: var referent } && managed[p + thisOffset] is Register { Name: var rp }
                    && AddressIn(rp) is { } pt && pt <= at && at < pt + (referent.IsValueType ? Math.Max(1, TypeSizes.UnboxedSize(referent, 8)) : 8)) return true;
        }
        return false;
    }

    // every write of the slot stores an immediate or a register last set by something other than a load (a new array, a call's
    // result, arithmetic): the slot holds values made here
    private static bool PrimarySlot(ISILControlFlowGraph graph, string slot)
    {
        foreach (var b in graph.Blocks)
        for (var n = 0; n < b.Instructions.Count; n++)
        {
            var w = b.Instructions[n];
            if (w.Destination is not Register { Name: var dn } || dn != slot) continue;
            if (w.Operands[1] is Immediate) continue;
            if (w.Operands[1] is not Register { Name: var vn }) return false;
            for (var k = n - 1; k >= 0; k--)
            {
                var d = b.Instructions[k];
                if (d.Destination is not Register { Name: var dd } || dd != vn) { if (d.IsCall && vn is "X0" or "X1") break; continue; }
                if (d.OpCode == OpCode.Move && d.Operands.Count == 2 && (d.Operands[1] is MemoryOperand
                        || d.Operands[1] is Register loadedFrom && loadedFrom.Name.StartsWith("stack_", StringComparison.Ordinal))) return false;
                break;
            }
        }
        return true;
    }

    // the register's last write before `at` in `block` is a load through a non-frame base ([x21, #0x18])
    private static bool HeapLoadOf(Block block, int at, string name)
    {
        for (var n = at - 1; n >= 0; n--)
        {
            var i = block.Instructions[n];
            if (i.IsCall) return false;
            if (i.Destination is Register { Name: var w } && w == name)
                // (a frame region already modelled as one struct - [stack_R + k] from the memcpy pass - is such a copy too)
                return i is { OpCode: OpCode.Move, Operands: [_, MemoryOperand] };
        }
        return false;
    }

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
