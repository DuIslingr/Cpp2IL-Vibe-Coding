using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL;

namespace Cpp2IL.Core.Analysis;

// (gap-calls r3) `switch (cmd) { case A: return new D(M_A); case B: return new D(M_B); ... }`: clang sinks the common
// `new D(this, method)` into ONE returning tail and leaves each case only `adrp x21, slot; ldr x21, [x21, #lo]` - the GOT
// slot of its MethodInfo variable - so the tail reads [x21] through a phi of ~200 different metadata usages, which no
// resolver can name (BTL_CLIENT.dispatchServerCmdProc, MainModule.setup_comm_*: "Unmanaged memory load: [slot]").
// Before SSA, that tail - a chain of blocks ending in a return, entered only at its head - is copied into each predecessor
// edge when a register it reads before writing is, on EVERY incoming path, last written by a load of a GOT slot holding a
// MethodInfo metadata usage, and those slots differ. Each copy then sees one exact usage. A copy of straight-line code that
// returns changes no behaviour; nothing else is touched.
public static class MetadataSelectTailDuplication
{
    private const int MaxTailInstructions = 96;
    private const int MaxPredecessors = 512;

    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary is not LibCpp2IL.NintendoSwitch.NsoFile) return 0;
        var count = 0;
        foreach (var head in graph.Blocks.ToArray())
            if (Duplicate(method, graph, head)) count++;
        return count;
    }

    // (gap-verify r6) the same select for a STORE that opens a merge block: `if (a) { ...; x8 = this + 0x2d4; } else { ...; x8 = this
    // + 0x284; } [x8] = 0` (FieldPlayerEntity.OnLateUpdate clears _crossInputVectol or another 8-byte field through one shared
    // `str xzr, [x8]`): one address web would be a phi of two field addresses, which no field names (the store became a marker;
    // before r5 it was lowered as `x8 = 0` - silently dropped). When the merge block's first instruction (after nops) is a store
    // through a register that every predecessor - each entering by a plain jump or falling through, the merge its only successor -
    // last set to S + k with a different k, the store moves to the end of each predecessor (nothing runs in between, so every
    // register holds the same value there); each copy then stores through its own field address.
    public static int HoistSelectedAddressStores(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary is not LibCpp2IL.NintendoSwitch.NsoFile) return 0;
        var count = 0;
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        foreach (var head in graph.Blocks.ToArray())
        {
            if (head == graph.EntryBlock || head == graph.ExitBlock || head.Predecessors.Count is < 2 or > MaxPredecessors
                || head.Predecessors.Distinct().Count() != head.Predecessors.Count || head.Predecessors.Contains(head)) continue;
            var at = head.Instructions.FindIndex(i => i.OpCode != OpCode.Nop);
            if (at < 0 || head.Instructions[at] is not { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: Register address, Index: null } , var value] } store
                || value is MemoryOperand || store.NativeWriteSize == 0) continue;
            var origins = new HashSet<string>();
            var ok = true;
            foreach (var predecessor in head.Predecessors)
            {
                var last = predecessor.Instructions.LastOrDefault();
                if (predecessor == graph.EntryBlock || predecessor.Successors is not [var only] || only != head
                    || last is { OpCode: OpCode.ConditionalJump or OpCode.IndirectJump or OpCode.Return } || last?.IsCall == true
                    || AddressOrigin(graph, predecessor, address.Name ?? "") is not { } origin || !origin.StartsWith("add:", System.StringComparison.Ordinal))
                { ok = false; break; }
                origins.Add(origin);
            }
            if (!ok || origins.Count < 2) continue;
            foreach (var predecessor in head.Predecessors)
            {
                var copy = store.CloneWithIndex(nextIndex++);
                var end = predecessor.Instructions.Count;
                if (end > 0 && predecessor.Instructions[end - 1].OpCode == OpCode.Jump) end--;
                predecessor.Instructions.Insert(end, copy);
                predecessor.CalculateBlockType();
            }
            head.Instructions.RemoveAt(at);
            head.CalculateBlockType();
            count++;
        }
        return count;
    }

    private static bool Duplicate(MethodAnalysisContext method, ISILControlFlowGraph graph, Block head)
    {
        if (head == graph.EntryBlock || head == graph.ExitBlock || head.Predecessors.Count is < 2 or > MaxPredecessors
            || head.Predecessors.Distinct().Count() != head.Predecessors.Count || head.Predecessors.Contains(head)) return false;
        // the tail: head, then single-entry single-exit blocks, up to a return or to the block where paths meet again
        // (MainModule.setup_comm_single builds the delegate, then goes on with the rest of the method)
        var chain = new List<Block> { head };
        var total = head.Instructions.Count;
        // (2026-12-04 gap-boot r2) the index of the first block of the chain that other paths enter too (-1: none). A merge is
        // taken into the tail only when from it on the code runs straight (single successors, no other entries) to a return:
        // each copy then carries the merge's code too, while the original stays for the merge's other predecessors
        // (MainModule.setSubProcForSetup: five cases load their MethodInfo slot and meet at `mov x20, x0`; the multi case picks
        // one of two slots with a csel and joins one instruction later, at the shared `new SubProc(this, m)` tail)
        var sharedFrom = -1;
        for (var current = head; ;)
        {
            if (current.Instructions.LastOrDefault()?.OpCode is OpCode.IndirectJump) return false;
            // (gap-calls r8) a tail block ending in a branch ends the tail: every copy branches to the same two blocks (TitlePlayer:
            // the shared allocation is followed by the next class-init test)
            if (current.Instructions.LastOrDefault() is { OpCode: OpCode.ConditionalJump } branch)
            {
                if (branch.Operands.Count == 0 || branch.Operands[0] is not Block taken || current.Successors.Count != 2
                    || current.Successors.Count(b => b != taken) != 1 || chain.Contains(taken) || current.Successors.Any(b => b == graph.ExitBlock || b == head)) return false;
                break;
            }
            if (current.Instructions.LastOrDefault()?.OpCode == OpCode.Return && current.Successors is [var exit] && exit == graph.ExitBlock) break;
            if (current.Successors is not [var next] || next == graph.ExitBlock || chain.Contains(next) || next == head) return false;
            if (next.Predecessors is not [var only] || only != current)
            {
                // a merge: the copies jump there - or, when it runs straight to a return, each copy carries it
                var straight = new List<Block>();
                var straightTotal = total;
                for (var probe = next; ; )
                {
                    if (chain.Contains(probe) || probe == head || probe == graph.ExitBlock || straight.Count > 0 && probe.Predecessors.Count != 1
                        || probe.Instructions.Any(i => i.OpCode is OpCode.IndirectJump or OpCode.Phi or OpCode.ConditionalJump)) { straight.Clear(); break; }
                    straight.Add(probe);
                    straightTotal += probe.Instructions.Count;
                    if (straightTotal > MaxTailInstructions) { straight.Clear(); break; }
                    if (probe.Instructions.LastOrDefault()?.OpCode == OpCode.Return && probe.Successors is [var probeExit] && probeExit == graph.ExitBlock) break;
                    if (probe.Successors is not [var probeNext]) { straight.Clear(); break; }
                    probe = probeNext;
                }
                if (straight.Count > 0)
                {
                    sharedFrom = chain.Count;
                    chain.AddRange(straight);
                    total = straightTotal;
                }
                break;
            }
            // a branching block is not copied: the copies jump to it, and it becomes the merge
            if (next.Instructions.LastOrDefault()?.OpCode is OpCode.ConditionalJump or OpCode.IndirectJump) break;
            chain.Add(next);
            total += next.Instructions.Count;
            if (total > MaxTailInstructions) return false;
            current = next;
        }
        if (total > MaxTailInstructions || chain.SelectMany(b => b.Instructions).Any(i => i.OpCode is OpCode.IndirectJump or OpCode.Phi)) return false;
        // registers the tail reads before it writes them
        var written = new HashSet<string>();
        var readFirst = new HashSet<string>();
        foreach (var instruction in chain.SelectMany(b => b.Instructions))
        {
            foreach (var name in Reads(instruction)) if (!written.Contains(name)) readFirst.Add(name);
            if (instruction.Destination is Register destination) written.Add(destination.Name);
        }
        // one of them selected per edge: a MethodInfo GOT slot load, different slots
        var objectNew = method.AppContext.GetOrCreateKeyFunctionAddresses().il2cpp_codegen_object_new;
        var tracing = System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_ANALYSIS_RVAS")?.Contains(method.UnderlyingPointer.ToString("X")) == true;
        if (tracing) System.Console.Error.WriteLine($"TailDup head {head.ID} chain {string.Join(",", chain.Select(b => b.ID))} total {total} reads {string.Join(",", readFirst)}");
        var selector = readFirst.FirstOrDefault(name =>
        {
            var origins = new HashSet<string>();
            foreach (var predecessor in head.Predecessors)
            {
                if (tracing) System.Console.Error.WriteLine($"  {name} from {predecessor.ID}: {Origin(graph, predecessor, predecessor.Instructions.Count, name, method, objectNew)}");
                if (Origin(graph, predecessor, predecessor.Instructions.Count, name, method, objectNew) is not { } origin) return false;
                origins.Add(origin);
            }
            // allocations only when the tail's first call takes that very register (the merged object's constructor)
            if (origins.Any(o => o.StartsWith("new:")) && !FirstCallTakes(chain, name)) return false;
            // (gap-calls r8) classes only as the class argument (X0) of the tail's first call, the allocation itself
            if (origins.Any(o => o.StartsWith("klass:")) && (!origins.All(o => o.StartsWith("klass:")) || name != "X0"
                    || objectNew == 0 || FirstCall(chain) is not { Operands: [Immediate { UnsignedValue: var allocator }, ..] } || allocator != objectNew
                    || !FirstCallTakes(chain, name))) return false;
            return origins.Count >= 2;
        });
        // (gap-verify r4) or a tiny returning load tail `ldr w0, [x0]; ret` that switch cases enter with the address of their own
        // field in the base register (`add x0, x0, #k` before falling into it, or the entry value untouched): one shared address web
        // would read a phi of field addresses of one struct, which the typing gives a single field (MotionTimingData.GetTiming:
        // the case reading offset 0 and the case adding 0x40 share `ldr w0, [x0]; ret` - both read Buturi01). Each copy reads its own
        selector ??= TinyLoadTail(chain, total, sharedFrom) ? readFirst.FirstOrDefault(name =>
        {
            if (!LoadsThroughBeforeWrite(chain, name)) return false;
            var origins = new HashSet<string>();
            foreach (var predecessor in head.Predecessors)
            {
                var origin = AddressOrigin(graph, predecessor, name);
                if (tracing) System.Console.Error.WriteLine($"  {name} address from {predecessor.ID}: {origin}");
                if (origin == null) return false;
                origins.Add(origin);
            }
            return origins.Count >= 2;
        }) : null;
        // (gap-battleui) or a virtual call whose slot the paths select: `if (c) OnShow(); else OnHide();` - clang loads each arm's
        // vtable slot (`ldp x9, x1, [x8, #0x1e0]` / `[x8, #0x1f0]`) and shares one `blr x9` tail (BattleViewUICanvasBase's
        // <PlayTransitionAnimation>b__0): the call target is a phi of two slot reads, which no dispatch resolver names. The tail's
        // first call is indirect through a register it has not written, and on every incoming edge that register was last
        // loaded from one base register plus a different immediate - each copy then dispatches through its own slot
        // (Reads skips a call's operand 0, the target: the target register must just not be written before the call)
        selector ??= FirstIndirectCallTarget(chain) is { } callTarget && !WrittenBeforeFirstCall(chain, callTarget) ? VirtualSlotSelector() : null;
        string? VirtualSlotSelector()
        {
            var name = FirstIndirectCallTarget(chain)!;
            var origins = new HashSet<long>();
            string? slotBase = null;
            foreach (var predecessor in head.Predecessors)
            {
                var origin = SlotOrigin(graph, predecessor, name);
                if (tracing) System.Console.Error.WriteLine($"  {name} slot from {predecessor.ID}: {origin}");
                if (origin is not var (baseName, addend) || slotBase != null && slotBase != baseName) return null;
                slotBase = baseName;
                origins.Add(addend);
            }
            return origins.Count >= 2 ? name : null;
        }
        if (selector == null) return false;
        // every predecessor reaches the head by a plain jump, a conditional jump or falling through
        foreach (var predecessor in head.Predecessors)
            if (predecessor.Instructions.LastOrDefault() is { OpCode: OpCode.IndirectJump or OpCode.Return })
                return false;

        var nextId = graph.Blocks.Max(b => b.ID) + 1;
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        foreach (var predecessor in head.Predecessors.ToArray())
        {
            var copies = chain.Select(original => new Block
            {
                ID = nextId++,
                Instructions = original.Instructions.Select(i => i.CloneWithIndex(nextIndex++)).ToList(),
            }).ToList();
            for (var n = 0; n + 1 < copies.Count; n++)
            {
                copies[n].Successors = [copies[n + 1]];
                copies[n + 1].Predecessors = [copies[n]];
                RetargetJumps(copies[n], chain[n + 1], copies[n + 1]);
            }
            // the copy's end: the same return, or a jump to the same merge block
            var end = chain[^1];
            copies[^1].Successors = end.Successors.ToList();
            foreach (var successor in end.Successors) successor.Predecessors.Add(copies[^1]);
            if (end.Instructions.LastOrDefault() is { OpCode: OpCode.ConditionalJump, Operands: [Block taken, ..] })
            {
                // the branch's fall-through edge becomes an explicit jump in a block of its own right after the copy
                var fallThrough = end.Successors.First(b => b != taken);
                var trampoline = new Block { ID = nextId++, Instructions = [new Instruction(nextIndex++, OpCode.Jump, fallThrough)
                    { NativeAddress = end.Instructions[^1].NativeAddress }], Predecessors = [copies[^1]], Successors = [fallThrough] };
                for (var s = 0; s < copies[^1].Successors.Count; s++)
                    if (copies[^1].Successors[s] == fallThrough) copies[^1].Successors[s] = trampoline;
                for (var p = 0; p < fallThrough.Predecessors.Count; p++)
                    if (fallThrough.Predecessors[p] == copies[^1]) fallThrough.Predecessors[p] = trampoline;
                copies.Add(trampoline);
                trampoline.CalculateBlockType();
            }
            else if (end.Instructions.LastOrDefault()?.OpCode is not (OpCode.Return or OpCode.Jump))
                AddJump(copies[^1], end.Successors[0], ref nextId, ref nextIndex, copies);
            copies[0].Predecessors = [predecessor];
            // the edge predecessor -> head now enters the copy
            var last = predecessor.Instructions.LastOrDefault();
            if (last is { OpCode: OpCode.Jump or OpCode.ConditionalJump } && last.Operands.Count > 0 && last.Operands[0] == head)
                last.SetOperand(0, copies[0]);
            else
            {
                // falling through (or a call ending the block): an explicit jump to the copy
                for (var s = 0; s < predecessor.Successors.Count; s++)
                    if (predecessor.Successors[s] == head) predecessor.Successors[s] = copies[0];
                var trampoline = AddJump(predecessor, copies[0], ref nextId, ref nextIndex, copies);
                if (trampoline != null) copies[0].Predecessors = [trampoline];
            }
            for (var s = 0; s < predecessor.Successors.Count; s++)
                if (predecessor.Successors[s] == head) predecessor.Successors[s] = copies[0];
            graph.Blocks.AddRange(copies);
            foreach (var copy in copies) copy.CalculateBlockType();
            predecessor.CalculateBlockType();
        }
        // the original tail is unreachable now (up to a shared merge, which the merge's other predecessors still enter)
        foreach (var original in sharedFrom >= 0 ? chain.Take(sharedFrom) : chain)
        {
            graph.Blocks.Remove(original);
            foreach (var successor in original.Successors) successor.Predecessors.Remove(original);
        }
        return true;
    }

    // an explicit jump from `block` to `target` (which `block` already lists as its successor, or replaces): appended, or - when
    // the block ends with a call, which must stay last for call resolution - in a new block of its own (returned)
    private static Block? AddJump(Block block, Block target, ref int nextId, ref int nextIndex, List<Block> added)
    {
        var last = block.Instructions.LastOrDefault();
        var jump = new Instruction(nextIndex++, OpCode.Jump, target) { NativeAddress = last?.NativeAddress ?? 0 };
        if (last is not { IsCall: true })
        {
            block.Instructions.Add(jump);
            return null;
        }
        var trampoline = new Block { ID = nextId++, Instructions = [jump], Predecessors = [block], Successors = [target] };
        for (var s = 0; s < block.Successors.Count; s++)
            if (block.Successors[s] == target) block.Successors[s] = trampoline;
        for (var p = 0; p < target.Predecessors.Count; p++)
            if (target.Predecessors[p] == block) target.Predecessors[p] = trampoline;
        added.Add(trampoline);
        trampoline.CalculateBlockType();
        return trampoline;
    }

    // (gap-verify r4) at most four instructions straight to a return, no call, no store, no merge carried along
    private static bool TinyLoadTail(List<Block> chain, int total, int sharedFrom)
    {
        if (total > 4 || chain[^1].Instructions.LastOrDefault() is not { OpCode: OpCode.Return } ret) return false;
        // (gap-verify r8) the load may also jump straight into a return block other paths share (NexPlugin.RankingStats.GetValue:
        // `ldr d0, [x9]` with x9 = this + 8 * case, then the method's one `ret`): that block is carried along (sharedFrom), the
        // jump ending a block before it is the chain's own straight edge
        var straightJumps = chain.Take(chain.Count - 1).Select(b => b.Instructions.LastOrDefault()).Where(j => j is { OpCode: OpCode.Jump }).ToHashSet();
        foreach (var instruction in chain.SelectMany(b => b.Instructions))
            if (instruction != ret && !straightJumps.Contains(instruction) && (instruction.IsCall || instruction.Destination is MemoryOperand
                    || instruction.OpCode is OpCode.Jump or OpCode.ConditionalJump or OpCode.Return or OpCode.IndirectJump))
                return false;
        return sharedFrom < 0 || chain.Skip(sharedFrom).SelectMany(b => b.Instructions).All(i => i == ret || i.OpCode is OpCode.Nop or OpCode.Jump);
    }

    // the tail reads memory through `name` (as the base) before it writes `name`
    private static bool LoadsThroughBeforeWrite(List<Block> chain, string name)
    {
        foreach (var instruction in chain.SelectMany(b => b.Instructions))
        {
            if (instruction.Operands.Skip(instruction.Destination != null ? 1 : 0).Any(o => o is MemoryOperand { Base: Register b } && b.Name == name)) return true;
            if (instruction.Destination is Register written && written.Name == name) return false;
        }
        return false;
    }

    // (gap-verify r4) how `name` reaching the end of `block` was last set, back through single-predecessor blocks: "add:S:k" for
    // `name = S + k` (k an immediate), "entry" when nothing writes it up to the method entry; null for anything else or a call that
    // may clobber it
    private static string? AddressOrigin(ISILControlFlowGraph graph, Block block, string name)
    {
        for (var depth = 0; depth < 1024; depth++)
        {
            for (var k = block.Instructions.Count - 1; k >= 0; k--)
            {
                var instruction = block.Instructions[k];
                if (instruction.IsCall && name is not ("X19" or "X20" or "X21" or "X22" or "X23" or "X24" or "X25" or "X26" or "X27" or "X28"))
                    return null;
                if (instruction.Destination is not Register destination || destination.Name != name) continue;
                return instruction is { OpCode: OpCode.Add, Operands: [_, Register source, Immediate offset] } ? $"add:{source.Name}:{offset.Value}" : null;
            }
            if (block == graph.EntryBlock) return "entry";
            if (block.Predecessors is not [var single]) return null;
            block = single;
        }
        return null;
    }

    // (gap-battleui) the register the tail's first call branches through, when that call is indirect
    private static string? FirstIndirectCallTarget(List<Block> chain)
        => chain.SelectMany(b => b.Instructions).FirstOrDefault(i => i.IsCall || i.OpCode == OpCode.IndirectCall)
            is { OpCode: OpCode.IndirectCall, Operands: [Register target, ..] } ? target.Name : null;

    private static bool WrittenBeforeFirstCall(List<Block> chain, string name)
    {
        foreach (var instruction in chain.SelectMany(b => b.Instructions))
        {
            if (instruction.IsCall || instruction.OpCode == OpCode.IndirectCall) return false;
            if (instruction.Destination is Register written && written.Name == name) return true;
        }
        return true;
    }

    // (gap-battleui) the last write of `name` reaching the end of `block`, back through single-predecessor blocks, when it is a
    // load `name = [B + k]` (B a register, no index, k >= 0): (B, k); null for anything else or a call that may clobber it
    private static (string Base, long Addend)? SlotOrigin(ISILControlFlowGraph graph, Block block, string name)
    {
        for (var depth = 0; depth < 1024 && block != graph.EntryBlock; depth++)
        {
            for (var k = block.Instructions.Count - 1; k >= 0; k--)
            {
                var instruction = block.Instructions[k];
                if ((instruction.IsCall || instruction.OpCode == OpCode.IndirectCall)
                    && name is not ("X19" or "X20" or "X21" or "X22" or "X23" or "X24" or "X25" or "X26" or "X27" or "X28"))
                    return null;
                if (instruction.Destination is not Register destination || destination.Name != name) continue;
                return instruction is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: Register slotBase, Index: null, Scale: 0, Addend: >= 0 } slot] }
                    ? (slotBase.Name, slot.Addend) : null;
            }
            if (block.Predecessors is not [var single]) return null;
            block = single;
        }
        return null;
    }

    private static Instruction? FirstCall(List<Block> chain) => chain.SelectMany(b => b.Instructions).FirstOrDefault(i => i.IsCall);

    private static bool FirstCallTakes(List<Block> chain, string name)
    {
        foreach (var instruction in chain.SelectMany(b => b.Instructions))
        {
            if (instruction.IsCall) return instruction.Operands.Skip(instruction.OpCode == OpCode.Call ? 2 : 1).OfType<Register>().Any(r => r.Name == name);
            if (instruction.Destination is Register written && written.Name == name) return false;
        }
        return false;
    }

    private static void RetargetJumps(Block block, Block from, Block to)
    {
        foreach (var instruction in block.Instructions)
            if (instruction.OpCode is OpCode.Jump or OpCode.ConditionalJump && instruction.Operands.Count > 0 && instruction.Operands[0] == from)
                instruction.SetOperand(0, to);
    }

    private static IEnumerable<string> Reads(Instruction instruction)
    {
        var first = instruction.Destination != null ? 1 : 0;
        for (var k = first; k < instruction.Operands.Count; k++)
            foreach (var name in Registers(instruction.Operands[k])) yield return name;
        // a destination that is memory reads its address registers
        if (first == 1 && instruction.Operands[0] is MemoryOperand target)
            foreach (var name in Registers(target)) yield return name;
    }

    private static IEnumerable<string> Registers(IOperand operand)
    {
        switch (operand)
        {
            case Register register: yield return register.Name; break;
            case MemoryOperand memory:
                if (memory.Base is Register b) yield return b.Name;
                if (memory.Index is Register x) yield return x.Name;
                break;
        }
    }

    // (gap-calls r4) what the last write of `name` reaching position `at` of `block` is, through register copies and back through
    // single-predecessor blocks: a MethodInfo GOT slot ("slot:A") or an allocation (a call of il2cpp_codegen_object_new: "new:I" -
    // `new RectOffset(a, b, c, d)` in both arms of an if, one shared constructor call after them: UIScrollView.SetLayoutGroupPadding)
    private static string? Origin(ISILControlFlowGraph graph, Block block, int at, string name, MethodAnalysisContext method, ulong objectNew)
    {
        for (var depth = 0; depth < 1024 && block != graph.EntryBlock; depth++)
        {
            for (var k = at - 1; k >= 0; k--)
            {
                var instruction = block.Instructions[k];
                if (instruction.Destination is Register destination && destination.Name == name)
                {
                    if (instruction is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: null, Index: null, Scale: 0 } slot] })
                        return IsMethodUsageSlot(method, unchecked((ulong)slot.Addend)) ? "slot:" + slot.Addend
                            // (gap-e2e) or a FieldInfo slot: `return flag ? new T[] { 6 values } : new T[] { 5 values }` shares one
                            // allocation + InitializeArray(arr, <PrivateImplementationDetails> field handle) tail, the handle's slot
                            // selected by a csel (ContestUtils.GetCanEntryCategory)
                            : IsFieldUsageSlot(method, unchecked((ulong)slot.Addend)) ? "field:" + slot.Addend : null;
                    if (instruction is { OpCode: OpCode.Move, Operands: [_, Register copied] })
                    {
                        name = copied.Name;
                        continue;
                    }
                    if (instruction is { OpCode: OpCode.Call, Operands: [Immediate target, ..] } && objectNew != 0 && target.UnsignedValue == objectNew)
                        return "new:" + instruction.Index;
                    // (gap-calls r8) a class read through its metadata variable's GOT slot (`ldr x8, [slot]; ldr x0, [x8]`): the tail
                    // allocates one of several iterator classes, each case only loading its class (TitlePlayer.OnUpdate:
                    // Sequencer.Start(EndOpening()) / Start(EndTitle()) share `new <..>d__N(0) { <>4__this = this }`)
                    if (instruction is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: Register through, Index: null, Scale: 0, Addend: 0 }] }
                        && SameLastWrite(graph, block, through.Name, k, new HashSet<Block>()) is { } classSlot && IsTypeUsageSlot(method, classSlot))
                        return "klass:" + classSlot;
                    return null;
                }
                if (instruction.IsCall && name is not ("X19" or "X20" or "X21" or "X22" or "X23" or "X24" or "X25" or "X26" or "X27" or "X28"))
                    return null;   // a call may clobber a caller-saved register
            }
            if (block.Predecessors is not [var single]) return null;
            block = single;
            at = block.Instructions.Count;
        }
        return null;
    }

    // the GOT slot address of the last write of `name` reaching the end of `block` (back through single-predecessor blocks), when
    // that write is `Move name, [slot]`
    private static ulong? LastWrite(ISILControlFlowGraph graph, Block block, string name, int before = -1)
    {
        for (var depth = 0; depth < 1024 && block != graph.EntryBlock; depth++)   // (a jump-table compare chain is one block per case)
        {
            for (var k = (before >= 0 ? before : block.Instructions.Count) - 1; k >= 0; k--)
            {
                var instruction = block.Instructions[k];
                if (instruction.IsCall && name is not ("X19" or "X20" or "X21" or "X22" or "X23" or "X24" or "X25" or "X26" or "X27" or "X28"))
                    return null;   // a call may clobber a caller-saved register
                if (instruction.Destination is not Register destination || destination.Name != name) continue;
                return instruction is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: null, Index: null, Scale: 0 } slot] }
                    ? unchecked((ulong)slot.Addend) : null;
            }
            if (block.Predecessors is not [var single]) return null;
            block = single;
            before = -1;
        }
        return null;
    }

    // (gap-calls r8) the GOT slot of the last write of `name` before `before` in `block`, the same on every path reaching it
    // (back through joins; a path to the entry, a call that may clobber a caller-saved register, any other write, or two
    // different slots: null). A path back into a block still being searched adds nothing (the loop writes nothing else)
    internal static ulong? SameLastWrite(ISILControlFlowGraph graph, Block block, string name, int before, HashSet<Block> visited)
    {
        var memo = new Dictionary<Block, ulong?>();
        var active = new HashSet<Block>();
        void Why(string why) { if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_TAILDUP") == "1") System.Console.Error.WriteLine("  SameLastWrite " + name + ": " + why); }
        var budget = 512;
        var unknown = false;
        ulong? Search(Block current, int end)
        {
            for (var k = (end >= 0 ? end : current.Instructions.Count) - 1; k >= 0; k--)
            {
                var instruction = current.Instructions[k];
                if (instruction.IsCall && name is not ("X19" or "X20" or "X21" or "X22" or "X23" or "X24" or "X25" or "X26" or "X27" or "X28"))
                { unknown = true; Why("call in " + current.ID); return null; }
                if (instruction.Destination is not Register destination || destination.Name != name) continue;
                if (instruction is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: null, Index: null, Scale: 0 } slot] })
                    return unchecked((ulong)slot.Addend);
                unknown = true; Why("write " + instruction + " in " + current.ID); return null;
            }
            return Join(current);
        }
        ulong? Join(Block current)
        {
            if (current == graph.EntryBlock || current.Predecessors.Count == 0 || --budget < 0) { unknown = true; Why("entry/budget at " + current.ID); return null; }
            if (memo.TryGetValue(current, out var known)) return known;
            if (!active.Add(current)) return null;   // a cycle: neutral
            ulong? found = null;
            foreach (var predecessor in current.Predecessors)
            {
                var slot = Search(predecessor, -1);
                if (unknown) return null;
                if (slot == null) continue;
                if (found != null && found != slot) { unknown = true; Why($"two slots {found:X} {slot:X} at {current.ID}"); return null; }
                found = slot;
            }
            active.Remove(current);
            return memo[current] = found;
        }
        var result = Search(block, before);
        return unknown ? null : result;
    }

    private static bool IsTypeUsageSlot(MethodAnalysisContext method, ulong slot)
    {
        var binary = method.AppContext.Binary;
        if (!binary.TryMapVirtualAddressToRaw(slot, out _)) return false;
        var pointer = binary.ReadPointerAtVirtualAddress(slot);
        return pointer != 0 && method.AppContext.LibCpp2IlContext.GetRawTypeGlobalByAddress(pointer)?.Type is MetadataUsageType.TypeInfo or MetadataUsageType.Type;
    }

    private static bool IsFieldUsageSlot(MethodAnalysisContext method, ulong slot)
    {
        var binary = method.AppContext.Binary;
        if (!binary.TryMapVirtualAddressToRaw(slot, out _)) return false;
        var pointer = binary.ReadPointerAtVirtualAddress(slot);
        return pointer != 0 && method.AppContext.LibCpp2IlContext.GetRawFieldGlobalByAddress(pointer)?.Type is MetadataUsageType.FieldInfo;
    }

    private static bool IsMethodUsageSlot(MethodAnalysisContext method, ulong slot)
    {
        var binary = method.AppContext.Binary;
        if (!binary.TryMapVirtualAddressToRaw(slot, out _)) return false;
        var pointer = binary.ReadPointerAtVirtualAddress(slot);
        return pointer != 0 && method.AppContext.LibCpp2IlContext.GetMethodGlobalByAddress(pointer)?.Type is MetadataUsageType.MethodDef or MetadataUsageType.MethodRef;
    }
}
