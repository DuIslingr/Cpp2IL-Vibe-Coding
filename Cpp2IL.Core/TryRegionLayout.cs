using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core;

// (BDSP 2026-11-30) The CIL side of NativeTryRegions: which blocks form each try, in what order to emit them, and the fix-ups that
// make the emitted range a legal protected region (branches out become leave, conditional/switch exits go through in-try leave
// stubs, ret becomes store + leave to a shared return block) plus the handler `stloc X; leave CONT`. Any shape not proven to fit
// throws DecompilerException - the method is refused, never emitted with a wrong region.
internal sealed class TryRegionLayout
{
    internal sealed class Item
    {
        public NativeTryRegions.Region Region = null!;
        public Block Entry = null!;                  // the block holding the try marker (emitted before the try)
        public Instruction TryCall = null!, TryJump = null!;
        public Block Handler = null!;                // [caught marker, jump CONT]
        public Instruction CaughtCall = null!;
        public List<Block> Blocks = [];              // the try's blocks, the span-entry block first
        public CilInstruction? TryStart, TryEndMarker, HandlerStart;
    }

    public readonly List<Item> Items = [];

    public static TryRegionLayout Prepare(MethodAnalysisContext context)
    {
        var layout = new TryRegionLayout();
        if (context.NativeTryRegions is not { Count: > 0 } regions) return layout;
        var cfg = context.ControlFlowGraph!;
        foreach (var region in regions)
        {
            var item = new Item { Region = region };
            foreach (var block in cfg.Blocks)
                for (var i = 0; i < block.Instructions.Count; i++)
                {
                    var instruction = block.Instructions[i];
                    if (NativeTryRegions.IsMarker(instruction, NativeTryRegions.TryMarker) && NativeTryRegions.MarkerId(instruction) == region.Id)
                    {
                        item.Entry = block; item.TryCall = instruction;
                        // (2026-12-02) the branch on the marker's flag. Out-of-SSA copies for the entry's successors may sit
                        // between, and the marker call may end its block (calls end blocks; not every pair is merged back):
                        // the copies run before the try either way, on the normal and the exceptional edge alike
                        var flag = instruction.Destination;
                        var holder = block;
                        var rest = block.Instructions.Skip(i + 1).Where(x => x.OpCode != OpCode.Nop).ToList();
                        while (rest.All(x => x.OpCode == OpCode.Move) && holder.Successors is [var next]
                               && next.Predecessors is [var only] && ReferenceEquals(only, holder) && !ReferenceEquals(next, cfg.ExitBlock))
                        {
                            holder = next;
                            rest.AddRange(next.Instructions.Where(x => x.OpCode != OpCode.Nop));
                            if (rest.Any(x => x.OpCode != OpCode.Move)) break;
                        }
                        var jumpAt = rest.FindIndex(x => x.OpCode == OpCode.ConditionalJump);
                        item.TryJump = rest.FirstOrDefault()
                            ?? throw new DecompilerException("Native exception handlers: try marker without its branch");
                        if (jumpAt >= 0 && (jumpAt == 0 || flag != null && Equals(rest[jumpAt].Operands[^1], flag)
                            && rest.Take(jumpAt).All(x => x.OpCode == OpCode.Move && x.Operands.All(o => o is not Instruction))))
                        {
                            item.TryJump = rest[jumpAt];
                            item.Entry = holder;
                        }
                    }
                    if (NativeTryRegions.IsMarker(instruction, NativeTryRegions.CaughtMarker) && NativeTryRegions.MarkerId(instruction) == region.Id)
                    { item.Handler = block; item.CaughtCall = instruction; }
                }
            if (item.Entry == null || item.Handler == null || item.TryJump.OpCode != OpCode.ConditionalJump
                || !ReferenceEquals(item.Entry.Instructions.Last(), item.TryJump))
                throw new DecompilerException($"Native exception handlers: markers of span 0x{region.Start:X} lost");
            // (2026-12-02) when the pads rebuild handler state first (NativeTryRegions.Pad.Restore), the handler path is a chain
            // [fix-ups] -> [caught, jump CONT]: one handler block again, the caught value stored first (the fix-ups never touch it)
            if (region.HandlerEntry != region.Catch) MergeHandlerChain(cfg, item, region);
            // the handler: [caught, (fix-ups), jump CONT], reached only from the try marker
            var real = item.Handler.Instructions.Where(x => x.OpCode != OpCode.Nop).ToArray();
            if (real.Length < 2 || !ReferenceEquals(real[0], item.CaughtCall) || real[^1].OpCode != OpCode.Jump
                || real[1..^1].Any(x => !IsPlain(x) || x.Operands.Contains(item.CaughtCall.Operands.ElementAtOrDefault(1)))
                || real.Length > 2 && region.HandlerEntry == region.Catch && region.Shadows == null
                || item.Handler.Predecessors.Any(p => !ReferenceEquals(p, item.Entry)) || item.CaughtCall.Operands.Count < 2
                || item.CaughtCall.Operands[1] is not LocalVariable)
                throw new DecompilerException($"Native exception handlers: handler of span 0x{region.Start:X} reshaped by analysis");
            layout.Items.Add(item);
        }
        // (2026-12-02) nested regions: an item's ancestors (its try and handler lie inside each one's try)
        var byId = layout.Items.ToDictionary(i => i.Region.Id);
        IEnumerable<Item> Ancestors(Item item)
        {
            for (var p = item.Region.Parent; p >= 0; p = byId[p].Region.Parent) yield return byId[p];
        }
        // the deepest first: splitting a block at an inner boundary leaves both halves inside the enclosing region
        foreach (var item in layout.Items.OrderByDescending(i => Ancestors(i).Count()))
        {
            var region = item.Region;
            // the markers and handlers of this region and the ones it is nested in are never part of its try
            var foreign = Ancestors(item).Append(item).SelectMany(i => new[] { i.Entry, i.Handler }).ToHashSet();
            // the try's blocks: every native instruction inside the span (none outside it)
            foreach (var block in cfg.Blocks.ToList())
            {
                if (foreign.Contains(block)) continue;
                var native = block.Instructions.Where(x => x.NativeAddress != 0).ToArray();
                if (native.Length == 0) continue;
                var inside = native.Count(x => region.Contains(x.NativeAddress));
                if (inside == 0) continue;
                if (inside != native.Length)
                {
                    // the span ends inside this block: split there (the analysis is over, the CFG is only laid out now).
                    // Anything else (a block entering the span midway, interleaved addresses) is refused.
                    var cut = block.Instructions.FindIndex(x => x.NativeAddress != 0 && !region.Contains(x.NativeAddress));
                    if (cut <= 0 || block.Instructions.Take(cut).Any(x => x.NativeAddress != 0 && !region.Contains(x.NativeAddress))
                        || block.Instructions.Skip(cut).Any(x => x.NativeAddress != 0 && region.Contains(x.NativeAddress)))
                        throw new DecompilerException($"Native exception handlers: a block straddles span 0x{region.Start:X}-0x{region.End:X}");
                    Split(cfg, block, cut);
                }
                item.Blocks.Add(block);
            }
            // the marker blocks and handlers of the regions nested inside (the markers carry no native address)
            foreach (var inner in layout.Items.Where(i => Ancestors(i).Contains(item)))
                foreach (var block in new[] { inner.Entry, inner.Handler })
                    if (!item.Blocks.Contains(block)) item.Blocks.Add(block);
            // (2026-12-02) blocks the analysis made that hold no native instruction (an edge's phi copies: `X22 = isinst result`
            // on the cast arm) belong to the try when only its blocks reach them and they lead back into it: they run between
            // two of its instructions (one that only leads out stays outside, as before: the try's exit)
            for (var grown = true; grown;)
            {
                grown = false;
                foreach (var block in cfg.Blocks)
                    if (!item.Blocks.Contains(block) && !foreign.Contains(block) && !layout.IsHandler(block)
                        && block != cfg.EntryBlock && block != cfg.ExitBlock && block.Instructions.Count > 0
                        && block.Instructions.All(x => x.NativeAddress == 0) && block.Predecessors.Count > 0
                        && block.Predecessors.All(p => item.Blocks.Contains(p)) && block.Successors.Any(item.Blocks.Contains))
                    {
                        item.Blocks.Add(block); grown = true;
                    }
            }
            var entryBlock = item.Entry.Successors.FirstOrDefault(s => !ReferenceEquals(s, item.Handler));
            if (entryBlock == null || !item.Blocks.Contains(entryBlock))
                throw new DecompilerException($"Native exception handlers: span 0x{region.Start:X} does not start after its marker");
            // single entry: only the marker block flows into the try, and only into its first block
            var members = item.Blocks.ToHashSet();
            foreach (var block in item.Blocks)
                foreach (var predecessor in block.Predecessors)
                    if (!members.Contains(predecessor) && !(ReferenceEquals(predecessor, item.Entry) && ReferenceEquals(block, entryBlock)))
                        throw new DecompilerException($"Native exception handlers: span 0x{region.Start:X} entered past its start (block {block.ID}@{Native(block)} from {predecessor.ID}@{Native(predecessor)})");
            item.Blocks.Remove(entryBlock);
            item.Blocks.Insert(0, entryBlock);
        }
        // regions are nested or disjoint: an inner try's blocks, marker block and handler all inside its parent's try, and a
        // block shared by two regions only when one encloses the other
        foreach (var item in layout.Items)
        {
            if (item.Region.Parent >= 0)
            {
                var parent = byId[item.Region.Parent].Blocks.ToHashSet();
                if (!item.Blocks.All(parent.Contains) || !parent.Contains(item.Entry) || !parent.Contains(item.Handler))
                    throw new DecompilerException($"Native exception handlers: span 0x{item.Region.Start:X} not inside its enclosing try");
            }
            foreach (var other in layout.Items)
                if (!ReferenceEquals(item, other) && item.Blocks.Intersect(other.Blocks).Any()
                    && !Ancestors(item).Contains(other) && !Ancestors(other).Contains(item))
                    throw new DecompilerException("Native exception handlers: block in two spans");
        }
        layout._byId = byId;
        return layout;
    }

    Dictionary<int, Item> _byId = [];

    public int Depth(Item item)
    {
        var depth = 0;
        for (var p = item.Region.Parent; p >= 0; p = _byId[p].Region.Parent) depth++;
        return depth;
    }

    // (2026-12-02) The emission order with nesting: blocks in CFG order, a try's blocks together (its entry block first) when
    // its first block comes up, a nested try's handler right after that try (inside the enclosing try), the outermost
    // handlers after everything.
    public enum StepKind { Block, Open, Close, Handler }

    public List<(StepKind Kind, Block? Block, Item? Item)> Order(ISILControlFlowGraph cfg)
    {
        var steps = new List<(StepKind, Block?, Item?)>();
        var emitted = new HashSet<Block>();
        // the child of `scope` (null: top level) whose try holds `block`, if any
        Item? ChildOf(Item? scope, Block block)
        {
            var holders = Items.Where(i => i.Blocks.Contains(block)).ToList();
            return holders.FirstOrDefault(i => i.Region.Parent == (scope?.Region.Id ?? -1)
                                               && (scope == null || scope.Blocks.Contains(block)));
        }
        void Scope(Item? scope, IEnumerable<Block> blocks)
        {
            foreach (var block in blocks)
            {
                if (emitted.Contains(block) || IsHandler(block)) continue;
                if (ChildOf(scope, block) is { } child)
                {
                    steps.Add((StepKind.Open, null, child));
                    Scope(child, child.Blocks.Take(1).Concat(cfg.Blocks.Where(b => !ReferenceEquals(b, child.Blocks[0]) && child.Blocks.Contains(b))));
                    steps.Add((StepKind.Close, null, child));
                    if (scope != null)
                    {
                        steps.Add((StepKind.Handler, null, child));
                        steps.Add((StepKind.Block, child.Handler, child));
                        emitted.Add(child.Handler);
                    }
                    continue;
                }
                steps.Add((StepKind.Block, block, null));
                emitted.Add(block);
            }
        }
        Scope(null, cfg.Blocks);
        foreach (var item in Items.Where(i => i.Region.Parent < 0))
        {
            steps.Add((StepKind.Handler, null, item));
            steps.Add((StepKind.Block, item.Handler, item));
        }
        return steps;
    }

    // straight-line work that may sit on a handler path: no call, branch or return
    static bool IsPlain(Instruction x) => x.OpCode is not (OpCode.Call or OpCode.CallVoid or OpCode.Jump or OpCode.ConditionalJump
        or OpCode.IndirectJump or OpCode.Return or OpCode.Throw) && !NativeTryRegions.IsMarker(x, NativeTryRegions.TryMarker);

    // the chain from the try marker's exceptional successor to the caught block: blocks of plain work, each entered only from the
    // previous one. Merged into its first block; the caught marker moves to the front (it only stores the exception object, which
    // the fix-ups neither read nor write - checked by the caller)
    static void MergeHandlerChain(ISILControlFlowGraph cfg, Item item, NativeTryRegions.Region region)
    {
        if (item.TryJump.Operands.ElementAtOrDefault(0) is not Instruction target
            || item.Entry.Successors.FirstOrDefault(b => b.Instructions.Contains(target)) is not { } head)
            throw new DecompilerException($"Native exception handlers: handler path of span 0x{region.Start:X} not found");
        var chain = new List<Block> { head };
        while (!ReferenceEquals(chain[^1], item.Handler))
        {
            var block = chain[^1];
            if (block.Successors is not [var next] || next.Predecessors.Count != 1 || chain.Contains(next)
                || block.Instructions.Take(block.Instructions.Count - 1).Any(x => !IsPlain(x) && x.OpCode != OpCode.Nop)
                || block.Instructions.LastOrDefault() is { } last && !IsPlain(last) && last.OpCode is not (OpCode.Jump or OpCode.Nop))
                throw new DecompilerException($"Native exception handlers: handler path of span 0x{region.Start:X} is not straight-line");
            chain.Add(next);
        }
        if (head.Predecessors.Any(p => !ReferenceEquals(p, item.Entry)))
            throw new DecompilerException($"Native exception handlers: handler path of span 0x{region.Start:X} entered elsewhere");
        if (chain.Count > 1)
        {
            var merged = new List<Instruction>();
            foreach (var block in chain)
                merged.AddRange(ReferenceEquals(block, item.Handler) ? block.Instructions
                    : block.Instructions.Where(x => x.OpCode != OpCode.Jump));
            head.Instructions.Clear();
            head.Instructions.AddRange(merged);
            head.Successors = item.Handler.Successors;
            foreach (var successor in head.Successors)
                for (var j = 0; j < successor.Predecessors.Count; j++)
                    if (chain.Contains(successor.Predecessors[j])) successor.Predecessors[j] = head;
            foreach (var block in chain.Skip(1)) cfg.Blocks.Remove(block);
            item.Handler = head;
        }
        head.Instructions.Remove(item.CaughtCall);
        head.Instructions.Insert(0, item.CaughtCall);
    }

    static string Native(Block block)
        => block.Instructions.Where(x => x.NativeAddress != 0).Select(x => x.NativeAddress).DefaultIfEmpty().Min().ToString("X");

    // block -> [head (falls through to the new tail), tail (the original successors)]
    private static void Split(ISILControlFlowGraph cfg, Block block, int cut)
    {
        var tail = new Block { ID = cfg.Blocks.Max(b => b.ID) + 1 };
        tail.Instructions.AddRange(block.Instructions.Skip(cut));
        block.Instructions.RemoveRange(cut, block.Instructions.Count - cut);
        foreach (var successor in block.Successors)
        {
            var at = successor.Predecessors.IndexOf(block);
            if (at >= 0) successor.Predecessors[at] = tail;
        }
        tail.Successors.AddRange(block.Successors);
        block.Successors.Clear();
        block.Successors.Add(tail);
        tail.Predecessors.Add(block);
        cfg.Blocks.Insert(cfg.Blocks.IndexOf(block) + 1, tail);
        block.CalculateBlockType(); tail.CalculateBlockType();
    }

    public Item? RegionOf(Block block) => Items.FirstOrDefault(i => i.Blocks.Contains(block));
    public bool IsHandler(Block block) => Items.Any(i => ReferenceEquals(i.Handler, block));
    public bool IsMarker(Instruction instruction) => Items.Any(i => ReferenceEquals(i.TryCall, instruction) || ReferenceEquals(i.TryJump, instruction));
    public Item? CaughtBy(Instruction instruction) => Items.FirstOrDefault(i => ReferenceEquals(i.CaughtCall, instruction));

    static bool IsBranch(CilInstruction i) => i.OpCode.OperandType is CilOperandType.InlineBrTarget or CilOperandType.ShortInlineBrTarget;
    static CilInstruction? Target(CilInstruction i) => i.Operand is CilInstructionLabel { Instruction: { } t } ? t : null;

    // After every branch target is set: make each emitted try range legal and register the handlers.
    public void Finish(MethodAnalysisContext context, MethodDefinition method, ITypeDefOrRef exceptionType)
    {
        if (Items.Count == 0) return;
        var body = method.CilMethodBody!;
        var all = body.Instructions;
        // CilInstruction has VALUE equality (opcode, operand, offset - all offsets 0 here): look instructions up by reference
        int At(CilInstruction x) { for (var n = 0; n < all.Count; n++) if (ReferenceEquals(all[n], x)) return n; return -1; }
        CilLocalVariable? returnValue = null;
        CilInstruction? returnBlock = null;
        CilInstruction ReturnBlock()
        {
            if (returnBlock != null) return returnBlock;
            if (!context.IsVoid)
            {
                returnValue = new CilLocalVariable(method.Signature!.ReturnType);
                body.LocalVariables.Add(returnValue);
                returnBlock = all.Add(CilOpCodes.Ldloc, returnValue);
                all.Add(CilOpCodes.Ret);
            }
            else returnBlock = all.Add(CilOpCodes.Ret);
            return returnBlock;
        }
        // (2026-12-02) enclosing regions first: their exits become leave (and stubs) before an inner region's own pass turns its
        // branches to those into leaves; the clauses inner first, as the EH table demands
        var exits = new Dictionary<Item, CilInstruction>();
        foreach (var item in Items.OrderBy(Depth))
        {
            int Start() => At(item.TryStart!);
            int End() => At(item.TryEndMarker!);
            // nothing outside may branch into the try except to its first instruction
            for (var i = 0; i < all.Count; i++)
            {
                if (i >= Start() && i < End()) continue;
                var targets = IsBranch(all[i]) ? new[] { Target(all[i]) }
                    : all[i].Operand is IList<ICilLabel> labels ? labels.Select(l => (l as CilInstructionLabel)?.Instruction).ToArray() : [];
                foreach (var t in targets)
                    if (t != null && At(t) is var at && at > Start() && at < End())
                        throw new DecompilerException($"Native exception handlers: a branch enters the try past its start (#{i} {all[i].OpCode} -> #{at}, try #{Start()}..#{End()}: "
                            + string.Join(" | ", Enumerable.Range(0, all.Count).Select(n => n + ":" + all[n].OpCode + (Target(all[n]) is { } x ? "->" + At(x) : ""))) + ")");
            }
            for (var i = Start(); i < End(); i++)
            {
                var instruction = all[i];
                if (instruction.OpCode.Code == CilCode.Ret)
                {
                    // ret is not allowed inside a try: keep the value, leave to the shared return block
                    var target = ReturnBlock();
                    if (returnValue != null)
                    {
                        instruction.OpCode = CilOpCodes.Stloc; instruction.Operand = returnValue;
                        all.Insert(i + 1, new CilInstruction(CilOpCodes.Leave, new CilInstructionLabel(target)));
                        i++;
                    }
                    else { instruction.OpCode = CilOpCodes.Leave; instruction.Operand = new CilInstructionLabel(target); }
                    continue;
                }
                if (IsBranch(instruction) && Target(instruction) is { } to && (At(to) < Start() || At(to) >= End()))
                {
                    if (instruction.OpCode.Code is CilCode.Br or CilCode.Br_S) { instruction.OpCode = CilOpCodes.Leave; continue; }
                    if (instruction.OpCode.Code is CilCode.Leave or CilCode.Leave_S) continue;
                    // a conditional exit: branch to an in-try stub that leaves
                    var stub = new CilInstruction(CilOpCodes.Leave, new CilInstructionLabel(to));
                    all.Insert(End(), stub);
                    instruction.Operand = new CilInstructionLabel(stub);
                    continue;
                }
                if (instruction.OpCode.Code == CilCode.Switch && instruction.Operand is IList<ICilLabel> cases)
                    for (var c = 0; c < cases.Count; c++)
                        if ((cases[c] as CilInstructionLabel)?.Instruction is { } caseTarget && (At(caseTarget) < Start() || At(caseTarget) >= End()))
                        {
                            var stub = new CilInstruction(CilOpCodes.Leave, new CilInstructionLabel(caseTarget));
                            all.Insert(End(), stub);
                            cases[c] = new CilInstructionLabel(stub);
                        }
            }
            // the handler: [stloc X][br CONT] -> leave CONT
            var handlerAt = At(item.HandlerStart!);
            var exit = Enumerable.Range(handlerAt, all.Count - handlerAt).Select(i => all[i]).First(x => IsBranch(x));
            if (exit.OpCode.Code is not (CilCode.Br or CilCode.Br_S or CilCode.Leave or CilCode.Leave_S))
                throw new DecompilerException("Native exception handlers: handler does not end in a jump");
            exit.OpCode = CilOpCodes.Leave;
            exits[item] = exit;
        }
        foreach (var item in Items.OrderByDescending(Depth))
        {
            var exit = exits[item];
            // the handler-end label needs an instruction after it; at the end of the body one that cannot fall off the method
            // (the JIT rejects a trailing fall-through even when unreachable)
            CilInstruction handlerEnd;
            if (At(exit) + 1 < all.Count) handlerEnd = all[At(exit) + 1];
            else { handlerEnd = all.Add(CilOpCodes.Ldnull); all.Add(CilOpCodes.Throw); }
            body.ExceptionHandlers.Add(new CilExceptionHandler
            {
                HandlerType = CilExceptionHandlerType.Exception,
                TryStart = new CilInstructionLabel(item.TryStart!),
                TryEnd = new CilInstructionLabel(item.TryEndMarker!),
                HandlerStart = new CilInstructionLabel(item.HandlerStart!),
                HandlerEnd = new CilInstructionLabel(handlerEnd),
                ExceptionType = exceptionType,
            });
        }
    }
}
