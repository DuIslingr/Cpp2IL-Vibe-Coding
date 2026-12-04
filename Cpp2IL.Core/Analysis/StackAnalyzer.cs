using System.Collections.Generic;
using System.Diagnostics;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

public class StackAnalyzer
{
    [DebuggerDisplay("Size = {Size}")]
    private class StackState
    {
        public int Size;
        public StackState Copy() => new() { Size = this.Size };
    }

    private Dictionary<Block, StackState> _inComingState = [];
    private Dictionary<Block, StackState> _outGoingState = [];
    private Dictionary<Instruction, StackState> _instructionState = [];

    /// <summary>
    /// Max allowed count of blocks to visit (-1 for no limit).
    /// </summary>
    public static int MaxBlockVisitCount = 500000; //High enough to not be legitimately hit, but still give up if something loops infinitely.

    public static void Analyze(MethodAnalysisContext method)
    {
        var analyzer = new StackAnalyzer();

        var graph = method.ControlFlowGraph!;
        graph.RemoveUnreachableBlocks(); // Without this indirect jumps (in try catch i think) cause some weird stuff

        analyzer._inComingState = new Dictionary<Block, StackState> { { graph.EntryBlock, new StackState() } };

        analyzer.TraverseGraph(graph.EntryBlock);

        // (gap-dispatch) the stack depth at each indirect call: its outgoing stack arguments ([sp + k] at the call) are the slots
        // NameForSlot(depth + k) - a resolved interface call reads them (IDigFade.FadeStart's float after two Colors in V0-V7)
        // The writes of those slots in the call's block (nothing reads them in the IR: the raw call lists registers only) are
        // kept from dead-code elimination until interface recovery has had them (ReleaseOutgoingStores)
        foreach (var block in graph.Blocks)
            for (var c = 0; c < block.Instructions.Count; c++)
            {
                var call = block.Instructions[c];
                if (call.OpCode is not (OpCode.IndirectCall or OpCode.IndirectJump) || !analyzer._instructionState.TryGetValue(call, out var state)) continue;
                CallDepth.AddOrUpdate(call, new System.Runtime.CompilerServices.StrongBox<int>(state.Size));
                for (var k = c - 1; k >= 0; k--)
                {
                    var write = block.Instructions[k];
                    if (write.IsCall || write.OpCode is OpCode.IndirectCall or OpCode.IndirectJump) break;
                    if (write is { OpCode: OpCode.Move, Operands: [StackOffset { Offset: >= 0 and < 0x80 }, ..] }
                        && analyzer._instructionState.TryGetValue(write, out var at) && at.Size == state.Size)
                        OutgoingStores.AddOrUpdate(write, call);
                }
            }

        // The exit block has no outgoing state if it was never reached (e.g. every path loops or
        // throws). That's fine - just skip the end-of-method stack balance check in that case.
        // (BDSP fork) only a path that RETURNS must leave the frame balanced: a call into a no-return helper (an injected
        // bounds / null / cast check's raise) leaves from the middle of the function with its frame still allocated, and reached
        // the exit with e.g. -0x30 - the warning then made the whole method a marker (~250 the game runs, Unity 2019.4 ARM64)
        // A raise is lifted as a call followed by a Return too, so the rule is: warn only when NO returning path is balanced - a
        // real stack-tracking error unbalances the normal return as well; a no-return raise leaves early beside a balanced one.
        var returning = graph.ExitBlock.Predecessors
            .Where(p => p.Instructions.LastOrDefault(i => i.OpCode != OpCode.Nop) is { OpCode: OpCode.Return or OpCode.IndirectJump }
                        && analyzer._outGoingState.ContainsKey(p))   // (an indirect tail call - BR x3 after the epilogue - returns too)
            .Select(p => analyzer._outGoingState[p].Size).ToList();
        var exitState = analyzer._outGoingState.TryGetValue(graph.ExitBlock, out var outDelta) ? outDelta.Size : 0;
        // (gap-stack) a method whose EVERY exit is a no-return raise (`throw new NotSupportedException()` in a coroutine's
        // IEnumerator.Reset, a NotImplementedException stub: `str x19, [sp, #-0x20]!` ... `bl il2cpp_codegen_raise_exception`, no
        // ret) never releases its frame, so it has no balanced path to compare with (602 markers at bd159). The check is vacuous
        // then; the stack tracking is still held to two proofs: every raise happens at the full frame (the deepest depth reached
        // anywhere in the method - a tracking error that over- or under-shifts shows as a raise at another depth), and every join
        // agrees on its depth
        if (returning.Count > 0 && analyzer.AllExitsRaiseAtFullFrame(method, graph))
            returning = [0];
        if (returning.Count > 0 ? returning.All(size => size != 0) : exitState != 0)
        {
            var size = returning.Count > 0 ? returning[0] : exitState;
            var outText = size < 0 ? "-" + (-size).ToString("X") : size.ToString("X");
            method.AddWarning($"Method ends with non empty stack ({outText}), the output could be wrong!");
        }

        if (method.AppContext.InstructionSet is NewArmV8InstructionSet
            // (BDSP) the synthetic exit block holds no instructions: no-return raise paths reach it with the frame still
            // allocated, which must not veto the frame aliases of every real block
            && graph.Blocks.Where(block => block != graph.ExitBlock).All(block => block.Predecessors.All(predecessor =>
                analyzer._outGoingState[predecessor].Size == analyzer._inComingState[block].Size)))
            Arm64FrameAliasRecovery.Recover(graph, analyzer._instructionState.ToDictionary(
                pair => pair.Key, pair => pair.Value.Size));
        else if (method.AppContext.InstructionSet is not NewArmV8InstructionSet)
            analyzer.ResolveFrameAliases(graph);
        analyzer.CorrectOffsets(graph);
        ReplaceStackWithRegisters(method);

        graph.RemoveNops();
        graph.RemoveEmptyBlocks();
    }

    // (gap-stack) true when the method has exits, every one of them is a block holding only the Return the lifter appended after
    // a direct call of a positively identified no-return raiser (il2cpp_codegen_raise_exception, vm::Exception::Raise, the
    // key-function `raiser:` list), each such raise happens at the deepest stack depth the method reaches (its full frame, below
    // zero), and every block's predecessors agree on its incoming depth
    private bool AllExitsRaiseAtFullFrame(MethodAnalysisContext method, ISILControlFlowGraph graph)
    {
        var keys = method.AppContext.GetOrCreateKeyFunctionAddresses();
        var raisers = new HashSet<ulong>(keys.KnownRaisers) { keys.il2cpp_raise_exception, keys.il2cpp_vm_exception_raise,
            keys.il2cpp_codegen_raise_exception };
        raisers.Remove(0);
        if (raisers.Count == 0 || _instructionState.Count == 0) return false;

        var frame = _instructionState.Values.Min(state => state.Size);
        if (frame >= 0) return false;

        var exits = graph.ExitBlock.Predecessors;
        if (exits.Count == 0) return false;
        foreach (var exit in exits)
        {
            if (exit.Instructions.Where(i => i.OpCode != OpCode.Nop).ToList() is not [{ OpCode: OpCode.Return }]
                || exit.Predecessors.Count == 0) return false;
            foreach (var raising in exit.Predecessors)
            {
                if (raising.Instructions.LastOrDefault(i => i.OpCode != OpCode.Nop) is not { OpCode: OpCode.Call or OpCode.CallVoid } call
                    || call.Operands.FirstOrDefault() is not Immediate { Value: var target } || !raisers.Contains((ulong)target)
                    || !_instructionState.TryGetValue(call, out var atCall) || atCall.Size != frame
                    || !_outGoingState.TryGetValue(raising, out var after) || after.Size != frame) return false;
            }
        }

        return graph.Blocks.Where(block => block != graph.ExitBlock && _inComingState.ContainsKey(block)).All(block =>
            block.Predecessors.All(predecessor => !_outGoingState.TryGetValue(predecessor, out var state)
                                                  || state.Size == _inComingState[block].Size));
    }

    // consider mov [reg], [stack pointer]
    // now we need to handle [reg] as if it were a stack pointer, forever.
    private void ResolveFrameAliases(ISILControlFlowGraph graph)
    {
        var aliases = new Dictionary<string, int>();

        foreach (var instruction in graph.EntryBlock.Successors.SelectMany(b => b.Instructions))
        {
            if (instruction is { OpCode: OpCode.Move, Operands: [Register destination, Register { Name: "rsp" }] }
                && _instructionState.TryGetValue(instruction, out var atCopy))
                aliases[destination.Name] = atCopy.Size;
        }

        if (aliases.Count == 0)
            return;

        // Following a register that gets reassigned would need flow analysis, so stop trusting it entirely
        foreach (var instruction in graph.Instructions)
        {
            if (instruction is { OpCode: OpCode.Move, Operands: [Register, Register { Name: "rsp" }] })
                continue;

            if (instruction.Destination is Register written)
                aliases.Remove(written.Name);
        }

        foreach (var instruction in graph.Instructions)
        {
            if (!_instructionState.TryGetValue(instruction, out var state))
                continue;

            for (var i = 0; i < instruction.Operands.Count; i++)
            {
                if (instruction.Operands[i] is not MemoryOperand { Index: null, Scale: 0, Base: Register frameBase } memory)
                    continue;

                if (!aliases.TryGetValue(frameBase.Name, out var frameOffset))
                    continue;

                instruction.SetOperand(i, new StackOffset((int)(frameOffset + memory.Addend - state.Size)));
            }
        }
    }

    private void CorrectOffsets(ISILControlFlowGraph graph)
    {
        foreach (var block in graph.Blocks)
        {
            foreach (var instruction in block.Instructions)
            {
                if (instruction is { OpCode: OpCode.ShiftStack })
                {
                    // Nop the shift stack instruction
                    instruction.OpCode = OpCode.Nop;
                    instruction.SetOperands();
                    continue;
                }

                int? state = null;

                // Correct offset for stack operands.
                for (var i = 0; i < instruction.Operands.Count; i++)
                {
                    var op = instruction.Operands[i];

                    var slot = op switch
                    {
                        StackOffset direct => direct,
                        AddressOf { Target: StackOffset addressed } => addressed,
                        _ => (StackOffset?)null
                    };

                    if (slot is { } offset)
                    {
                        // This can only be done before modifying any of the instruction operands,
                        // as doing so will make the dictionary lookup impossible.
                        state ??= _instructionState[instruction].Size;

                        var actual = new StackOffset(state.Value + offset.Offset);
                        instruction.SetOperand(i, op is AddressOf ? new AddressOf(actual) : actual);
                    }
                }
            }
        }
    }

    // Traverse the graph and calculate the stack state for each block and instruction
    private void TraverseGraph(Block initialBlock, int initialVisitedBlockCount = 0)
    {
        var blockLevelState = new Stack<(Block, int)>();
        blockLevelState.Push((initialBlock, initialVisitedBlockCount));

        while (blockLevelState.Count > 0)
        {
            var (block, visitedBlockCount) = blockLevelState.Pop();

            // Copy current state
            var incomingState = _inComingState[block];
            var currentState = incomingState.Copy();

            // Process instructions
            foreach (var instruction in block.Instructions)
            {
                _instructionState[instruction] = currentState;

                if (instruction.OpCode == OpCode.ShiftStack)
                {
                    var offset = (int)((Immediate)instruction.Operands[0]).Value;
                    currentState = currentState.Copy();
                    currentState.Size += offset;
                }
                else if (block.Instructions[^1] == instruction && block.BlockType == BlockType.TailCall)
                {
                    // Tail calls clear stack
                    currentState = currentState.Copy();
                    currentState.Size = 0;
                }
            }

            // Tail calls clear stack
            if (block.BlockType == BlockType.TailCall)
                currentState.Size = 0;

            _outGoingState[block] = currentState;

            visitedBlockCount++;

            if (MaxBlockVisitCount != -1 && visitedBlockCount > MaxBlockVisitCount)
                throw new DecompilerException($"Stack state not settling! ({visitedBlockCount} blocks already visited)");

            // Visit successors
            foreach (var successor in block.Successors)
            {
                // Already visited
                if (_inComingState.TryGetValue(successor, out var existingState))
                {
                    // (upstream PR #628's monotone rule was tried 2026-11-30 and reverted: this fork keeps depth as a NEGATIVE
                    // offset and legitimately joins in-frame and post-epilogue paths - 1,709 methods were refused)
                    if (existingState.Size != currentState.Size)
                    {
                        _inComingState[successor] = currentState.Copy();
                        blockLevelState.Push((successor, visitedBlockCount + 1));
                    }
                }
                else
                {
                    // Set incoming delta and add to queue
                    _inComingState[successor] = currentState.Copy();
                    blockLevelState.Push((successor, visitedBlockCount + 1));
                }
            }
        }
    }

    private static void ReplaceStackWithRegisters(MethodAnalysisContext method)
    {
        var instructions = method.ControlFlowGraph!.Instructions;

        // Replace stack offset operands
        foreach (var instruction in instructions)
        {
            for (var i = 0; i < instruction.Operands.Count; i++)
            {
                var operand = instruction.Operands[i];

                if (operand is StackOffset offset)
                    instruction.SetOperand(i, new Register(null, NameForSlot(offset)));

                if (operand is AddressOf { Target: StackOffset addressed })
                    instruction.SetOperand(i, new AddressOf(new Register(null, NameForSlot(addressed))));
            }
        }

        // Replace params
        for (var i = 0; i < method.ParameterOperands.Count; i++)
        {
            var parameter = method.ParameterOperands[i];

            if (parameter is StackOffset offset)
                method.ParameterOperands[i] = new Register(null, NameForSlot(offset));
        }
    }

    internal static readonly System.Runtime.CompilerServices.ConditionalWeakTable<Instruction, System.Runtime.CompilerServices.StrongBox<int>> CallDepth = new();
    internal static readonly System.Runtime.CompilerServices.ConditionalWeakTable<Instruction, Instruction> OutgoingStores = new();

    internal static bool IsHeldOutgoingStore(Instruction instruction) => OutgoingStores.TryGetValue(instruction, out _);

    internal static void ReleaseOutgoingStores(ISILControlFlowGraph graph)
    {
        foreach (var instruction in graph.Instructions) OutgoingStores.Remove(instruction);
    }

    // the slot name of `[sp + offset]` at a call whose stack depth was recorded
    internal static string? OutgoingSlotName(Instruction call, long offset)
        => CallDepth.TryGetValue(call, out var depth) ? NameForSlot(new StackOffset((int)(depth.Value + offset))) : null;

    private static string NameForSlot(StackOffset offset) => offset.Offset < 0 ? $"stack_-{-offset.Offset:X}" : $"stack_{offset.Offset:X}";
}
