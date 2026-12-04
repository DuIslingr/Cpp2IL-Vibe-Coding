using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Class-initialisation guards whose two sides the compiler gave each their own copy of the code that follows: Unity 2019.4's
/// <c>if ((klass->bitflags &amp; has_cctor) == 0 || klass->cctor_finished) { rest } else { il2cpp_runtime_class_init(klass); rest' }</c>.
/// With the init call gone the two copies are the same code, but they are separate blocks, so neither the region excision of
/// <see cref="MetadataInitGuardRemover"/> nor <see cref="EmptyBranchRemover"/> folds them. A branch on one of those runtime flags
/// of a class pointer (has_cctor at +0x12F bit 1, cctor_finished at +0xE0, initialized at +0x12E bit 0) can only be such a guard,
/// so it becomes a jump to the side where the class needs no initialising, and the other side is dropped if nothing else reaches
/// it. Runs out of SSA.
/// </summary>
public static class ClassInitGuardFolder
{
    private const long BitflagsOffset = 0x12F;
    private const long HasCctorMask = 2;
    private const long CctorFinishedOffset = 0xE0;
    private const long InitializedOffset = 0x12E;
    private const long InitializedMask = 1;

    private enum Flag { None, HasCctor, CctorFinished, Initialized, MethodInitialized }

    public static void Run(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary.is32Bit)
            return;

        var cfg = method.ControlFlowGraph!;
        var definitionCount = new Dictionary<LocalVariable, int>();
        var definition = new Dictionary<LocalVariable, Instruction>();
        foreach (var instruction in cfg.Instructions)
            if (instruction.Destination is LocalVariable destination)
            {
                definitionCount[destination] = definitionCount.GetValueOrDefault(destination) + 1;
                definition[destination] = instruction;
            }

        Instruction? SingleDefinition(IOperand operand)
            => operand is LocalVariable local && definitionCount.GetValueOrDefault(local) == 1 ? definition[local] : null;

        // locals that only ever hold one fixed address (`x20 = [slot]` in each copy of a guard): s_Il2CppMethodInitialized's
        // (and copies of them, as phi removal leaves them, possibly copying back and forth: optimistic, a copy of a local not yet
        // known adds nothing; a local with two different values, or any other definition, has none)
        var fixedAddress = new Dictionary<LocalVariable, long?>();
        var allInstructions = cfg.Instructions;
        for (var round = 0; round < 6; round++)
        {
            var next = new Dictionary<LocalVariable, long?>();
            foreach (var instruction in allInstructions)
            {
                if (instruction.Destination is not LocalVariable destination)
                    continue;

                long? address;
                switch (instruction)
                {
                    case { OpCode: OpCode.Move, Operands: [_, MemoryOperand { IsConstant: true } slot] }:
                        address = slot.Addend;
                        break;
                    case { OpCode: OpCode.Move, Operands: [_, Immediate value] }:
                        address = ~value.Value;
                        break;
                    case { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] }:
                        if (ReferenceEquals(copied, destination) || !fixedAddress.TryGetValue(copied, out address))
                            continue;
                        break;
                    default:
                        address = null;
                        break;
                }

                next[destination] = next.TryGetValue(destination, out var seen) && seen != address ? null : address;
            }

            var settled = next.Count == fixedAddress.Count && next.All(kv => fixedAddress.TryGetValue(kv.Key, out var before) && before == kv.Value);
            fixedAddress = next;
            if (settled)
                break;
        }

        bool IsMethodFlag(IOperand operand, out LocalVariable? flagAddress)
        {
            if (SingleDefinition(operand) is { OpCode: OpCode.Move, Operands: [_, MemoryOperand loaded] })
                operand = loaded;
            flagAddress = operand is MemoryOperand { Index: null, Addend: 0, Base: LocalVariable address } && fixedAddress.GetValueOrDefault(address) != null ? address : null;
            return flagAddress != null;
        }

        // the not-yet side sets it: `[address] = 1` in its first block
        bool SetsFlag(Block block, LocalVariable address) => block.Instructions.Any(i => i is { OpCode: OpCode.Move, Operands: [MemoryOperand { Index: null, Addend: 0 } stored, var value] }
            && (ReferenceEquals(stored.Base, address)
                || stored.Base is LocalVariable storedAddress && fixedAddress.GetValueOrDefault(storedAddress) is { } at && at == fixedAddress.GetValueOrDefault(address))
            && (value is Immediate { Value: 1 } || SingleDefinition(value) is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 1 }] }));

        // [klass + offset] with klass a class pointer, directly or through a local loaded from it
        bool IsFlagLoad(IOperand operand, long offset)
        {
            if (SingleDefinition(operand) is { OpCode: OpCode.Move, Operands: [_, MemoryOperand loaded] })
                operand = loaded;
            return operand is MemoryOperand { Index: null, Base: LocalVariable { Type: RuntimeClassTypeAnalysisContext } } memory && memory.Addend == offset;
        }

        // (gap-memory r19) the value under same-width / widening conversions (the tst + cset lowering: TEST_FLAGS_RESULT =
        // (uint)(TEST_FLAGS_LEFT & TEST_FLAGS_RIGHT), LEFT = (uint)load, RIGHT = (uint)2)
        IOperand Unconverted(IOperand operand)
        {
            for (var hop = 0; hop < 4 && SingleDefinition(operand) is { OpCode: OpCode.NumericConvert, Operands: [_, _, _, var inner] }; hop++)
                operand = inner;
            return operand;
        }
        long? Constant(IOperand operand) => Unconverted(operand) switch
        {
            Immediate immediate => immediate.Value,
            var other => SingleDefinition(other) is { OpCode: OpCode.Move, Operands: [_, Immediate moved] } ? moved.Value : null,
        };

        // which flag a value tests: (bitflags & 2), (initialized byte & 1), or cctor_finished itself
        Flag Tested(IOperand operand)
        {
            if (IsFlagLoad(operand, CctorFinishedOffset))
                return Flag.CctorFinished;
            var and = SingleDefinition(operand);
            if (and is { OpCode: OpCode.And, Operands: [_, var value, Immediate { Value: var mask }] })
            {
                if (mask == HasCctorMask && IsFlagLoad(value, BitflagsOffset))
                    return Flag.HasCctor;
                if (mask == InitializedMask && IsFlagLoad(value, InitializedOffset))
                    return Flag.Initialized;
            }
            // (gap-memory r19) through the tst + cset lowering's conversions
            if (SingleDefinition(Unconverted(operand)) is { OpCode: OpCode.And, Operands: [_, var left, var right] }
                && Constant(right) is { } convertedMask)
            {
                var loaded = Unconverted(left);
                if (convertedMask == HasCctorMask && IsFlagLoad(loaded, BitflagsOffset))
                    return Flag.HasCctor;
                if (convertedMask == InitializedMask && IsFlagLoad(loaded, InitializedOffset))
                    return Flag.Initialized;
            }

            return Flag.None;
        }

        var changed = false;
        foreach (var block in cfg.Blocks.ToList())
        {
            if (block.Instructions.Count == 0 || block.Instructions[^1] is not { OpCode: OpCode.ConditionalJump, Operands: [var target, LocalVariable condition] } branch
                || block.Successors.Count != 2)
                continue;

            // the condition: flag == 0 or flag != 0, defined in this block
            var test = block.Instructions.LastOrDefault(i => ReferenceEquals(i.Destination, condition));
            // (gap-memory r19) or a chain of logical nots of such a test defined once anywhere (the class flag hoisted out of a loop:
            // `ldrb w8, [x0, #0x12f]; tst w8, #2; cset w8, eq` before the loop, `tbnz w8, ...` in it - FieldManager.<EffectLoad>d__115):
            // has_cctor is fixed per class, so the test reads the same wherever it was made
            var inverted = false;
            if (test is { OpCode: OpCode.Not, Operands: [_, LocalVariable] })
            {
                var current = test;
                for (var hop = 0; hop < 4 && current is { OpCode: OpCode.Not, Operands: [_, LocalVariable notted] }; hop++)
                {
                    inverted = !inverted;
                    current = SingleDefinition(notted);
                }
                test = current;
            }
            if (test is not { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var left, var right] })
                continue;
            var tested = right is Immediate { Value: 0 } ? left : left is Immediate { Value: 0 } ? right : null;
            var flag = tested == null ? Flag.None : Tested(tested);
            LocalVariable? methodFlag = null;
            if (flag == Flag.None && tested != null && IsMethodFlag(tested, out methodFlag))
                flag = Flag.MethodInitialized;
            if (flag == Flag.None)
                continue;

            // the jump is taken when the test holds; is that the side where the class needs nothing?
            var setWhenTaken = (test.OpCode == OpCode.CheckNotEqual) != inverted;
            var skipWhenTaken = flag == Flag.HasCctor ? !setWhenTaken : setWhenTaken;

            var taken = target switch
            {
                Block targetBlock => targetBlock,
                Instruction targetInstruction => cfg.FindBlockByInstruction(targetInstruction),
                _ => null,
            };
            if (taken == null || !block.Successors.Contains(taken))
                continue;
            var fallthrough = block.Successors.First(s => s != taken);
            var (keep, drop) = skipWhenTaken ? (taken, fallthrough) : (fallthrough, taken);
            if (keep == cfg.ExitBlock || flag == Flag.MethodInitialized && !SetsFlag(drop, methodFlag!))
                continue;

            branch.OpCode = OpCode.Jump;
            branch.SetOperands(keep);
            block.Successors.Remove(drop);
            drop.Predecessors.Remove(block);
            block.CalculateBlockType();
            changed = true;
        }

        if (!changed)
            return;

        cfg.RemoveUnreachableBlocks();
        DeadCodeEliminator.Run(method);
    }
}
