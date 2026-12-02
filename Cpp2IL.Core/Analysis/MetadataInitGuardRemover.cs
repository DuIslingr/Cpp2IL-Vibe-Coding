using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Removes the IL2CPP runtime-metadata initialization guards the compiler emits near the top of
/// (almost) every method, plus il2cpp_runtime_class_init blocks.
/// </summary>
public static class MetadataInitGuardRemover
{
    private const string InitializeRuntimeMetadata = "il2cpp_codegen_initialize_runtime_metadata";
    private const string InitializeMethod = "il2cpp_codegen_initialize_method";
    private const string ClassInitExport = "il2cpp_runtime_class_init_export";
    private const string ClassInitActual = "il2cpp_runtime_class_init_actual";
    private const string ClassInitCodegen = "il2cpp_codegen_runtime_class_init";

    public static void Run(MethodAnalysisContext method)
        => Run(method.ControlFlowGraph!, RuntimeMetadataLayout.For(method).InitializedFlag);

    // Rewrite any metadata init calls we didn't remove into movs.
    public static void RewriteUnguardedInits(MethodAnalysisContext method)
    {
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode != OpCode.Call || instruction.Operands is not [StringLiteral { Value: InitializeRuntimeMetadata or InitializeMethod }, var result, var handle, ..])
                continue;

            instruction.OpCode = OpCode.Move;
            instruction.SetOperands(result, handle);
        }
    }
    
    // Removes the lazy-init guards protecting a generic method's inlined RGCTX metadata lookups.
    public static void RunRgctx(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var rgctxOffset = RuntimeMetadataLayout.For(method).MethodRgctx;

        var removedAny = false;

        foreach (var guard in cfg.Blocks.ToList())
            removedAny |= TryRemoveRgctxGuard(cfg, guard, rgctxOffset);

        if (removedAny)
            DeadCodeEliminator.Run(cfg);
    }

    private static bool TryRemoveRgctxGuard(ISILControlFlowGraph cfg, Block guard, long rgctxOffset)
    {
        if (guard.BlockType != BlockType.TwoWay || guard.Successors.Count != 2
            || guard.Instructions.Count == 0 || guard.Instructions[^1].OpCode != OpCode.ConditionalJump)
            return false;

        var isRgctxGuard = guard.Instructions.Any(i =>
            i.OpCode is OpCode.CheckEqual or OpCode.CheckNotEqual
            && (IsRgctxLoad(i.Operands[1], rgctxOffset) && IsZero(i.Operands[2])
                || IsRgctxLoad(i.Operands[2], rgctxOffset) && IsZero(i.Operands[1])));

        if (!isRgctxGuard)
            return false;

        var first = guard.Successors[0];
        var second = guard.Successors[1];

        // treat region calls as init boilerplate, exactly as the class-init flag test does
        return TryExcise(cfg, guard, first, second, true)
            || TryExcise(cfg, guard, second, first, true);
    }

    private static bool IsRgctxLoad(IOperand operand, long rgctxOffset) =>
        operand is MemoryOperand { Index: null, Scale: 0, Base: LocalVariable { Type: RuntimeMethodInfoAnalysisContext } } memory
        && memory.Addend == rgctxOffset;

    private static bool IsZero(IOperand operand) => operand is Immediate { Value: 0 };

    public static void Run(ISILControlFlowGraph cfg, long initialisedFlagOffset)
    {
        var removedAny = false;

        foreach (var guard in cfg.Blocks.ToList())
            removedAny |= TryRemoveGuard(cfg, guard, initialisedFlagOffset);

        // Keep the identity of positively resolved init calls after nopping them.
        // Removing their arguments can make an otherwise blocking phi dead; a
        // second region pass must not lose the proof or mistake arbitrary nops
        // for initialization machinery.
        var removedClassInits = RemoveBareClassInitCalls(cfg);
        removedAny |= removedClassInits.Count != 0;

        if (removedAny)
            DeadCodeEliminator.Run(cfg);

        if (removedClassInits.Count != 0)
        {
            var removedGuards = false;
            foreach (var guard in cfg.Blocks.ToList())
                removedGuards |= TryRemoveGuard(cfg, guard, initialisedFlagOffset, removedClassInits);
            if (removedGuards)
                DeadCodeEliminator.Run(cfg);
        }
    }

    // wasm keeps the initialized-flag check inside the class-init function, so callers make bare unguarded
    // calls with no region to excise (just drop the call)
    private static HashSet<Instruction> RemoveBareClassInitCalls(ISILControlFlowGraph cfg)
    {
        var removedCalls = new HashSet<Instruction>();

        foreach (var block in cfg.Blocks)
        {
            foreach (var instruction in block.Instructions)
            {
                if (!instruction.IsCall
                    || instruction.Operands[0] is not StringLiteral { Value: ClassInitExport or ClassInitActual or ClassInitCodegen })
                    continue;

                removedCalls.Add(instruction);
                instruction.OpCode = OpCode.Nop;
                instruction.SetOperands();
            }
        }

        return removedCalls;
    }

    private static bool TryRemoveGuard(ISILControlFlowGraph cfg, Block guard, long initialisedFlagOffset,
        HashSet<Instruction>? removedClassInits = null)
    {
        if (guard.BlockType != BlockType.TwoWay || guard.Successors.Count != 2
            || guard.Instructions.Count == 0 || guard.Instructions[^1].OpCode != OpCode.ConditionalJump)
            return false;

        // see if we're checking Il2CppClass::initialized_and_no_error
        // that means this is runtime_init boilerplate and we can drop the block
        var initialisedFlagTest = guard.Instructions.Any(i => i.OpCode == OpCode.And
            && i.Operands is [_, MemoryOperand { Index: null, Scale: 0, Base: LocalVariable klass } flag, { } mask]
            && flag.Addend == initialisedFlagOffset && IsOne(mask) && IsRuntimeClassPointer(cfg, klass));

        // Either successor could be the init entry; the other is then the merge.
        var first = guard.Successors[0];
        var second = guard.Successors[1];

        return TryExcise(cfg, guard, first, second, initialisedFlagTest, removedClassInits)
            || TryExcise(cfg, guard, second, first, initialisedFlagTest, removedClassInits);
    }

    private static bool IsOne(IOperand operand) => operand is Immediate { Value: 1 };

    private static bool IsRuntimeClassPointer(ISILControlFlowGraph cfg, LocalVariable local)
    {
        var seen = new HashSet<LocalVariable>();
        while (seen.Add(local))
        {
            if (local.Type is RuntimeClassTypeAnalysisContext)
                return true;
            var definitions = cfg.Instructions.Where(i => ReferenceEquals(i.Destination, local)).ToList();
            if (definitions.Count != 1 || definitions[0] is not { OpCode: OpCode.Move, Operands: [_, var source] })
                return false;
            if (source is TypeAnalysisContext and not (RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext))
                return true;
            if (source is not LocalVariable copy)
                return false;
            local = copy;
        }
        return false;
    }

    private static bool TryExcise(ISILControlFlowGraph cfg, Block guard, Block initEntry, Block merge, bool initialisedFlagTest,
        HashSet<Instruction>? removedClassInits = null)
    {
        if (merge == cfg.EntryBlock || merge == cfg.ExitBlock)
            return false;

        if (!TryCollectRegion(cfg, guard, initEntry, merge, initialisedFlagTest, out var region, removedClassInits))
            return false;

        // Retry only after dead init arguments have been collected. A live
        // branch-defined value (including a merge phi input) must not be lost.
        // (BDSP fork 2026-12-02) On the first pass too: a "region" found from a two-way block that is not the guard can take in
        // business code that only writes registers (no call, no store) between the init blocks and the merge - clang sinks the
        // method-init check into a loop body. BTL_PARTY.GetAliveMemberCount: from the IsEgg test the region ran through the init
        // check, the HP test and the CINC of the counter to the loop step; excised, the count stayed 0 and every battle was lost.
        // Region values used outside it are effects: refuse (the real guard's region, the init call and the flag store, has none).
        {
            var definitions = region.SelectMany(b => b.Instructions)
                .Select(i => i.Destination).OfType<LocalVariable>().ToHashSet();
            if (cfg.Blocks.Where(b => !region.Contains(b)).SelectMany(b => b.Instructions)
                .Any(i => i.Operands.Any(o => !(o is LocalVariable && ReferenceEquals(o, i.Destination))
                    && ReferencesDefinition(o, definitions))))
                return false;
        }

        Excise(cfg, guard, initEntry, merge, region);
        return true;
    }

    private static bool ReferencesDefinition(IOperand? operand, HashSet<LocalVariable> definitions) => operand switch
    {
        LocalVariable local => definitions.Contains(local),
        MemoryOperand memory => ReferencesDefinition(memory.Base, definitions) || ReferencesDefinition(memory.Index, definitions),
        AddressOf address => ReferencesDefinition(address.Target, definitions),
        ArrayAccess access => definitions.Contains(access.Array) || ReferencesDefinition(access.Index, definitions),
        ArrayLength length => definitions.Contains(length.Array),
        FieldReference field => definitions.Contains(field.Local) || ReferencesDefinition(field.Parent, definitions),
        _ => false,
    };

    private static bool TryCollectRegion(ISILControlFlowGraph cfg, Block guard, Block initEntry, Block merge,
        bool initialisedFlagTest, out HashSet<Block> region, HashSet<Instruction>? removedClassInits = null)
    {
        region = [];

        if (initEntry == merge || initEntry == guard)
            return false;

        var sawMetadataInit = false;
        var sawClassInit = false;
        var sawFlagStore = false;
        var reconverges = false;

        var queue = new Queue<Block>();
        queue.Enqueue(initEntry);

        while (queue.Count > 0)
        {
            var block = queue.Dequeue();

            if (block == merge)
            {
                reconverges = true;
                continue;
            }

            // The region must not run into the method boundary or loop back through the guard.
            if (block == cfg.EntryBlock || block == cfg.ExitBlock || block == guard)
                return false;

            if (!region.Add(block))
                continue;

            if (!ClassifyBlock(block, initialisedFlagTest, ref sawMetadataInit, ref sawClassInit, ref sawFlagStore, removedClassInits))
                return false;

            foreach (var successor in block.Successors)
                queue.Enqueue(successor);
        }

        if (!reconverges || !(sawClassInit || (sawMetadataInit && sawFlagStore)))
            return false;

        var collected = region;
        foreach (var block in collected)
        {
            if (block.Predecessors.Any(predecessor => predecessor != guard && !collected.Contains(predecessor)))
                return false;
            if (block.Successors.Any(successor => successor != merge && !collected.Contains(successor)))
                return false;
        }

        return true;
    }

    // A region block is acceptable only if every instruction is intra-region control flow, an init
    // call, the flag store, or otherwise side-effect-free (writes a local, not memory). A managed call
    // or any other store would have an effect we cannot silently drop, so it disqualifies the region.
    private static bool ClassifyBlock(Block block, bool initialisedFlagTest, ref bool sawMetadataInit, ref bool sawClassInit,
        ref bool sawFlagStore, HashSet<Instruction>? removedClassInits = null)
    {
        foreach (var instruction in block.Instructions)
        {
            switch (instruction.OpCode)
            {
                case OpCode.Nop when removedClassInits?.Contains(instruction) == true:
                    sawClassInit = true;
                    break;
                case OpCode.Jump:
                case OpCode.ConditionalJump:
                    break;

                // Behind an initialized_and_no_error test the callee is the class initializer, even if we didn't resolve it.
                // If we didn't, that's fine, just skip.
                case OpCode.Call or OpCode.CallVoid when initialisedFlagTest && removedClassInits == null:
                    sawClassInit = true;
                    break;

                case OpCode.Call or OpCode.CallVoid:
                    if (instruction.Operands is not [StringLiteral { Value: var name }, ..])
                        return false;

                    if (name is InitializeRuntimeMetadata or InitializeMethod)
                        sawMetadataInit = true;
                    else if (name is ClassInitExport or ClassInitActual or ClassInitCodegen)
                        sawClassInit = true;
                    else
                        return false;

                    break;

                case OpCode.Move when instruction.Operands is [MemoryOperand { IsConstant: true }, _]:
                    // A retry is justified only by known class-init calls, not
                    // by guessing that arbitrary absolute stores are metadata flags.
                    if (removedClassInits != null)
                        return false;
                    sawFlagStore = true;
                    break;

                default:
                    if (!IsSideEffectFree(instruction))
                        return false;
                    break;
            }
        }

        return true;
    }

    // True for instructions that only compute a value into a local (or do nothing). A store - any
    // instruction whose destination operand is a memory or field reference rather than a local - is
    // excluded, as is anything that transfers control or merges values (phi/return/indirect).
    private static bool IsSideEffectFree(Instruction instruction) =>
        instruction.OpCode switch
        {
            OpCode.Nop => true,
            OpCode.Move or OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide or OpCode.Modulo
                or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.And or OpCode.Or or OpCode.Xor
                or OpCode.Not or OpCode.Negate
                or (>= OpCode.CheckEqual and <= OpCode.CheckLessOrEqual)
                => instruction.Operands is [LocalVariable, ..],
            _ => false,
        };

    internal static void Excise(ISILControlFlowGraph cfg, Block guard, Block initEntry, Block merge, HashSet<Block> region)
    {
        // 1. Repair the merge's phis: drop the inputs from the region's back-edges.
        for (var i = merge.Predecessors.Count - 1; i >= 0; i--)
        {
            if (!region.Contains(merge.Predecessors[i]))
                continue;

            foreach (var phi in merge.Instructions)
                if (phi.OpCode == OpCode.Phi && 1 + i < phi.Operands.Count)
                    phi.RemoveOperandAt(1 + i);

            merge.Predecessors.RemoveAt(i);
        }

        // 2. Fold the guard so it goes straight to the merge.
        guard.Successors.Remove(initEntry);
        initEntry.Predecessors.Remove(guard);

        var terminator = guard.Instructions[^1];
        terminator.OpCode = OpCode.Jump;
        terminator.SetOperands(merge);
        guard.CalculateBlockType();

        // 3. Delete the region. 
        foreach (var block in region)
        {
            foreach (var successor in block.Successors)
                successor.Predecessors.Remove(block);
            foreach (var predecessor in block.Predecessors)
                predecessor.Successors.Remove(block);

            block.Successors.Clear();
            block.Predecessors.Clear();
            cfg.Blocks.Remove(block);
        }
    }
}
