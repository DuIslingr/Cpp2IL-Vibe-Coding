using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (BDSP gap-eh round 4) `(x as T).member` where clang dropped the depth half of IL2CPP's IsInstClass kernel:
//
//   k = [x]; d = [T + HierarchyDepth]; slot = [[k + 0xC8] + (d << 3) - 8]; if (slot != T) goto MISMATCH   (one block)
//
// HasParentUnsafe(k, T) is `k.depth >= T.depth && k.typeHierarchy[T.depth - 1] == T`; without the depth compare only the
// hierarchy slot decides (TrainingWindow.StartTraining: `(_items[i] as TrainingItem).IsCheck()`, the select's arms each a
// copy of the member read). No other managed operation reads that slot of x's class against T, and nothing throws on the
// mismatch, so it is `isinst T`: the kernel becomes r = x isinst T; if (r == null) goto MISMATCH, and x reads on the paths
// only the match reaches become r. When the mismatch arm is the match arm's copy with null in place of r
// (NullSelectTailEquivalence), the branch goes: both arms are one `(x as T).member`.
//
// x null: the native kernel faults on [x] (IL2CPP raises NullReferenceException); isinst yields null instead. Taken only when
// that cannot differ: x is this, or proven non-null there, or each arm's first operation dereferences the (null) result, with
// nothing effectful in between.
public static class UncheckedDepthClassTestRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.AppContext.InstructionSet is not InstructionSets.NewArmV8InstructionSet
            || !RuntimeMetadataLayout.IsVerifiedProfile(method.AppContext.UnityVersion)
            || method.AppContext.Binary.PointerSizeBytes != 8 || method.ControlFlowGraph is not { } cfg) return 0;
        if (!cfg.Instructions.Any(i => i is { OpCode: OpCode.Move, NativeReadSize: 1, Operands: [_, MemoryOperand { Addend: var a }] }
                && a == RuntimeMetadataLayout.HierarchyDepthOf(method))) return 0;
        var changes = 0;
        foreach (var block in cfg.Blocks.ToArray())
            if (cfg.Blocks.Contains(block) && Recover(method, cfg, block)) changes++;
        if (changes > 0)
        {
            MetadataResolver.ResolveFieldOffsets(method);
            LateFieldLoadTyping.Run(method);
            DeadCodeEliminator.Run(cfg);
        }
        return changes;
    }

    private static Dictionary<LocalVariable, Instruction> Defs(ISILControlFlowGraph cfg)
        => cfg.Instructions.Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!).Where(g => g.Count() == 1).ToDictionary(g => g.Key, g => g.Single());

    private static TypeAnalysisContext? Class(IOperand value, IReadOnlyDictionary<LocalVariable, Instruction> defs)
    {
        var seen = new HashSet<LocalVariable>();
        while (value is LocalVariable local && seen.Add(local) && defs.TryGetValue(local, out var d)
               && d is { OpCode: OpCode.Move, Operands: [_, var source] } && source is LocalVariable or TypeAnalysisContext) value = source;
        return value switch
        {
            LocalVariable { Type: RuntimeClassTypeAnalysisContext runtime } => runtime.RepresentedType,
            RuntimeClassTypeAnalysisContext runtime => runtime.RepresentedType,
            TypeAnalysisContext type when type is not (RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext) => type,
            _ => null
        };
    }

    private static bool Recover(MethodAnalysisContext method, ISILControlFlowGraph cfg, Block block)
    {
        if (block.Successors.Count != 2 || block.Successors.Distinct().Count() != 2 || block.Successors.Contains(block)
            || block.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump, Operands: [Block target, var condition] } jump
            || !block.Successors.Contains(target)) return false;
        var defs = Defs(cfg);
        var kernel = new List<Instruction> { jump };
        Instruction? Own(IOperand operand)
            => operand is LocalVariable l && defs.TryGetValue(l, out var d) && block.Instructions.Contains(d) ? d : null;

        // the flag, through boolean Nots and copies
        var whenTrue = true;
        Instruction? compare = null;
        while (Own(condition) is { } d)
        {
            kernel.Add(d);
            if (d is { OpCode: OpCode.Not, Operands: [_, LocalVariable inner] } && d.Destination is LocalVariable { Type.FullName: "System.Boolean" })
            { whenTrue = !whenTrue; condition = inner; continue; }
            if (d is { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] }) { condition = copied; continue; }
            compare = d; break;
        }
        if (compare is not { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var left, var right] }) return false;
        var target_ = Class(right, defs) is { } r ? r : Class(left, defs);
        var slotOperand = Class(right, defs) != null ? left : right;
        if (target_ is not { IsValueType: false, IsInterface: false } targetType
            || targetType is SzArrayTypeAnalysisContext or PointerTypeAnalysisContext or ByRefTypeAnalysisContext
                or RuntimeClassTypeAnalysisContext or GenericParameterTypeAnalysisContext
            || !SealedClassCastRecovery.ClosedTarget(targetType)) return false;

        // slot = [[[x] + 0xC8] + ([T + depth] << 3) - 8], every step in this block
        if (Own(slotOperand) is not { OpCode: OpCode.Move, NativeReadSize: 8,
                Operands: [_, MemoryOperand { Base: LocalVariable address, Index: null, Scale: 0, Addend: -8 }] } slot
            || Own(address) is not { OpCode: OpCode.Add, Operands: [_, LocalVariable p, LocalVariable q] } add) return false;
        var shiftDef = Own(q) is { OpCode: OpCode.ShiftLeft } ? Own(q) : Own(p);
        var tableLocal = ReferenceEquals(shiftDef, Own(q)) ? p : q;
        if (shiftDef is not { OpCode: OpCode.ShiftLeft, Operands: [_, LocalVariable depthLocal, Immediate { Value: 3 }] } shift
            || Own(depthLocal) is not { OpCode: OpCode.Move, NativeReadSize: 1,
                Operands: [_, MemoryOperand { Base: { } targetClass, Index: null, Scale: 0, Addend: var depthAddend }] } depth
            || depthAddend != RuntimeMetadataLayout.HierarchyDepthOf(method) || !ReferenceEquals(Class(targetClass, defs), targetType)
            || Own(tableLocal) is not { OpCode: OpCode.Move, NativeReadSize: 8,
                Operands: [_, MemoryOperand { Base: LocalVariable klass, Index: null, Scale: 0, Addend: 0xC8 }] } table
            || Own(klass) is not { OpCode: OpCode.Move, NativeReadSize: 8,
                Operands: [_, MemoryOperand { Base: LocalVariable source, Index: null, Scale: 0, Addend: 0 }] } klassLoad) return false;
        if (source.Type is not { IsValueType: false }
            || source.Type is PointerTypeAnalysisContext or ByRefTypeAnalysisContext or RuntimeClassTypeAnalysisContext) return false;
        kernel.AddRange([slot, add, shift, depth, table]);
        // nothing else reads the kernel's values (the depth is not compared anywhere: a checked kernel is not this one);
        // the class pointer may be shared with a later test: its load stays
        var values = kernel.Select(i => i.Destination).OfType<LocalVariable>().ToHashSet();
        if (cfg.Instructions.Where(i => !kernel.Contains(i)).Any(i => Reads(i).Any(o => values.Any(l => NullSelectTailEquivalence.Uses(o, l)))))
            return false;
        var klassShared = cfg.Instructions.Where(i => !kernel.Contains(i) && !ReferenceEquals(i, klassLoad))
            .Any(i => Reads(i).Any(o => NullSelectTailEquivalence.Uses(o, klass)));
        if (!klassShared) kernel.Add(klassLoad);

        var takenOnMismatch = (compare.OpCode == OpCode.CheckNotEqual) == whenTrue;
        var mismatch = takenOnMismatch ? target : block.Successors.First(s => !ReferenceEquals(s, target));
        var match = block.Successors.First(s => !ReferenceEquals(s, mismatch));
        if (match.Predecessors.Count != 1 || ReferenceEquals(match, cfg.ExitBlock) || ReferenceEquals(mismatch, cfg.ExitBlock)) return false;
        var diamond = SelectDiamond(cfg, block, match, mismatch, source);
        if (!InlineClassTestRecovery.StableSource(method, source, block)
            && !(diamond is { Selected: var selected, Zero: var zero } && ReferenceEquals(selected, source) && StableBesides(method, cfg, source, block, zero)))
            return false;

        var thisSource = !method.IsStatic && source.IsThis && !cfg.Instructions.Any(i => ReferenceEquals(i.Destination, source));
        var nullFaults = thisSource || DominatingReferenceGuardProof.NonNullAt(method, source, block);
        // (gap-memory r27) where the null case is not proven the same, an explicit null check of x where the native kernel loads
        // [x] (DataManager.ComparerKinomi.Compare: `(x as SheetData).ItemNo - (ItemNo)y` - the unbox test of y comes before the
        // field read, so with x null IL would throw for y first where the native code faults on [x]): x.GetType() there
        var needCheck = false;
        if (!nullFaults)
        {
            // the native fault on [x] comes first: nothing effectful may follow it in this block
            var from = block.Instructions.IndexOf(klassLoad);
            if (block.Instructions.Skip(from + 1).Any(i => !kernel.Contains(i) && !Pure(i))) needCheck = true;
        }
        void InsertCheck() => block.Instructions.Insert(block.Instructions.IndexOf(klassLoad), new(klassLoad.Index, OpCode.ObjectNullCheck, source));

        if (diamond is { } dm)
        {
            // (gap-eh round 5) r = (slot == T) ? x : null stored before the join (`csel x9, x9, xzr, eq`): r = x isinst T, straight
            // to the join. x null: the native kernel faults on [x]; isinst gives null, which the join dereferences first
            if (!nullFaults && !DereferencesFirst(dm.Join, dm.Selected)) needCheck = true;
            // the blocks only the join reaches read the typed result (r may be x itself, coalesced): none of them writes r
            var outside = new HashSet<Block>(); var walk = new Queue<Block>(); walk.Enqueue(cfg.EntryBlock);
            while (walk.TryDequeue(out var b))
            {
                if (ReferenceEquals(b, dm.Join) || !outside.Add(b)) continue;
                foreach (var next in b.Successors) walk.Enqueue(next);
            }
            var inside = cfg.Blocks.Where(b => !outside.Contains(b) && !ReferenceEquals(b, match) && !ReferenceEquals(b, mismatch)).ToList();
            if (inside.SelectMany(b => b.Instructions).Any(i => ReferenceEquals(i.Destination, dm.Selected))) return false;
            // blocks the join loops back to that read r: they saw r (x or null); with r coalesced into x that value is gone
            var looped = new HashSet<Block>(); var forward = new Queue<Block>(dm.Join.Successors);
            while (forward.TryDequeue(out var b)) if (looped.Add(b)) foreach (var next in b.Successors) forward.Enqueue(next);
            var loopReads = looped.Where(outside.Contains).SelectMany(b => b.Instructions)
                .Any(i => i.Operands.Where((o, n) => !(n == 0 && i.Destination != null && i.OpCode != OpCode.Call)).Any(o => NullSelectTailEquivalence.Uses(o, dm.Selected)));
            if (loopReads && ReferenceEquals(dm.Selected, source)) return false;
            var typed = new LocalVariable("isinst_" + block.ID, new(null, "isinst_" + block.ID), targetType);
            method.Locals.Add(typed);
            var at = jump.Index;
            if (needCheck) InsertCheck();
            block.Instructions.RemoveAll(i => kernel.Contains(i));
            block.Instructions.Add(new(at, OpCode.IsInst, typed, targetType, source));
            // reads that bypass the join (a loop back to the kernel) still see r: keep it assigned
            if (loopReads) block.Instructions.Add(new(at, OpCode.Move, dm.Selected, typed));
            block.Instructions.Add(new(at, OpCode.Jump, dm.Join));
            foreach (var b in inside)
                foreach (var instruction in b.Instructions)
                    for (var n = 0; n < instruction.Operands.Count; n++)
                    {
                        if (n == 0 && instruction.Destination != null && instruction.OpCode != OpCode.Call) continue;
                        var before = instruction.Operands[n];
                        var after = InlineClassCastRecovery.Replace(before, dm.Selected, typed);
                        if (!ReferenceEquals(before, after) && !after.Equals(before)) instruction.SetOperand(n, after);
                    }
            foreach (var arm in new[] { match, mismatch })
            {
                cfg.RemoveEdge(block, arm);
                cfg.RemoveEdge(arm, dm.Join);
            }
            block.Successors.Add(dm.Join);
            dm.Join.Predecessors.Add(block);
            cfg.RemoveUnreachableBlocks();
            block.CalculateBlockType();
            return true;
        }

        // rewrite: r = x isinst T; if (r == null) goto mismatch
        var result = new LocalVariable("isinst_" + block.ID, new(null, "isinst_" + block.ID), targetType);
        var flag = new LocalVariable("isinst_null_" + block.ID, new(null, "isinst_null_" + block.ID), method.AppContext.SystemTypes.SystemBooleanType);
        method.Locals.Add(result); method.Locals.Add(flag);
        var index = jump.Index;
        var original = block.Instructions.ToList();
        if (needCheck) InsertCheck();
        block.Instructions.RemoveAll(i => kernel.Contains(i));
        block.Instructions.Add(new(index, OpCode.IsInst, result, targetType, source));
        block.Instructions.Add(new(index, OpCode.CheckEqual, flag, result, new Immediate(0)));
        block.Instructions.Add(new(index, OpCode.ConditionalJump, mismatch, flag));
        var bypass = new HashSet<Block>(); var pending = new Queue<Block>(); pending.Enqueue(cfg.EntryBlock);
        while (pending.TryDequeue(out var b))
        {
            if (ReferenceEquals(b, match) || !bypass.Add(b)) continue;
            foreach (var next in b.Successors) pending.Enqueue(next);
        }
        var replaced = new List<(Instruction, int, IOperand)>();
        foreach (var b in cfg.Blocks.Where(b => !bypass.Contains(b)))
            foreach (var instruction in b.Instructions)
                for (var n = 0; n < instruction.Operands.Count; n++)
                {
                    if (ReferenceEquals(instruction.Operands[n], instruction.Destination) || instruction.OpCode == OpCode.Phi) continue;
                    var before = instruction.Operands[n];
                    var after = InlineClassCastRecovery.Replace(before, source, result);
                    if (ReferenceEquals(before, after) || after.Equals(before)) continue;
                    replaced.Add((instruction, n, before));
                    instruction.SetOperand(n, after);
                }

        // the mismatch arm a copy of the match arm with null for r: one path
        var folded = NullSelectTailEquivalence.Same(cfg, mismatch, match, result, []);
        // the null case is not proven the same: the explicit check
        if (!nullFaults && !needCheck && !(DereferencesFirst(match, result) && (folded || DereferencesFirst(mismatch, null))))
        {
            block.Instructions = original;
            InsertCheck();
            block.Instructions.RemoveAll(i => kernel.Contains(i));
            block.Instructions.Add(new(index, OpCode.IsInst, result, targetType, source));
            block.Instructions.Add(new(index, OpCode.CheckEqual, flag, result, new Immediate(0)));
            block.Instructions.Add(new(index, OpCode.ConditionalJump, mismatch, flag));
        }
        if (folded)
        {
            var last = block.Instructions[^1];
            last.OpCode = OpCode.Jump;
            last.SetOperands(match);
            cfg.RemoveEdge(block, mismatch);
            cfg.RemoveUnreachableBlocks();
        }
        block.CalculateBlockType();
        return true;
    }

    // the select's two arms: mismatch only `r = 0`, match empty (r is x itself, the copies coalesced) or only `r = x`, both
    // entered from the kernel alone and going straight to one join that nothing else enters
    private sealed record Diamond(Block Join, LocalVariable Selected, Instruction Zero);

    private static Diamond? SelectDiamond(ISILControlFlowGraph cfg, Block kernel, Block match, Block mismatch, LocalVariable source)
    {
        static List<Instruction>? Body(Block arm, Block kernel)
        {
            if (arm.Predecessors.Count != 1 || !ReferenceEquals(arm.Predecessors[0], kernel) || arm.Successors.Count != 1) return null;
            var body = arm.Instructions.Where(i => i.OpCode != OpCode.Nop).ToList();
            if (body.Count > 0 && body[^1] is { OpCode: OpCode.Jump, Operands: [Block to] } && ReferenceEquals(to, arm.Successors[0])) body.RemoveAt(body.Count - 1);
            return body;
        }
        if (Body(match, kernel) is not { Count: <= 1 } matchBody || Body(mismatch, kernel) is not [{ OpCode: OpCode.Move,
                Operands: [LocalVariable selected, Immediate { Value: 0 }] } zero]) return null;
        var join = match.Successors[0];
        if (!ReferenceEquals(join, mismatch.Successors[0]) || ReferenceEquals(join, cfg.ExitBlock) || join.Predecessors.Count != 2) return null;
        if (matchBody.Count == 0 ? !ReferenceEquals(selected, source)
                : matchBody[0] is not { OpCode: OpCode.Move, Operands: [LocalVariable copy, LocalVariable from] }
                  || !ReferenceEquals(copy, selected) || !ReferenceEquals(from, source)) return null;
        return new Diamond(join, selected, zero);
    }

    // source has one definition dominating the kernel besides the select's own `r = 0` (r coalesced with x)
    private static bool StableBesides(MethodAnalysisContext method, ISILControlFlowGraph cfg, LocalVariable source, Block consumer, Instruction zero)
    {
        var writes = cfg.Instructions.Where(i => ReferenceEquals(i.Destination, source) && !ReferenceEquals(i, zero)).ToArray();
        if (method.ParameterLocals.Contains(source)) return writes.Length == 0;
        if (writes.Length != 1 || cfg.Blocks.Where(b => b.Instructions.Contains(writes[0])).ToArray() is not [var home]) return false;
        if (ReferenceEquals(home, consumer)) return consumer.Instructions.IndexOf(writes[0]) < consumer.Instructions.Count - 1;
        return new DominatorInfo(cfg).Dominates(home, consumer);
    }

    internal static bool Pure(Instruction i)
        => i.OpCode is OpCode.Nop or OpCode.Move or OpCode.Add or OpCode.Subtract or OpCode.ShiftLeft or OpCode.ShiftRight
               or OpCode.And or OpCode.Or or OpCode.Xor or OpCode.Not or OpCode.CheckEqual or OpCode.CheckNotEqual
               or OpCode.CheckLess or OpCode.CheckGreater or OpCode.CheckLessOrEqual or OpCode.CheckGreaterOrEqual
           && i.Destination is null or LocalVariable && i.ImplicitDefinition == null;

    // the block's first operation (after private `z = 0`s) reads memory through `value` (or through such a z when value is null)
    internal static bool DereferencesFirst(Block block, LocalVariable? value)
    {
        var zeros = new HashSet<LocalVariable>();
        foreach (var i in block.Instructions)
        {
            if (i.OpCode == OpCode.Nop) continue;
            if (value == null && i is { OpCode: OpCode.Move, Operands: [LocalVariable z, Immediate { Value: 0 }] }) { zeros.Add(z); continue; }
            // (gap-eh round 7) a store through it faults the same way
            if (i is { OpCode: OpCode.Move, Operands: [MemoryOperand or FieldReference, _] } store)
                return (store.Operands[0] switch { MemoryOperand { Base: LocalVariable b } => b, FieldReference { Local: var b, Parent: null } => b, _ => null })
                    is { } written && (value != null ? ReferenceEquals(written, value) : zeros.Contains(written));
            if (i is not { OpCode: OpCode.Move, Operands: [LocalVariable, var read] }) return false;
            var through = read switch
            {
                MemoryOperand { Base: LocalVariable b } => b,
                FieldReference { Local: var b, Parent: null } => b,
                _ => null
            };
            return through != null && (value != null ? ReferenceEquals(through, value) : zeros.Contains(through));
        }
        return false;
    }

    private static IEnumerable<IOperand> Reads(Instruction instruction)
    {
        var destination = instruction.Destination is not LocalVariable ? -1 : instruction.OpCode is OpCode.Call or OpCode.IndirectCall ? 1 : 0;
        return instruction.Operands.Where((_, n) => n != destination);
    }
}
