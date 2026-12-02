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
                && a == RuntimeMetadataLayout.HierarchyDepth)) return 0;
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
            || depthAddend != RuntimeMetadataLayout.HierarchyDepth || !ReferenceEquals(Class(targetClass, defs), targetType)
            || Own(tableLocal) is not { OpCode: OpCode.Move, NativeReadSize: 8,
                Operands: [_, MemoryOperand { Base: LocalVariable klass, Index: null, Scale: 0, Addend: 0xC8 }] } table
            || Own(klass) is not { OpCode: OpCode.Move, NativeReadSize: 8,
                Operands: [_, MemoryOperand { Base: LocalVariable source, Index: null, Scale: 0, Addend: 0 }] } klassLoad) return false;
        if (source.Type is not { IsValueType: false }
            || source.Type is PointerTypeAnalysisContext or ByRefTypeAnalysisContext or RuntimeClassTypeAnalysisContext
            || !InlineClassTestRecovery.StableSource(method, source, block)) return false;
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

        var thisSource = !method.IsStatic && source.IsThis && !cfg.Instructions.Any(i => ReferenceEquals(i.Destination, source));
        var nullFaults = thisSource || DominatingReferenceGuardProof.NonNullAt(method, source, block);
        if (!nullFaults)
        {
            // the native fault on [x] comes first: nothing effectful may follow it in this block
            var from = block.Instructions.IndexOf(klassLoad);
            if (block.Instructions.Skip(from + 1).Any(i => !kernel.Contains(i) && !Pure(i))) return false;
        }

        // rewrite: r = x isinst T; if (r == null) goto mismatch
        var result = new LocalVariable("isinst_" + block.ID, new(null, "isinst_" + block.ID), targetType);
        var flag = new LocalVariable("isinst_null_" + block.ID, new(null, "isinst_null_" + block.ID), method.AppContext.SystemTypes.SystemBooleanType);
        method.Locals.Add(result); method.Locals.Add(flag);
        var index = jump.Index;
        var original = block.Instructions.ToList();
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
        if (!nullFaults && !(DereferencesFirst(match, result) && (folded || DereferencesFirst(mismatch, null))))
        {
            // the null case is not proven the same: leave it all as it was
            foreach (var (instruction, n, before) in replaced) instruction.SetOperand(n, before);
            block.Instructions = original;
            method.Locals.Remove(result); method.Locals.Remove(flag);
            return false;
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

    private static bool Pure(Instruction i)
        => i.OpCode is OpCode.Nop or OpCode.Move or OpCode.Add or OpCode.Subtract or OpCode.ShiftLeft or OpCode.ShiftRight
               or OpCode.And or OpCode.Or or OpCode.Xor or OpCode.Not or OpCode.CheckEqual or OpCode.CheckNotEqual
               or OpCode.CheckLess or OpCode.CheckGreater or OpCode.CheckLessOrEqual or OpCode.CheckGreaterOrEqual
           && i.Destination is null or LocalVariable && i.ImplicitDefinition == null;

    // the block's first operation (after private `z = 0`s) reads memory through `value` (or through such a z when value is null)
    private static bool DereferencesFirst(Block block, LocalVariable? value)
    {
        var zeros = new HashSet<LocalVariable>();
        foreach (var i in block.Instructions)
        {
            if (i.OpCode == OpCode.Nop) continue;
            if (value == null && i is { OpCode: OpCode.Move, Operands: [LocalVariable z, Immediate { Value: 0 }] }) { zeros.Add(z); continue; }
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
