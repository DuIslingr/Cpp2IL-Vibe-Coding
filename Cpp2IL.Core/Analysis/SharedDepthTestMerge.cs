using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (gap-eh round 8) `x as T` reached from two places (EvEntityCommand..ctor: after the player test and after the plain branch):
// clang keeps one hierarchy-slot block and gives each way in its own depth test, each loading x's class and T's depth into the
// same registers the slot block reads:
//
//   P1: ...; k = [x]; dt = [T + depth]; if ([k + depth] < dt) goto F      P2: ...; k = [x]; dt = [T + depth]; if (...) goto F
//                                     \                                    /
//                                      A: if ([[k + 0xC8] + dt*8 - 8] != T) ...
//
// Out of SSA those registers have one write per way in, so no kernel matcher sees a single depth test. When every way into A is
// such a test of the same x against the same T failing to the same F, they are one test: each way in jumps to a new depth
// block D that computes it once (and the values A reads), and the copies in the ways in go.
public static class SharedDepthTestMerge
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.AppContext.InstructionSet is not InstructionSets.NewArmV8InstructionSet
            || !RuntimeMetadataLayout.IsVerifiedProfile(method.AppContext.UnityVersion)
            || method.AppContext.Binary.PointerSizeBytes != 8 || method.ControlFlowGraph is not { } cfg) return 0;
        var depthAddend = RuntimeMetadataLayout.HierarchyDepthOf(method);
        if (!cfg.Instructions.Any(i => i is { OpCode: OpCode.Move, NativeReadSize: 1, Operands: [_, MemoryOperand { Addend: var a }] } && a == depthAddend)) return 0;
        var count = 0;
        foreach (var ancestor in cfg.Blocks.ToArray())
            if (cfg.Blocks.Contains(ancestor) && TryMerge(method, cfg, ancestor, depthAddend)) count++;
        return count;
    }

    private enum Value { Klass, SourceDepth, Target, TargetDepth }

    private sealed class Way
    {
        public required Block Block;
        public required LocalVariable Source;
        public required TypeAnalysisContext Target;
        public required Instruction KlassLoad;
        public required Instruction Jump;
        public required IOperand TargetOperand;
        public TypeAnalysisContext? TargetClassType;
        public readonly HashSet<Instruction> Kernel = [];
        public readonly Dictionary<LocalVariable, Value> Values = new();
    }

    private static bool TryMerge(MethodAnalysisContext method, ISILControlFlowGraph cfg, Block ancestor, long depthAddend)
    {
        if (ancestor.Predecessors.Count < 2 || ancestor.Predecessors.Distinct().Count() != ancestor.Predecessors.Count
            || ancestor.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump }
            || !ancestor.Instructions.Any(i => i is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Addend: -8 }] })
            || !ancestor.Instructions.Any(i => i is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Addend: 0xC8 }] })) return false;
        var ways = new List<Way>();
        Block? fail = null;
        foreach (var block in ancestor.Predecessors)
        {
            if (block.Successors.Count != 2 || ReferenceEquals(block, ancestor) || Analyse(block, ancestor, depthAddend) is not { } way) return false;
            var other = block.Successors.First(b => !ReferenceEquals(b, ancestor));
            if (fail != null && !ReferenceEquals(fail, other)) return false;
            fail = other;
            ways.Add(way);
        }
        if (fail == null || ReferenceEquals(fail, ancestor)) return false;
        var source = ways[0].Source; var target = ways[0].Target;
        if (ways.Any(w => !ReferenceEquals(w.Source, source) || !ReferenceEquals(w.Target, target))) return false;
        if (source.Type is not { IsValueType: false }) return false;
        // the locals the ancestor reads from the ways in: each way defines every one of them, as the same value
        var read = ancestor.Instructions.SelectMany(i => i.Operands.Where((o, n) => !(n == 0 && ReferenceEquals(o, i.Destination))))
            .SelectMany(Locals).Distinct().ToList();
        var carried = new Dictionary<LocalVariable, Value>();
        foreach (var local in read)
        {
            var defined = ways.Where(w => w.Block.Instructions.Any(i => ReferenceEquals(i.Destination, local))).ToList();
            if (defined.Count == 0) continue;
            if (defined.Count != ways.Count || ways.Any(w => !w.Values.ContainsKey(local))) return false;
            var value = ways[0].Values[local];
            if (ways.Any(w => w.Values[local] != value)) return false;
            carried[local] = value;
        }
        if (!carried.ContainsValue(Value.Klass) || !carried.ContainsValue(Value.TargetDepth)) return false;
        // the kernel's values are read nowhere else (the ancestor reads only the carried ones)
        var kernelLocals = ways.SelectMany(w => w.Kernel).Select(i => i.Destination).OfType<LocalVariable>().ToHashSet();
        foreach (var block in cfg.Blocks)
        foreach (var instruction in block.Instructions)
        {
            if (ways.Any(w => w.Kernel.Contains(instruction))) continue;
            var reads = instruction.Operands.Where((o, n) => !(n == 0 && ReferenceEquals(o, instruction.Destination))).SelectMany(Locals);
            if (reads.Any(l => kernelLocals.Contains(l) && !(ReferenceEquals(block, ancestor) && carried.ContainsKey(l)))) return false;
        }
        if (!InlineClassTestRecovery.StableSource(method, source, ancestor)) return false;

        // the new depth block
        var nextId = cfg.Blocks.Max(b => b.ID) + 1;
        var nextIndex = cfg.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        LocalVariable Temp(string stem, TypeAnalysisContext? type)
        {
            var name = stem + nextIndex;
            var local = new LocalVariable(name, new Register(null, name), type);
            method.Locals.Add(local);
            return local;
        }
        var first = ways[0];
        var klassType = first.KlassLoad.Destination is LocalVariable { Type: var kt } ? kt : null;
        var klass = Temp("shared_klass_", klassType);
        var sourceDepth = Temp("shared_depth_", null);
        var targetClass = Temp("shared_target_", first.TargetClassType);
        var targetDepth = Temp("shared_target_depth_", null);
        var less = Temp("shared_less_", method.AppContext.SystemTypes.SystemBooleanType);
        var address = first.Jump.NativeAddress;
        var depth = new Block { ID = nextId };
        depth.Instructions =
        [
            new Instruction(nextIndex++, OpCode.Move, klass, new MemoryOperand(source)) { NativeAddress = first.KlassLoad.NativeAddress, NativeReadSize = 8 },
            new Instruction(nextIndex++, OpCode.Move, sourceDepth, new MemoryOperand(klass, addend: depthAddend)) { NativeAddress = address, NativeReadSize = 1 },
            new Instruction(nextIndex++, OpCode.Move, targetClass, first.TargetOperand) { NativeAddress = address },
            new Instruction(nextIndex++, OpCode.Move, targetDepth, new MemoryOperand(targetClass, addend: depthAddend)) { NativeAddress = address, NativeReadSize = 1 },
            new Instruction(nextIndex++, OpCode.CheckLess, less, sourceDepth, targetDepth) { NativeAddress = address },
        ];
        foreach (var (local, value) in carried)
            depth.Instructions.Add(new Instruction(nextIndex++, OpCode.Move, local, value switch
            {
                Value.Klass => klass, Value.SourceDepth => sourceDepth, Value.Target => targetClass, _ => targetDepth
            }) { NativeAddress = address });
        depth.Instructions.Add(new Instruction(nextIndex++, OpCode.ConditionalJump, fail, less) { NativeAddress = address });
        depth.Successors = [fail, ancestor];
        cfg.Blocks.Add(depth);
        foreach (var way in ways)
        {
            way.Block.Instructions.RemoveAll(i => way.Kernel.Contains(i));
            way.Block.Instructions.Add(new Instruction(nextIndex++, OpCode.Jump, depth) { NativeAddress = way.Jump.NativeAddress });
            way.Block.Successors.Clear();
            way.Block.Successors.Add(depth);
            depth.Predecessors.Add(way.Block);
            fail.Predecessors.Remove(way.Block);
            ancestor.Predecessors.Remove(way.Block);
            way.Block.CalculateBlockType();
        }
        fail.Predecessors.Add(depth);
        ancestor.Predecessors.Add(depth);
        depth.CalculateBlockType();
        return true;
    }

    private static IEnumerable<LocalVariable> Locals(IOperand operand) => operand switch
    {
        LocalVariable l => [l],
        MemoryOperand m => new[] { m.Base, m.Index }.OfType<LocalVariable>(),
        _ => []
    };

    // the way in's depth test (through Not/copy chains, every step in the block) and the values its locals hold at its end
    private static Way? Analyse(Block block, Block ancestor, long depthAddend)
    {
        if (block.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump, Operands: [Block taken, LocalVariable flag] } jump) return null;
        // the last write of each local in the block
        var last = new Dictionary<LocalVariable, Instruction>();
        var counts = new Dictionary<LocalVariable, int>();
        foreach (var i in block.Instructions)
            if (i.Destination is LocalVariable d) { last[d] = i; counts[d] = counts.GetValueOrDefault(d) + 1; }
        Instruction? Def(LocalVariable l) => counts.GetValueOrDefault(l) == 1 ? last[l] : null;
        IOperand Follow(IOperand operand)
        {
            for (var n = 0; n < 8 && operand is LocalVariable l && Def(l) is { OpCode: OpCode.Move, Operands: [_, LocalVariable or TypeAnalysisContext] } d; n++)
                operand = d.Operands[1];
            return operand;
        }
        var kernel = new HashSet<Instruction> { jump };
        var whenTrue = true; IOperand condition = flag; Instruction? compare = null;
        for (var n = 0; n < 8 && condition is LocalVariable c && Def(c) is { } d; n++)
        {
            kernel.Add(d);
            if (d is { OpCode: OpCode.Not, Operands: [_, LocalVariable inner] }) { whenTrue = !whenTrue; condition = inner; continue; }
            if (d is { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] }) { condition = copied; continue; }
            compare = d; break;
        }
        if (compare is not { OpCode: OpCode.CheckLess or OpCode.CheckGreaterOrEqual, Operands: [_, LocalVariable left, LocalVariable right] }) return null;
        // taken on failure: (less) == whenTrue jumps when x's depth is below T's
        var lessTaken = (compare.OpCode == OpCode.CheckLess) == whenTrue;
        var failure = lessTaken ? taken : block.Successors.FirstOrDefault(b => !ReferenceEquals(b, taken));
        if (failure == null || ReferenceEquals(failure, ancestor)) return null;
        Instruction? Load(LocalVariable l) => Def(l) is { OpCode: OpCode.Move, NativeReadSize: 1, Operands: [_, MemoryOperand { Index: null, Scale: 0, Addend: var a, Base: LocalVariable }] } d
            && a == depthAddend ? d : null;
        if (Load(left) is not { } sourceDepthLoad || Load(right) is not { } targetDepthLoad) return null;
        var klassLocal = (LocalVariable)((MemoryOperand)sourceDepthLoad.Operands[1]).Base!;
        var targetLocal = (LocalVariable)((MemoryOperand)targetDepthLoad.Operands[1]).Base!;
        var klassFollowed = Follow(klassLocal) as LocalVariable;
        if (klassFollowed == null || Def(klassFollowed) is not { OpCode: OpCode.Move, NativeReadSize: 8,
                Operands: [_, MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable source }] } klassLoad) return null;
        var targetOperand = Follow(targetLocal);
        var target = targetOperand switch
        {
            RuntimeClassTypeAnalysisContext r => r.RepresentedType,
            TypeAnalysisContext t when t is not (RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext) => t,
            LocalVariable { Type: RuntimeClassTypeAnalysisContext r } => r.RepresentedType,
            _ => null
        };
        if (target is not { IsValueType: false, IsInterface: false }) return null;
        if (targetOperand is LocalVariable) return null; // a typeof constant, so the new block can load it again
        var way = new Way { Block = block, Source = source, Target = target, KlassLoad = klassLoad, Jump = jump, TargetOperand = targetOperand, TargetClassType = targetLocal.Type };
        kernel.UnionWith([sourceDepthLoad, targetDepthLoad, klassLoad]);
        if (Def(targetLocal) is { } targetDef) kernel.Add(targetDef);
        if (Def(klassLocal) is { } klassCopy) kernel.Add(klassCopy);
        // every local's value at the block's end in terms of the kernel (copies of klass / target / the depths)
        foreach (var (local, d) in last)
        {
            if (counts[local] != 1) continue;
            Value? v = null;
            var followed = Follow(local);
            if (ReferenceEquals(followed, klassFollowed) || ReferenceEquals(local, klassFollowed)) v = Value.Klass;
            else if (ReferenceEquals(local, left)) v = Value.SourceDepth;
            else if (ReferenceEquals(local, right)) v = Value.TargetDepth;
            else if (d is { OpCode: OpCode.Move, Operands: [_, var src] } && Follow(src) is var fs
                     && (fs is RuntimeClassTypeAnalysisContext rr && ReferenceEquals(rr.RepresentedType, target)
                         || fs is TypeAnalysisContext tt && ReferenceEquals(tt, target)
                         || fs is LocalVariable { Type: RuntimeClassTypeAnalysisContext rl } && ReferenceEquals(rl.RepresentedType, target)))
                v = Value.Target;
            if (v is { } value)
            {
                way.Values[local] = value;
                if (d.OpCode == OpCode.Move) kernel.Add(d);
            }
        }
        way.Kernel.UnionWith(kernel);
        return way;
    }
}
