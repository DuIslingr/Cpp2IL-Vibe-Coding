using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-memory r22) `if (m is A a) F(a.f); else if (m is B b) F(b.f); else if (m is C c) F(c.f);` with f declared separately in each
// class at the same offset: clang merges the three identical arms into ONE tail entered from each class test's success edge, and
// the tail reads [m + k] through the tested object - a field no single class names (BattleSequenceSystem.PreloadCameraAnimation:
// camFile at +0x30 of CameraAnimationPoke / CameraAnimationPosition / DprCameraAnimation). Out of SSA, after the class tests are
// recovered (each predecessor ends `t_i = m isinst C_i; if (t_i == null) goto next`), the tail - H and the blocks only the tail
// enters, up to its exits - is copied per predecessor and, in each copy, m becomes that arm's t_i; the raw accesses [m + k] then
// resolve in C_i's layout. Only when every arm tests the same m, m is not written in the tail, and every raw [m + k] of the tail
// names a field of exactly that width in every arm's class. Straight copies of code each arm already runs change no behaviour.
public static class ClassTestTailDuplication
{
    private const int MaxTailInstructions = 160;

    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var count = 0;
        foreach (var head in graph.Blocks.ToArray())
            if (graph.Blocks.Contains(head) && Duplicate(method, graph, head)) count++;
        return count;
    }

    // the arm's tested object and class: the predecessor ends `flag = (t == null); if (flag) goto elsewhere`, t = source isinst C,
    // and the head is the edge taken when t is not null
    private static (LocalVariable Source, LocalVariable Tested, TypeAnalysisContext Class)? Arm(Block predecessor, Block head)
    {
        if (predecessor.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump, Operands: [var target, LocalVariable flag] } branch
            || predecessor.Successors.Count != 2) return null;
        var headFirst = head.Instructions.FirstOrDefault();
        var jumpsToHead = target is Instruction t && ReferenceEquals(t, headFirst) || target is Block b && ReferenceEquals(b, head);
        Instruction? test = null, isinst = null;
        for (var k = predecessor.Instructions.Count - 2; k >= 0; k--)
        {
            var i = predecessor.Instructions[k];
            if (test == null && i.Destination is LocalVariable d && ReferenceEquals(d, flag)) { test = i; continue; }
            if (test is { Operands: [_, LocalVariable tested, Immediate { Value: 0 }] } && i is { OpCode: OpCode.IsInst } && i.Destination is LocalVariable r
                && ReferenceEquals(r, tested)) { isinst = i; break; }
        }
        if (test == null || isinst is not { Operands: [LocalVariable result, TypeAnalysisContext type, LocalVariable source] }) return null;
        // null test: the head must be the not-null edge
        var nullWhenTaken = test.OpCode == OpCode.CheckEqual;
        if (test.OpCode is not (OpCode.CheckEqual or OpCode.CheckNotEqual) || nullWhenTaken == jumpsToHead) return null;
        return (source, result, type);
    }

    private static bool Duplicate(MethodAnalysisContext method, ISILControlFlowGraph graph, Block head)
    {
        if (head == graph.EntryBlock || head == graph.ExitBlock) return false;
        var predecessors = head.Predecessors.Distinct().ToList();
        if (predecessors.Count < 2 || predecessors.Count != head.Predecessors.Count || predecessors.Contains(head)) return false;
        var arms = new List<(Block Predecessor, LocalVariable Tested, TypeAnalysisContext Class)>();
        LocalVariable? source = null;
        var trace = System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_TAILDUP") == method.UnderlyingPointer.ToString("X");
        foreach (var predecessor in predecessors)
        {
            if (trace) System.Console.Error.WriteLine($"taildup head {head.ID} pred {predecessor.ID}: {Arm(predecessor, head)} last {predecessor.Instructions.LastOrDefault()}");
            if (Arm(predecessor, head) is not var (armSource, tested, type) || source != null && !ReferenceEquals(source, armSource)) return false;
            source = armSource;
            arms.Add((predecessor, tested, type));
        }
        if (source == null || arms.Select(a => a.Class).Distinct().Count() != arms.Count) return false;
        // the tail: the head, then the blocks every predecessor of which is in the tail
        var chain = new List<Block> { head };
        for (var grew = true; grew;)
        {
            grew = false;
            foreach (var block in chain.SelectMany(b => b.Successors).Distinct().ToList())
                if (!chain.Contains(block) && block != graph.ExitBlock && block.Predecessors.Count > 0 && block.Predecessors.All(chain.Contains))
                { chain.Add(block); grew = true; }
        }
        var instructions = chain.SelectMany(b => b.Instructions).ToList();
        if (trace) System.Console.Error.WriteLine($"taildup chain {string.Join(",", chain.Select(b => b.ID))} instructions {instructions.Count}");
        if (instructions.Count > MaxTailInstructions || instructions.Any(i => i.OpCode is OpCode.Phi or OpCode.IndirectJump)
            || instructions.Any(i => i.Destination is LocalVariable d && ReferenceEquals(d, source))) return false;
        // the raw accesses through the tested object: each a field of exactly its width in every arm's class
        var raw = new List<(Instruction Instruction, int Slot, long Addend, int Width)>();
        foreach (var i in instructions)
            for (var slot = 0; slot < i.Operands.Count; slot++)
                if (i.Operands[slot] is MemoryOperand { Base: LocalVariable b, Index: null } m && ReferenceEquals(b, source))
                {
                    var width = i.OpCode == OpCode.Move && slot < 2 ? slot == 0 ? i.NativeWriteSize : i.NativeReadSize : 0;
                    if (trace) System.Console.Error.WriteLine($"taildup raw {i} width {width}");
                    if (width <= 0) return false;
                    raw.Add((i, slot, m.Addend, width));
                }
        if (raw.Count == 0) return false;
        // (gap-memory r23 fix, round 225 NRE) the tail may already name the object through ONE arm's class-test result (typing gave
        // the merged register a single local: `t_1.CamFile` read on every arm, null on arms 2 and 3). All of m, t_1..t_n are the
        // same register there, so each copy names it by its own t_i; a field read through any of them must then exist in every
        // arm's class (declared in a common base), and no t_j may be written in the tail
        var aliases = arms.Select(a => a.Tested).Append(source).ToList();
        if (instructions.Any(i => i.Destination is LocalVariable d && aliases.Contains(d))) return false;
        foreach (var i in instructions)
            foreach (var operand in i.Operands)
                for (var f = operand as FieldReference; f != null; f = f.Parent)
                    if (f.Parent == null && aliases.Contains(f.Local) && f.Field.DeclaringType is { } declaring
                        && !arms.All(a => DerivesFrom(a.Class, declaring)))
                    { if (trace) System.Console.Error.WriteLine($"taildup field {f.Field.Name} of {declaring.FullName} not in every arm"); return false; }
        var resolved = new Dictionary<LocalVariable, List<FieldReference>>();
        foreach (var (_, tested, type) in arms)
        {
            var fields = new List<FieldReference>();
            foreach (var (_, _, addend, width) in raw)
                if ((DirectField(type, tested, addend, width) ?? NestedFieldAccess.FindInMemory(type, tested, addend, width, method)) is { } field) fields.Add(field);
                else { if (trace) System.Console.Error.WriteLine($"taildup no field {type.FullName} +{addend:X} w{width}"); return false; }
            resolved[tested] = fields;
        }
        // one copy per arm (the first arm keeps the original blocks)
        var nextId = graph.Blocks.Max(b => b.ID) + 1;
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        for (var n = 0; n < arms.Count; n++)
        {
            var (predecessor, tested, _) = arms[n];
            List<Block> blocks;
            Dictionary<Instruction, Instruction> map;
            if (n == 0)
            {
                blocks = chain;
                map = instructions.ToDictionary(i => i, i => i);
            }
            else
            {
                map = new Dictionary<Instruction, Instruction>();
                var blockMap = new Dictionary<Block, Block>();
                blocks = new List<Block>();
                foreach (var original in chain)
                {
                    var copy = new Block { ID = nextId++, BlockType = original.BlockType };
                    foreach (var i in original.Instructions)
                    {
                        var c = i.CloneWithIndex(nextIndex++);
                        map[i] = c;
                        copy.Instructions.Add(c);
                    }
                    blockMap[original] = copy;
                    blocks.Add(copy);
                }
                foreach (var original in chain)
                {
                    var copy = blockMap[original];
                    copy.Successors = original.Successors.Select(s => blockMap.TryGetValue(s, out var mapped) ? mapped : s).ToList();
                    copy.Predecessors = original.Predecessors.Where(p => blockMap.ContainsKey(p)).Select(p => blockMap[p]).ToList();
                    foreach (var outside in original.Successors.Where(s => !blockMap.ContainsKey(s))) outside.Predecessors.Add(copy);
                    // jumps inside the tail go to the copies
                    foreach (var c in copy.Instructions)
                        for (var k = 0; k < c.Operands.Count; k++)
                            if (c.Operands[k] is Instruction targetInstruction && map.TryGetValue(targetInstruction, out var mappedTarget)) c.SetOperand(k, mappedTarget);
                            else if (c.Operands[k] is Block targetBlock && blockMap.TryGetValue(targetBlock, out var mappedBlock)) c.SetOperand(k, mappedBlock);
                }
                var copiedHead = blockMap[head];
                copiedHead.Predecessors = [predecessor];
                head.Predecessors.Remove(predecessor);
                for (var s = 0; s < predecessor.Successors.Count; s++)
                    if (predecessor.Successors[s] == head) predecessor.Successors[s] = copiedHead;
                var last = predecessor.Instructions[^1];
                if (last.Operands.Count > 0 && last.Operands[0] is Instruction jumpTarget && ReferenceEquals(jumpTarget, head.Instructions.FirstOrDefault()))
                    last.SetOperand(0, copiedHead.Instructions[0]);
                else if (last.Operands.Count > 0 && last.Operands[0] is Block jumpBlock && jumpBlock == head)
                    last.SetOperand(0, copiedHead);
                graph.Blocks.AddRange(blocks);
            }
            // in this arm's tail the tested object is the arm's class-test result
            foreach (var instruction in blocks.SelectMany(b => b.Instructions))
                for (var k = 0; k < instruction.Operands.Count; k++)
                    foreach (var alias in aliases.Where(a => !ReferenceEquals(a, tested)))
                        if (Substitute(instruction.Operands[k], alias, tested) is { } replaced) instruction.SetOperand(k, replaced);
            var fields = resolved[tested];
            for (var r = 0; r < raw.Count; r++)
            {
                var access = map[raw[r].Instruction];
                access.SetOperand(raw[r].Slot, fields[r]);
                if (raw[r].Slot == 0) access.NativeWriteSize = 0; else access.NativeReadSize = 0;
            }
        }
        return true;
    }

    private static bool DerivesFrom(TypeAnalysisContext type, TypeAnalysisContext declaring)
    {
        for (var t = type; t != null; t = t.BaseType)
            if (ReferenceEquals(t, declaring) || t.FullName == declaring.FullName && t.DeclaringAssembly == declaring.DeclaringAssembly) return true;
        return false;
    }

    // an instance field of the class (or a base) starting at exactly that offset with exactly that width (a reference: 8)
    private static FieldReference? DirectField(TypeAnalysisContext type, LocalVariable root, long offset, int width)
    {
        if (type.IsValueType) return null;
        for (var t = type; t != null; t = t.BaseType)
        {
            if (t is GenericInstanceTypeAnalysisContext || t.HasAnyGenericParameters()) return null;
            foreach (var f in t.Fields)
            {
                if (f.IsStatic || (f.Attributes & System.Reflection.FieldAttributes.Literal) != 0 || f.Offset != offset) continue;
                var size = f.FieldType.IsValueType ? Utils.TypeSizes.UnboxedSize(f.FieldType.IsEnumType ? f.FieldType.EnumUnderlyingType ?? f.FieldType : f.FieldType, 8) : 8;
                if (size != width || f.FieldType.IsValueType && !f.FieldType.IsEnumType && !Utils.TypeSizes.IsScalarValueType(f.FieldType)) return null;
                return new FieldReference(f, root, (int)offset);
            }
        }
        return null;
    }

    // the operand with `from` replaced by `to` (new operand objects: clones share them), or null when it does not mention `from`
    private static IOperand? Substitute(IOperand operand, LocalVariable from, LocalVariable to)
    {
        switch (operand)
        {
            case LocalVariable local:
                return ReferenceEquals(local, from) ? to : null;
            case MemoryOperand memory:
            {
                var b = memory.Base is { } mb ? Substitute(mb, from, to) : null;
                var x = memory.Index is { } mi ? Substitute(mi, from, to) : null;
                return b == null && x == null ? null : new MemoryOperand(b ?? memory.Base, x ?? memory.Index, memory.Addend, memory.Scale);
            }
            case FieldReference field:
            {
                var parent = field.Parent is { } p ? Substitute(p, from, to) as FieldReference : null;
                if (!ReferenceEquals(field.Local, from) && parent == null) return null;
                return new FieldReference(field.Field, ReferenceEquals(field.Local, from) ? to : field.Local, field.Offset) { Parent = parent ?? field.Parent };
            }
            case AddressOf address:
                return Substitute(address.Target, from, to) is { } target ? new AddressOf(target) : null;
            case ArrayAccess access:
            {
                var index = Substitute(access.Index, from, to);
                if (!ReferenceEquals(access.Array, from) && index == null) return null;
                return new ArrayAccess(ReferenceEquals(access.Array, from) ? to : access.Array, index ?? access.Index);
            }
            default:
                return null;
        }
    }
}
