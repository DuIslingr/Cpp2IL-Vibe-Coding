using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-boot r3) A struct-element array walked with a stepping element POINTER next to the counter (Setup.player_balldeco:
// `x21 = arr + 0x20` before the loop, `x21 += 24` beside `i += 1` at the loop's end; the element passed as `ref this`
// (capsuleDatas[i].Clear()) and written whole with raw pieces from a `ref` return (capsuleDatas[i] = GetCapsuleData(id))).
// (1) P with exactly two definitions - P = A + c0 (A an array local of struct elements defined once, c0 = 0x20 + k0*size) and
// P = P + size - and a counter I defined by I = k0 in the block of P's start and stepped by 1 (I = I + 1, or T = I + 1 ... I = T)
// in the block of P's step, with no use of P between the two steps: P is &A[I] at every use. Each use gets its own
// E = &A[(int)I] right before it; P's definitions go.
// The element's raw piece copies through E (capsuleDatas[i] = GetCapsuleData(id): 8 + 8 bytes and the reference field from the
// returned ref) are then split into field copies by the later piece passes.
public static class ElementPointerInductionRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        return Pointers(method);
    }

    private static Dictionary<LocalVariable, List<Instruction>> Definitions(Graphs.ISILControlFlowGraph graph)
        => graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.ToList());

    private static Graphs.Block BlockOf(Graphs.ISILControlFlowGraph graph, Instruction instruction)
        => graph.Blocks.First(b => b.Instructions.Contains(instruction));

    private static int Pointers(MethodAnalysisContext method)
    {
        var graph = method.ControlFlowGraph!;
        var system = method.AppContext.SystemTypes;
        var defs = Definitions(graph);
        var count = 0;
        foreach (var (pointer, pointerDefs) in defs.ToList())
        {
            if (pointerDefs.Count != 2 || pointer.IsThis || method.ParameterLocals.Contains(pointer)) continue;
            var start = pointerDefs.FirstOrDefault(d => d is { OpCode: OpCode.Add, Operands: [_, LocalVariable { Type: SzArrayTypeAnalysisContext }, Immediate] });
            var step = pointerDefs.FirstOrDefault(d => d is { OpCode: OpCode.Add, Operands: [_, LocalVariable self, Immediate] } && ReferenceEquals(d.Operands[1], pointer));
            if (start == null || step == null) continue;
            var array = (LocalVariable)start.Operands[1];
            var element = ((SzArrayTypeAnalysisContext)array.Type!).ElementType;
            if (!element.IsValueType || element.IsEnumType || TypeSizes.IsScalarValueType(element) || element.HasAnyGenericParameters()
                || element is GenericInstanceTypeAnalysisContext) continue;
            var size = TypeSizes.UnboxedSize(element, 8);
            var c0 = ((Immediate)start.Operands[2]).Value;
            if (size <= 0 || ((Immediate)step.Operands[2]).Value != size || c0 < 0x20 || (c0 - 0x20) % size != 0) continue;
            var k0 = (c0 - 0x20) / size;
            if (defs.GetValueOrDefault(array)?.Count != 1 || array.IsThis) continue;
            var startBlock = BlockOf(graph, start);
            var stepBlock = BlockOf(graph, step);
            // the array defined before P's start in that block (or in a block before: only one definition, P's start reads it)
            // the counter: defined once to k0 in P's start block, stepped by one in P's step block
            LocalVariable? counter = null; Instruction? counterStepDone = null;
            foreach (var (candidate, candidateDefs) in defs)
            {
                if (candidateDefs.Count is < 2 or > 2 || ReferenceEquals(candidate, pointer) || candidate.Type is not { } ct
                    || ct.FullName is not ("System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64")) continue;
                var init = candidateDefs.FirstOrDefault(d => d is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: var v }] } && v == k0);
                if (init == null || !startBlock.Instructions.Contains(init)) continue;
                var other = candidateDefs.First(d => !ReferenceEquals(d, init));
                if (!stepBlock.Instructions.Contains(other)) continue;
                if (other is { OpCode: OpCode.Add, Operands: [_, LocalVariable s1, Immediate { Value: 1 }] } && ReferenceEquals(s1, candidate))
                { counter = candidate; counterStepDone = other; break; }
                if (other is { OpCode: OpCode.Move, Operands: [_, LocalVariable via] } && defs.GetValueOrDefault(via) is [{ OpCode: OpCode.Add, Operands: [_, LocalVariable s2, Immediate { Value: 1 }] } viaDef]
                    && ReferenceEquals(s2, candidate) && stepBlock.Instructions.Contains(viaDef)
                    && stepBlock.Instructions.IndexOf(viaDef) < stepBlock.Instructions.IndexOf(other)
                    // the counter is not read between T = I + 1 and I = T except by T's definition
                    && stepBlock.Instructions.Skip(stepBlock.Instructions.IndexOf(viaDef) + 1).Take(stepBlock.Instructions.IndexOf(other) - stepBlock.Instructions.IndexOf(viaDef) - 1)
                        .All(i => !i.Operands.Any(o => Mentions(o, candidate))))
                { counter = candidate; counterStepDone = other; break; }
            }
            if (counter == null || counterStepDone == null) continue;
            // copies of P (Q = P, Q defined only there - a write-barrier helper's x0 = x21) are P too, where they are read
            var copies = graph.Instructions.Where(i => i is { OpCode: OpCode.Move, Operands: [LocalVariable q, LocalVariable from] } && ReferenceEquals(from, pointer)
                && !ReferenceEquals(q, pointer) && defs.GetValueOrDefault(q)?.Count == 1 && !method.ParameterLocals.Contains(q)).ToList();
            var names = new List<LocalVariable> { pointer };
            names.AddRange(copies.Select(c => (LocalVariable)c.Operands[0]));
            bool MentionsAny(IOperand o) => names.Any(n => Mentions(o, n));
            // no use of P between the two steps (P already stepped while I is not, or the reverse); the starts likewise
            bool Between(Graphs.Block block, Instruction a, Instruction b)
            {
                int ia = block.Instructions.IndexOf(a), ib = block.Instructions.IndexOf(b);
                var (lo, hi) = ia < ib ? (ia, ib) : (ib, ia);
                return block.Instructions.Skip(lo + 1).Take(hi - lo - 1).Any(i => i.Operands.Any(MentionsAny));
            }
            var counterInit = defs[counter].First(d => !ReferenceEquals(d, counterStepDone));
            if (Between(stepBlock, step, counterStepDone) || Between(startBlock, start, counterInit)) continue;
            // the array's own definition reaches P's start: in that block before it, or in another block (one definition)
            var arrayDef = defs[array][0];
            if (startBlock.Instructions.Contains(arrayDef) && startBlock.Instructions.IndexOf(arrayDef) > startBlock.Instructions.IndexOf(start)) continue;
            // a copy read only in its own block after the copy (P unchanged in between: no step of P there)
            if (copies.Any(c => graph.Instructions.Where(i => i.Operands.Any(o => Mentions(o, (LocalVariable)c.Operands[0])) && !ReferenceEquals(i, c))
                    .Any(i => !BlockOf(graph, c).Instructions.Contains(i) || BlockOf(graph, c).Instructions.IndexOf(i) < BlockOf(graph, c).Instructions.IndexOf(c)
                        || BlockOf(graph, c).Instructions.Contains(step) && BlockOf(graph, c).Instructions.IndexOf(step) > BlockOf(graph, c).Instructions.IndexOf(c)
                            && BlockOf(graph, c).Instructions.IndexOf(step) < BlockOf(graph, c).Instructions.IndexOf(i)))) continue;
            var uses = graph.Instructions.Where(i => !ReferenceEquals(i, start) && !ReferenceEquals(i, step) && !copies.Contains(i) && i.Operands.Any(MentionsAny)).ToList();
            if (uses.Count == 0) continue;
            // every use's operands must be ones Replace can rewrite
            if (uses.Any(u => u.Operands.Any(o => names.Any(n => Mentions(o, n) && !Replaceable(o, n))))) continue;
            // only element writes and element references (a store through P, P as a call's receiver / ref argument, P copied):
            // loads through P are left to the induction passes, which name them as element reads already (RecordWork.GetNullGroup's
            // group[i].name walk, SealEditSceneController.PlayReportCurrentCapsuleData)
            if (uses.Any(u => u.Operands.Skip(u.OpCode == OpCode.Move || u.Destination != null ? 1 : 0).Any(o => o is MemoryOperand or FieldReference && MentionsAny(o)))) continue;
            var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
            foreach (var use in uses)
            {
                var home = BlockOf(graph, use);
                var name = "element_ptr_" + method.Locals.Count;
                var e = new LocalVariable(name, new Register(null, name), new ByRefTypeAnalysisContext(element));
                method.Locals.Add(e);
                var prefix = new List<Instruction>();
                IOperand index = counter;
                if (counter.Type!.FullName != "System.Int32")
                {
                    var iname = "element_index_" + method.Locals.Count;
                    var narrowed = new LocalVariable(iname, new Register(null, iname), system.SystemInt32Type);
                    method.Locals.Add(narrowed);
                    prefix.Add(new Instruction(nextIndex++, OpCode.NumericConvert, narrowed, system.SystemInt32Type, counter.Type, counter));
                    index = narrowed;
                }
                if (k0 != 0)
                {
                    var bname = "element_index_" + method.Locals.Count;
                    var biased = new LocalVariable(bname, new Register(null, bname), system.SystemInt32Type);
                    method.Locals.Add(biased);
                    prefix.Add(new Instruction(nextIndex++, OpCode.Add, biased, index, new Immediate(k0)));
                    index = biased;
                }
                prefix.Add(new Instruction(nextIndex++, OpCode.Move, e, new AddressOf(new ArrayAccess(array, index))));
                home.Instructions.InsertRange(home.Instructions.IndexOf(use), prefix);
                foreach (var branch in graph.Instructions)
                for (var s = 0; s < branch.Operands.Count; s++)
                    if (ReferenceEquals(branch.Operands[s], use)) branch.SetOperand(s, prefix[0]);
                for (var s = 0; s < use.Operands.Count; s++)
                    foreach (var n in names)
                        if (Mentions(use.Operands[s], n)) use.SetOperand(s, Replace(use.Operands[s], n, e));
            }
            foreach (var d in copies.Append(start).Append(step)) { d.OpCode = OpCode.Nop; d.SetOperands(); }
            count++;
            defs = Definitions(graph);
        }
        return count;
    }

    private static bool Replaceable(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable => true,
        MemoryOperand m => (m.Base is LocalVariable || m.Base == null) && (m.Index == null || !Mentions(m.Index, local)),
        FieldReference f => f.Parent == null,
        _ => false,
    };

    private static IOperand Replace(IOperand operand, LocalVariable local, LocalVariable replacement) => operand switch
    {
        LocalVariable l when ReferenceEquals(l, local) => replacement,
        MemoryOperand m when m.Base is LocalVariable b && ReferenceEquals(b, local) => new MemoryOperand(replacement, m.Index, m.Addend, m.Scale),
        FieldReference f when ReferenceEquals(f.Local, local) => new FieldReference(f.Field, replacement, f.Offset),
        _ => operand,
    };

    private static bool Mentions(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        MemoryOperand m => m.Base != null && Mentions(m.Base, local) || m.Index != null && Mentions(m.Index, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Mentions(f.Parent, local),
        AddressOf a => Mentions(a.Target, local),
        ArrayAccess aa => Mentions(aa.Array, local) || Mentions(aa.Index, local),
        _ => false,
    };
}
