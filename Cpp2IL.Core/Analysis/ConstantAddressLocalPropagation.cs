using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) A register that holds the address of one local on every path (two arms each `add x0, sp, #8` before a shared
// call: the SSA phi became a local assigned `&sick` in both predecessors) is that address. Typed after the struct it points to,
// the merged local stored a managed pointer into a struct-typed local ("stores M into V", calc.MakeDefaultPokeSickCont). When
// every write of a local is `L = &X` for the same X and every read of L is a whole operand, the reads become &X and the writes go.
public static class ConstantAddressLocalPropagation
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var instructions = graph.Instructions.ToList();
        var count = 0; var resolve = false;
        foreach (var group in instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!))
        {
            var local = group.Key;
            if (local.IsThis || local.IsReturn || local.IsReturnBuffer || method.ParameterLocals.Contains(local)) continue;
            var writes = group.ToList();
            if (writes.Any(w => w is not { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: LocalVariable }] })) continue;
            var targets = writes.Select(w => ((AddressOf)w.Operands[1]).Target).Distinct().ToList();
            if (targets.Count != 1 || ReferenceEquals(targets[0], local)) continue;
            var reads = instructions.Where(i => !writes.Contains(i) && i.Operands.Any(o => Mentions(o, local))).ToList();
            // every read is the local itself as a whole operand (never a field, memory base or address of it)
            // (or the base of a memory access through it: [L + k] is [X + k], X's field once resolved)
            if (reads.Any(r => r.Operands.Select((o, n) => (o, n)).Any(p => Mentions(p.o, local)
                    && (p.o is not (LocalVariable or MemoryOperand { Index: null, Base: LocalVariable }) || targets[0] is not LocalVariable && p.o is MemoryOperand
                        || r.IsAssignment && p.n == (r.IsCall ? 1 : 0) && p.o is LocalVariable)))) continue;
            foreach (var read in reads)
                for (var n = 0; n < read.Operands.Count; n++)
                    if (read.Operands[n] is LocalVariable l && ReferenceEquals(l, local))
                        read.SetOperand(n, new AddressOf(targets[0]));
                    else if (read.Operands[n] is MemoryOperand { Base: LocalVariable b } m && ReferenceEquals(b, local))
                        resolve |= ThroughAddress(read, n, m, (LocalVariable)targets[0]);
            foreach (var write in writes) { write.OpCode = OpCode.Nop; write.SetOperands(); }
            count++;
        }
        count += NullOrAddressWebs(method, graph, ref resolve);
        // (gap-verify r10) the fields now read through X type their destinations, and what those values index (an int[] field's
        // Length and elements: SoftwareKeyboard.OpenInternal's keyboardConfig.separateTextPos, read through a copy slot's address)
        // resolves like any other access - the type fixpoint again, as after LateFieldAddressFold
        if (resolve) { LocalVariables.ResolveTypesAndFields(method); ArrayRecovery.RecoverAccesses(method); DeadCodeEliminator.Run(method); }
        return count;
    }

    // [&X + k] read or written through the address: X itself at offset 0 when the access is X's whole width (a scalar, a
    // reference, a T of an open body, or a still untyped slot), else [X + k] for the field resolver (true: resolve again)
    private static bool ThroughAddress(Instruction read, int n, MemoryOperand m, LocalVariable whole)
    {
        // (gap-battleui) [&X + 0] of a scalar (or still untyped) X is X itself, at X's whole width: the inlined
        // Mathe.Rewind(v, 0, max) reads `*(v > max ? &zero : &this._pokeIndex)` with zero a stack slot
        // (BUISituationDetail.OnChangePoke); a struct X keeps [X + k] for the field resolver
        var width = n == 0 && read.IsAssignment ? read.NativeWriteSize : read.NativeReadSize;
        if (m.Addend == 0 && (whole.Type == null && width is 0 or 1 or 2 or 4 or 8
                || whole.Type is { } wholeType && TypeSizes.IsScalarValueType(wholeType)
                    && (width == 0 || TypeSizes.UnboxedSize(wholeType, 8) == width)
                // (gap-battleui r4) a reference / an open T held as a pointer, read whole
                || whole.Type is { IsValueType: false } and not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext) && width is 0 or 8))
        {
            read.SetOperand(n, whole);
            // an untyped slot (a constant spilled for the address: `str wzr, [sp, #0xc]`) takes the scalar type
            // of the value it is moved to / from
            if (whole.Type == null && read is { OpCode: OpCode.Move, Operands.Count: 2 } && read.Operands[1 - n] is LocalVariable
                    { Type: { } otherType } && TypeSizes.IsScalarValueType(otherType)
                && (width == 0 || TypeSizes.UnboxedSize(otherType, 8) == width))
                whole.Type = otherType;
            return false;
        }
        read.SetOperand(n, new MemoryOperand(whole, addend: m.Addend));
        return true;
    }

    // (gap-battleui r4, Mem.DelAryIDisposable<T>: `csel x25, x21, x23, eq` after `cmp x9, #0`, then `cbz x9` before
    // `ldr x21, [x25]`) a web of locals joined by copies whose every other write is the address of ONE local X or null (0),
    // and whose every read outside the web is the base of a memory access: a load through null faults, so each access that
    // completes goes through &X - the reads are X's (as above), the web goes
    private static int NullOrAddressWebs(MethodAnalysisContext method, Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, ref bool resolve)
    {
        var instructions = graph.Instructions.ToList();
        var writesOf = instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.ToList());
        var done = new HashSet<LocalVariable>();
        var count = 0;
        foreach (var start in writesOf.Keys.ToList())
        {
            if (done.Contains(start) || !writesOf[start].Any(w => w is { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: LocalVariable }] })) continue;
            var web = new HashSet<LocalVariable>();
            var work = new Stack<LocalVariable>();
            work.Push(start);
            LocalVariable? target = null;
            var ok = true;
            var hasNull = false;
            while (work.Count > 0 && ok)
            {
                var local = work.Pop();
                if (!web.Add(local)) continue;
                if (local.IsThis || local.IsReturn || local.IsReturnBuffer || method.ParameterLocals.Contains(local) || web.Count > 16
                    || !writesOf.TryGetValue(local, out var writes)) { ok = false; break; }
                foreach (var w in writes)
                {
                    switch (w)
                    {
                        case { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: LocalVariable x }] }:
                            if (target != null && !ReferenceEquals(target, x) || web.Contains(x)) ok = false;
                            target = x;
                            break;
                        case { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 }] }:
                            hasNull = true;
                            break;
                        case { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, LocalVariable copied] }:
                            work.Push(copied);
                            break;
                        default:
                            ok = false;
                            break;
                    }
                    if (!ok) break;
                }
            }
            foreach (var member in web) done.Add(member);
            if (!ok || target == null || !hasNull) continue;   // (no null write: the single-local rule above owns it)
            var webWrites = web.SelectMany(l => writesOf[l]).ToHashSet();
            var reads = instructions.Where(i => !webWrites.Contains(i) && i.Operands.Any(o => web.Any(l => Mentions(o, l)))).ToList();
            if (reads.Count == 0 || reads.Any(r => r.Operands.Any(o => web.Any(l => Mentions(o, l)) && o is not MemoryOperand { Index: null, Base: LocalVariable b } || o is MemoryOperand { Base: LocalVariable bb } && web.Contains(bb) && r.IsCall))) continue;
            foreach (var read in reads)
                for (var n = 0; n < read.Operands.Count; n++)
                    if (read.Operands[n] is MemoryOperand { Base: LocalVariable b } m && web.Contains(b))
                        resolve |= ThroughAddress(read, n, m, target);
            foreach (var write in webWrites) { write.OpCode = OpCode.Nop; write.SetOperands(); }
            count++;
        }
        return count;
    }

    private static bool Mentions(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        AddressOf { Target: var t } => Mentions(t, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Mentions(f.Parent, local),
        MemoryOperand m => m.Base != null && Mentions(m.Base, local) || m.Index != null && Mentions(m.Index, local),
        _ => false
    };
}
