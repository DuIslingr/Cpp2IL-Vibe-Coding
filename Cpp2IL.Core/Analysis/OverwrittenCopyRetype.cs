using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (gap-battleui r4) a copy `r = x` at the end of a block whose only successor starts by writing r again (the class test's null
// bypass after the success-side copy `r = isinst` moved to the success block's start: SanpoPairState.CommonUpdate) is dead; it goes.
// When every copy left into r copies locals of one class derived from r's declared type (the isinst results), r takes that
// type, so its member reads resolve (`[r + 0x38]` = AIFureaiModel's field, not an unmanaged load through an AIModel).
public static class OverwrittenCopyRetype
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } cfg) return 0;
        var touched = new HashSet<LocalVariable>();
        foreach (var block in cfg.Blocks)
        {
            if (block.Successors is not [var next] || next == cfg.ExitBlock) continue;
            var head = next.Instructions.FirstOrDefault(i => i.OpCode != OpCode.Nop);
            if (head is not { OpCode: OpCode.Move, Destination: LocalVariable overwritten, Operands: [_, var value] }
                || Mentions(value, overwritten)) continue;
            for (var n = block.Instructions.Count - 1; n >= 0; n--)
            {
                var i = block.Instructions[n];
                if (i is not { OpCode: OpCode.Move, Destination: LocalVariable r, Operands: [_, LocalVariable] } || !ReferenceEquals(r, overwritten)) continue;
                // only jumps after it: nothing can observe r before the successor writes it again
                if (block.Instructions.Skip(n + 1).Any(later => later.OpCode is not (OpCode.Nop or OpCode.Jump))) break;
                block.Instructions.RemoveAt(n);
                touched.Add(r);
                break;
            }
        }
        // (gap-battleui r4) a copy `r = y` in the null side of y's own null test (the block entered only from there, y unchanged
        // before the copy): r = null (EvCmd_OJIGI: each source's null bypass copies its null into the cast's result)
        foreach (var block in cfg.Blocks)
        {
            if (block.Predecessors is not [var guard] || guard.Successors.Count != 2 || guard.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump, Operands: [Cpp2IL.Core.Graphs.Block taken, LocalVariable flag] }) continue;
            for (var n = 0; n < block.Instructions.Count; n++)
            {
                var i = block.Instructions[n];
                if (i is not { OpCode: OpCode.Move, Operands: [LocalVariable r, LocalVariable y] } || r.Type is not { IsValueType: false } || y.Type is not { IsValueType: false }
                    || block.Instructions.Take(n).Any(e => ReferenceEquals(e.Destination, y)) || !NullSide(guard, block, taken, flag, y)) continue;
                // only a web of references: every write of r copies a reference-typed local, a null, or is a call / load of a
                // reference (SealIconButon.SetSealIcon: a bool flag sharing the register with a null-checked object is no such web)
                if (cfg.Instructions.Where(w => ReferenceEquals(w.Destination, r)).Any(w => w is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: not 0 }] }
                        || w is { OpCode: OpCode.Move, Operands: [_, LocalVariable { Type: { IsValueType: true } }] }
                        || w.OpCode is not (OpCode.Move or OpCode.Call or OpCode.IsInst or OpCode.Newobj))) continue;
                i.SetOperand(1, new Immediate(0));
                touched.Add(r);
            }
        }
        var retyped = 0;
        foreach (var r in touched)
        {
            var defs = cfg.Instructions.Where(i => ReferenceEquals(i.Destination, r)).ToArray();
            if (defs.Length == 0 || r.Type is not { IsValueType: false } declared) continue;
            // null constants fit any reference type
            var sources = defs.Where(d => d is not { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 }] })
                .Select(d => d is { OpCode: OpCode.Move, Operands: [_, LocalVariable { Type: { } t }] } ? t : null).ToArray();
            if (sources.Length == 0 || sources.Any(t => t == null) || sources.Select(t => t!.FullName).Distinct().Count() != 1) continue;
            var narrow = sources[0]!;
            if (narrow.FullName == declared.FullName || !Derives(narrow, declared)) continue;
            r.Type = narrow;
            retyped++;
        }
        if (retyped > 0) { MetadataResolver.ResolveFieldOffsets(method); LocalVariables.ResolveTypesAndFields(method); }
        return touched.Count;
    }

    // `block` is the side of guard's branch taken when y is null (CheckEqual / CheckNotEqual y, 0 through Not chains, all in guard)
    private static bool NullSide(Cpp2IL.Core.Graphs.Block guard, Cpp2IL.Core.Graphs.Block block, Cpp2IL.Core.Graphs.Block taken, LocalVariable flag, LocalVariable y)
    {
        var inverted = false; var condition = flag;
        for (var hop = 0; hop < 8; hop++)
        {
            var d = guard.Instructions.LastOrDefault(i => ReferenceEquals(i.Destination, condition));
            if (d is { OpCode: OpCode.Not, Operands: [_, LocalVariable inner] }) { inverted = !inverted; condition = inner; continue; }
            if (d is not { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, LocalVariable tested, Immediate { Value: 0 }] } || !ReferenceEquals(tested, y)) return false;
            var at = guard.Instructions.IndexOf(d);
            if (guard.Instructions.Skip(at + 1).Any(i => ReferenceEquals(i.Destination, y))) return false;
            var jumpsOnNull = (d.OpCode == OpCode.CheckEqual) != inverted;
            var nullSide = jumpsOnNull ? taken : guard.Successors.First(b => !ReferenceEquals(b, taken));
            return ReferenceEquals(nullSide, block) && !ReferenceEquals(guard.Successors[0], guard.Successors[1]);
        }
        return false;
    }

    private static bool Derives(TypeAnalysisContext type, TypeAnalysisContext ancestor)
    {
        for (var t = type.BaseType; t != null; t = t.BaseType)
            if (t.FullName == ancestor.FullName) return true;
        return false;
    }

    private static bool Mentions(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        MemoryOperand m => m.Base is LocalVariable b && ReferenceEquals(b, local) || m.Index is LocalVariable x && ReferenceEquals(x, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent is { } p && Mentions(p, local),
        AddressOf a => Mentions(a.Target, local),
        ArrayAccess aa => ReferenceEquals(aa.Array, local) || Mentions(aa.Index, local),
        _ => false,
    };
}
