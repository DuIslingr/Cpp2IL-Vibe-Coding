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
        var retyped = 0;
        foreach (var r in touched)
        {
            var defs = cfg.Instructions.Where(i => ReferenceEquals(i.Destination, r)).ToArray();
            if (defs.Length == 0 || r.Type is not { IsValueType: false } declared) continue;
            var sources = defs.Select(d => d is { OpCode: OpCode.Move, Operands: [_, LocalVariable { Type: { } t }] } ? t : null).ToArray();
            if (sources.Any(t => t == null) || sources.Select(t => t!.FullName).Distinct().Count() != 1) continue;
            var narrow = sources[0]!;
            if (narrow.FullName == declared.FullName || !Derives(narrow, declared)) continue;
            r.Type = narrow;
            retyped++;
        }
        if (retyped > 0) { MetadataResolver.ResolveFieldOffsets(method); LocalVariables.ResolveTypesAndFields(method); }
        return touched.Count;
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
