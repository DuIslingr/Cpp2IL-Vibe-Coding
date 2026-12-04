using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (gap-misc, diagnostics only) CPP2IL_TRACE_UNDEF=1: every local the method reads that nothing ever defines (no instruction
// writes it, no address of it is taken, not a parameter) - what graft's diffscan reports as "unassigned:<local>".
public static class UndefinedReadTrace
{
    public static void Run(MethodAnalysisContext method, string stage)
    {
        if (Environment.GetEnvironmentVariable("CPP2IL_TRACE_UNDEF") != "1" || method.ControlFlowGraph is not { } graph) return;
        var defined = new HashSet<LocalVariable>(ReferenceEqualityComparer.Instance);
        foreach (var i in graph.Instructions)
        {
            if (i.Destination is LocalVariable d) defined.Add(d);
            foreach (var o in i.Operands) Addressed(o, defined);
        }
        foreach (var p in method.ParameterLocals) defined.Add(p);
        var reported = new HashSet<LocalVariable>(ReferenceEqualityComparer.Instance);
        foreach (var i in graph.Instructions)
            for (var k = 0; k < i.Operands.Count; k++)
            {
                if (k == 0 && i.Destination != null && i.Operands[0] is LocalVariable) continue;
                foreach (var l in Reads(i.Operands[k]))
                    if (!defined.Contains(l) && !l.IsThis && !l.IsMethodInfo && reported.Add(l))
                        Console.Error.WriteLine($"UNDEF\t{stage}\t{method.UnderlyingPointer:X}\t{method.FullName}\t{l}\t{(i.NativeAddress != 0 ? i.NativeAddress.ToString("X") : "-")}\t{i}");
            }
    }

    private static void Addressed(IOperand operand, HashSet<LocalVariable> defined)
    {
        if (operand is AddressOf { Target: LocalVariable a }) defined.Add(a);
        else if (operand is AddressOf { Target: FieldReference { Local: { } f } }) defined.Add(f);
    }

    private static IEnumerable<LocalVariable> Reads(IOperand operand)
    {
        switch (operand)
        {
            case LocalVariable l: yield return l; break;
            case MemoryOperand m:
                if (m.Base is LocalVariable b) yield return b;
                if (m.Index is LocalVariable x) yield return x;
                break;
            case FieldReference { Local: { } f }: yield return f; break;
        }
    }
}
