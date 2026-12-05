using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (gap-verify r8) An untyped local (emitted as object) whose every definition is a read of one reference-typed field, a copy of a
// local of that type (or of another such untyped local), or the constant 0 - a null on the edge where the compiler knew it - holds
// that reference type: DebugMenuCell.OnSelect `item.updateInformation != null`, whose register is 0 on the path where item was
// null and the delegate otherwise ("stores I4 into a O local"). Only when no use treats it as anything but a reference value
// (arithmetic, a memory base, an address): those stay untyped. Typed together to a fixpoint (a copy chain v2 = v1).
public static class LateReferenceWebTyping
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var instructions = graph.Instructions.ToList();
        var defs = new Dictionary<LocalVariable, List<Instruction>>();
        foreach (var i in instructions)
            if (i.Destination is LocalVariable d && d.Type == null)
            {
                if (!defs.TryGetValue(d, out var list)) defs[d] = list = [];
                list.Add(i);
            }
        if (defs.Count == 0) return 0;
        var count = 0;
        for (var round = 0; round < 6; round++)
        {
            var grew = false;
            foreach (var (local, writes) in defs)
            {
                if (local.Type != null || local.ParameterIndex >= 0 || local.IsThis || local.IsReturnBuffer || method.ParameterLocals.Contains(local)) continue;
                TypeAnalysisContext? agreed = null;
                var ok = true;
                foreach (var write in writes)
                {
                    TypeAnalysisContext? type = null;
                    switch (write)
                    {
                        case { OpCode: OpCode.Move, NativeWriteSize: 0, Operands: [_, Immediate { Value: 0 }] }:
                            continue;
                        case { OpCode: OpCode.Move, NativeWriteSize: 0, NativeReadSize: 0 or 8, Operands: [_, FieldReference { Field.FieldType: { IsValueType: false } ft }] }:
                            type = ft; break;
                        case { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0, Operands: [_, LocalVariable source] } when !ReferenceEquals(source, local):
                            if (source.Type == null && defs.ContainsKey(source)) continue;   // the other web member, typed later
                            type = source.Type; break;
                    }
                    if (type is not { IsValueType: false } || type is PointerTypeAnalysisContext or ByRefTypeAnalysisContext or GenericParameterTypeAnalysisContext
                        || type.FullName == "System.Object") { ok = false; break; }
                    if (agreed == null) agreed = type;
                    else if (!ReferenceEquals(agreed, type) && agreed.FullName != type.FullName) { ok = false; break; }
                }
                if (!ok || agreed == null || !ReferenceUsesOnly(instructions, local)) continue;
                local.Type = agreed;
                grew = true;
                count++;
            }
            if (!grew) break;
        }
        return count;
    }

    // every read is a plain operand of a copy, a call argument / receiver, a return or a zero compare
    private static bool ReferenceUsesOnly(List<Instruction> instructions, LocalVariable local)
    {
        foreach (var i in instructions)
            for (var n = 0; n < i.Operands.Count; n++)
            {
                var operand = i.Operands[n];
                if (n == (i.OpCode == OpCode.Call ? 1 : 0) && ReferenceEquals(operand, i.Destination) && operand is LocalVariable) continue;
                if (operand is LocalVariable plain)
                {
                    if (!ReferenceEquals(plain, local)) continue;
                    if (i.OpCode is OpCode.Move or OpCode.Call or OpCode.CallVoid or OpCode.Return) continue;
                    if (i is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var a, var b] } && (a is Immediate { Value: 0 } || b is Immediate { Value: 0 })) continue;
                    return false;
                }
                if (Mentions(operand, local)) return false;
            }
        return true;
    }

    private static bool Mentions(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        MemoryOperand m => m.Base != null && Mentions(m.Base, local) || m.Index != null && Mentions(m.Index, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Mentions(f.Parent, local),
        AddressOf a => Mentions(a.Target, local),
        ArrayAccess a => a.Array is LocalVariable arr && ReferenceEquals(arr, local) || Mentions(a.Index, local),
        ArrayLength a => a.Array is LocalVariable len && ReferenceEquals(len, local),
        _ => false
    };
}
