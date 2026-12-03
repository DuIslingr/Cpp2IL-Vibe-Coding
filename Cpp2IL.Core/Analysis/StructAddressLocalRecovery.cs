using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// (BDSP gap-rejects r10) A register holding the ADDRESS of one of several struct locals of the same type, chosen by path: the
/// join of two `out hit` buffers (FieldConnector.PlayerGroundPlacement: x0 = &amp;hit on one path, &amp;hit2 on the other, then
/// hit.point through that x0). One definition gets copy-propagated into its use; with two the register stays a local, and the
/// struct receiver typed it as the struct itself - `ldloca hit; stloc V` (verify "stores M into a V local") and a later
/// `ldloca V` read a stale copy. When every definition of such a local is the address of a local of exactly its type (or a copy of
/// another such local), and every use is the receiver of that struct's instance method, a ref/in argument of it, or a copy into
/// another such local, the local is a managed pointer `ref T`: the same storage, the same reads - no copy, so no proof that the
/// addressed locals stay unchanged is needed.
/// </summary>
public static class StructAddressLocalRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var parameters = new HashSet<LocalVariable>(method.ParameterLocals);
        var defs = new Dictionary<LocalVariable, List<Instruction>>();
        foreach (var instruction in graph.Instructions)
            if (instruction.Destination is LocalVariable destination)
            {
                if (!defs.TryGetValue(destination, out var list)) defs[destination] = list = [];
                list.Add(instruction);
            }
        var candidates = new HashSet<LocalVariable>();
        foreach (var (local, list) in defs)
        {
            if (local.Type is not { IsValueType: true, IsEnumType: false } type || TypeSizes.IsScalarValueType(type)
                || type.HasAnyGenericParameters() || local.IsThis || local.IsMethodInfo || parameters.Contains(local)) continue;
            if (list.All(d => d is { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: LocalVariable { Type: { } addressed } target }] }
                    && !ReferenceEquals(target, local) && TrivialConstructorRecovery.SameType(addressed, type)
                || d is { OpCode: OpCode.Move, Operands: [_, LocalVariable { Type: { } copied }] } && TrivialConstructorRecovery.SameType(copied, type)))
                candidates.Add(local);
        }
        // fixpoint: copies only from candidates, uses only as receivers / ref arguments / copies into candidates, and an address
        // definition reached through the copies (a pure copy cycle of struct values is no pointer)
        bool changed;
        do
        {
            changed = false;
            var rooted = new HashSet<LocalVariable>(candidates.Where(l => defs[l].Any(d => d.Operands[1] is AddressOf)));
            bool grew;
            do
            {
                grew = false;
                foreach (var local in candidates)
                    if (!rooted.Contains(local) && defs[local].Any(d => d.Operands[1] is LocalVariable source && rooted.Contains(source)))
                        grew |= rooted.Add(local);
            } while (grew);
            foreach (var local in candidates.Where(l => !rooted.Contains(l)).ToList()) { candidates.Remove(local); changed = true; }
            foreach (var local in candidates.ToList())
            {
                var type = local.Type!;
                if (!candidates.Contains(local)) continue;
                var ok = defs[local].All(d => d.Operands[1] is AddressOf || d.Operands[1] is LocalVariable source && candidates.Contains(source));
                if (ok)
                    foreach (var use in graph.Instructions)
                    {
                        for (var slot = 0; slot < use.Operands.Count && ok; slot++)
                        {
                            var operand = use.Operands[slot];
                            if (slot == 0 && ReferenceEquals(use.Destination, operand)) continue; // the destination (its own defs)
                            if (!ReferenceEquals(operand, local)) { if (Mentions(operand, local)) ok = false; continue; }
                            if (use is { OpCode: OpCode.Move } && slot == 1 && use.Destination is LocalVariable into && candidates.Contains(into)) continue;
                            if (use.OpCode is OpCode.Call or OpCode.CallVoid && use.Operands[0] is MethodAnalysisContext callee && use.ConstrainedType == null)
                            {
                                var first = use.OpCode == OpCode.Call ? 2 : 1;
                                if (!callee.IsStatic && slot == first && callee.DeclaringType is { } declaring
                                    && TrivialConstructorRecovery.SameType(declaring, type)) continue;
                                var ordinal = slot - first - (callee.IsStatic ? 0 : 1);
                                if (ordinal >= 0 && ordinal < callee.Parameters.Count
                                    && callee.Parameters[ordinal].ParameterType is ByRefTypeAnalysisContext { ElementType: { } pt }
                                    && TrivialConstructorRecovery.SameType(pt, type)) continue;
                            }
                            ok = false;
                        }
                        if (!ok) break;
                    }
                if (ok) continue;
                candidates.Remove(local);
                changed = true;
            }
        } while (changed);
        foreach (var local in candidates)
            local.Type = new ByRefTypeAnalysisContext(local.Type!);
        return candidates.Count;
    }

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
