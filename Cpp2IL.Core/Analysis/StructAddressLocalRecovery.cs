using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// A register holding the ADDRESS of one of several struct locals of the same type, chosen by path, is a managed pointer `ref T`:
/// the same storage, the same reads - no copy, so no proof that the addressed locals stay unchanged is needed.
/// (gap-rejects r10) the join of two `out hit` buffers (FieldConnector.PlayerGroundPlacement: x0 = &amp;hit on one path, &amp;hit2
/// on the other, then hit.point through that x0): the struct receiver typed the local as the struct itself - `ldloca hit; stloc V`
/// (verify "stores M into a V local") and a later `ldloca V` read a stale copy. Run late (<see cref="Run"/>).
/// (gap-typetail r5) `p = cond ? &amp;a : &amp;b` read only as [p + k] (StatueVibration.UpdateState copies the NpadState it filled
/// in one of two locals): untyped inside the type fixpoint; typed T&amp; there, its accesses resolve as fields (<see cref="RunEarly"/>).
/// One pass, two entry points. A candidate web (locals linked by copies / phis) qualifies when every definition is the address of
/// a local of exactly T or a copy / phi of web members, and every use is a memory operand based on it (in a Move), the receiver
/// of T's instance method, a ref T argument, or a copy / phi into the web. An untyped web must reach two or more distinct locals
/// (a pointer that CHOOSES; one address alone is left to the passes that fold p-&gt;f back into a.f); a web already typed T
/// (wrong: it holds an address) needs one.
/// </summary>
public static class StructAddressLocalRecovery
{
    /// <summary>Late: locals typed T that hold addresses (and untyped ones beside them).</summary>
    public static int Run(MethodAnalysisContext method) => Recover(method);

    /// <summary>Inside the type fixpoint (SSA, phis): untyped locals choosing between frame structs.</summary>
    public static int RunEarly(MethodAnalysisContext method) => Recover(method);

    private static int Recover(MethodAnalysisContext method)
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
        static bool Aggregate(TypeAnalysisContext? t) => t is { IsValueType: true, IsEnumType: false } && !TypeSizes.IsScalarValueType(t)
            && !t.HasAnyGenericParameters() && t is not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext);
        static IEnumerable<IOperand> Sources(Instruction d) => d.OpCode is OpCode.Phi or OpCode.Move ? d.Operands.Skip(1) : [];
        bool Eligible(LocalVariable l) => !(l.IsThis || l.IsMethodInfo || l.IsReturnBuffer || parameters.Contains(l));
        // T per candidate: the type of a local whose address it is given (its own type must then be unknown or that T), then
        // through copies / phis of candidates
        var kind = new Dictionary<LocalVariable, TypeAnalysisContext>();
        foreach (var (local, list) in defs)
        {
            if (!Eligible(local)) continue;
            var addressed = list.Select(d => d is { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: LocalVariable { Type: var t } target }] }
                && !ReferenceEquals(target, local) && Aggregate(t) ? t : null).FirstOrDefault(t => t != null);
            if (addressed == null) continue;
            if (local.Type == null || Aggregate(local.Type) && TrivialConstructorRecovery.SameType(addressed, local.Type)) kind[local] = addressed;
        }
        if (kind.Count == 0) return 0;
        for (var grew = true; grew;)
        {
            grew = false;
            foreach (var (local, list) in defs)
            {
                if (kind.ContainsKey(local) || !Eligible(local)) continue;
                if (list.SelectMany(Sources).OfType<LocalVariable>().FirstOrDefault(kind.ContainsKey) is not { } seed) continue;
                var t = kind[seed];
                if (local.Type == null || TrivialConstructorRecovery.SameType(local.Type, t)) { kind[local] = t; grew = true; }
            }
        }
        // prune to a consistent set
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var local in kind.Keys.ToList())
            {
                var t = kind[local];
                bool Member(IOperand o) => o is LocalVariable l && kind.TryGetValue(l, out var lt) && TrivialConstructorRecovery.SameType(lt, t);
                bool DefOk(Instruction d) => d switch
                {
                    { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: LocalVariable { Type: { } at } target }] }
                        => !ReferenceEquals(target, local) && TrivialConstructorRecovery.SameType(at, t),
                    { OpCode: OpCode.Move or OpCode.Phi } => d.Operands.Count > 1 && Sources(d).All(Member),
                    _ => false,
                };
                bool UseOk(Instruction use)
                {
                    for (var slot = 0; slot < use.Operands.Count; slot++)
                    {
                        var operand = use.Operands[slot];
                        if (slot == 0 && ReferenceEquals(use.Destination, operand)) continue;   // its own definitions
                        if (operand is MemoryOperand { Base: LocalVariable b, Index: null } && ReferenceEquals(b, local)
                            && use.OpCode == OpCode.Move && use.Operands.Count == 2) continue;  // [p + k]
                        if (!ReferenceEquals(operand, local)) { if (Mentions(operand, local)) return false; continue; }
                        if (use.OpCode is OpCode.Move or OpCode.Phi && slot >= 1 && use.Destination is LocalVariable into && Member(into)) continue;
                        if (use.OpCode is OpCode.Call or OpCode.CallVoid && use.Operands[0] is MethodAnalysisContext callee && use.ConstrainedType == null)
                        {
                            var first = use.OpCode == OpCode.Call ? 2 : 1;
                            if (!callee.IsStatic && slot == first && callee.DeclaringType is { } declaring
                                && TrivialConstructorRecovery.SameType(declaring, t)) continue;
                            var ordinal = slot - first - (callee.IsStatic ? 0 : 1);
                            if (ordinal >= 0 && ordinal < callee.Parameters.Count
                                && callee.Parameters[ordinal].ParameterType is ByRefTypeAnalysisContext { ElementType: { } pt }
                                && TrivialConstructorRecovery.SameType(pt, t)) continue;
                        }
                        return false;
                    }
                    return true;
                }
                if (defs[local].All(DefOk) && graph.Instructions.Where(i => i.Operands.Any(o => Mentions(o, local))).All(UseOk)) continue;
                kind.Remove(local);
                changed = true;
            }
        }
        // webs and the distinct locals they address
        var parent = kind.Keys.ToDictionary(k => k, k => k);
        LocalVariable Find(LocalVariable x) { while (!ReferenceEquals(parent[x], x)) x = parent[x] = parent[parent[x]]; return x; }
        var targets = new Dictionary<LocalVariable, HashSet<LocalVariable>>();
        foreach (var local in kind.Keys)
            foreach (var d in defs[local])
            {
                if (d.Operands.Count > 1 && d.Operands[1] is AddressOf { Target: LocalVariable addressed })
                { if (!targets.TryGetValue(local, out var set)) targets[local] = set = []; set.Add(addressed); }
                foreach (var from in Sources(d).OfType<LocalVariable>().Where(kind.ContainsKey))
                    parent[Find(from)] = Find(local);
            }
        var perWeb = new Dictionary<LocalVariable, HashSet<LocalVariable>>();
        var typedWeb = new HashSet<LocalVariable>();
        foreach (var local in kind.Keys)
        {
            var root = Find(local);
            if (!perWeb.TryGetValue(root, out var all)) perWeb[root] = all = [];
            if (targets.TryGetValue(local, out var set)) all.UnionWith(set);
            if (local.Type != null) typedWeb.Add(root);
        }
        var count = 0;
        foreach (var (local, t) in kind)
        {
            var root = Find(local);
            if (perWeb[root].Count < (typedWeb.Contains(root) ? 1 : 2)) continue;
            local.Type = new ByRefTypeAnalysisContext(t);
            count++;
        }
        return count;
    }

    private static bool Mentions(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        MemoryOperand m => m.Base != null && Mentions(m.Base, local) || m.Index != null && Mentions(m.Index, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Mentions(f.Parent, local),
        AddressOf a => Mentions(a.Target, local),
        ArrayAccess aa => Mentions(aa.Array, local) || Mentions(aa.Index, local),
        ArrayLength al => ReferenceEquals(al.Array, local),
        _ => false,
    };
}
