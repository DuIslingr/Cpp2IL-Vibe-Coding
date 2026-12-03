using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork 2026-12-02) A local typed by a USE as a class strictly more derived than the value it is assigned: `v = this.Entity`
// (FieldObjectEntity) typed FieldPokemonEntity because the native code moved the same register into the `as FieldPokemonEntity`
// result (csel) - type propagation copies a move's destination type back into its source. CoreCLR does not verify IL: it trusts
// the local's type and folds `isinst FieldPokemonEntity` on it into a null test, so every entity became a Pokemon
// (FieldObjectMoveCode.SetEntity -> AnimationPlayer.Play NREs in every zone with NPCs, Cmd_ObjPauseAll storms in event scripts).
// A local whose only definition is such a narrowing copy (from a field, a local or a call result of a strictly less derived
// class) takes the source's type back when every use of it is type-neutral (a class test's operand, a null / reference
// comparison); otherwise, when the local is class-tested, the copy is refused.
public static class UncheckedDowncastLocalRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var definitions = new Dictionary<LocalVariable, List<Instruction>>();
        foreach (var instruction in graph.Instructions)
            if (instruction.Destination is LocalVariable defined)
            {
                if (!definitions.TryGetValue(defined, out var list)) definitions[defined] = list = [];
                list.Add(instruction);
            }

        var count = 0;
        foreach (var (local, defs) in definitions)
        {
            if (local.Type is not { IsValueType: false } narrow || method.ParameterLocals.Contains(local) || local.IsThis
                || !Plain(narrow)) continue;
            var sources = defs.Select(Source).ToList();
            var narrowing = sources.Where(s => s != null && !s.IsValueType && Plain(s) && StrictlyDerives(narrow, s)).ToList();
            if (narrowing.Count == 0) continue;

            // every definition must be a plain copy of a value of known class type, all of them no more derived than the widest
            var wide = narrowing.FirstOrDefault(s => narrowing.All(o => SameOrDerives(o, s)));
            if (defs.Count == 1 && wide != null && Uses(graph, local).All(u => Neutral(u, local)))
            {
                local.Type = wide;
                count++;
                continue;
            }

            // a class test on a value whose local claims a narrower class than it may hold is where the JIT's trust in the local
            // type changes the outcome (isinst folded to a null test); other unchecked narrowings are left as they were
            if (!Uses(graph, local).Any(u => u is { OpCode: OpCode.IsInst or OpCode.CastClass, Operands: [_, _, LocalVariable tested] }
                    && ReferenceEquals(tested, local))) continue;
            foreach (var d in defs)
            {
                var s = Source(d);
                if (s == null || s.IsValueType || !Plain(s) || !StrictlyDerives(narrow, s)) continue;
                d.OpCode = OpCode.NotImplemented;
                d.SetOperands(new StringLiteral($"Unchecked downcast: {s.FullName} value held in a {narrow.FullName} local"));
                count++;
            }
        }
        return count;
    }

    private static bool Plain(TypeAnalysisContext type) => !type.IsInterface && !type.HasAnyGenericParameters()
        && type is not (SzArrayTypeAnalysisContext or PointerTypeAnalysisContext or ByRefTypeAnalysisContext
            or RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext or RuntimeMethodInfoAnalysisContext
            or RuntimeFieldInfoAnalysisContext or GenericParameterTypeAnalysisContext);

    private static TypeAnalysisContext? Source(Instruction definition) => definition switch
    {
        { OpCode: OpCode.Move, Operands: [_, FieldReference f] } => f.Field.FieldType,
        { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, LocalVariable { Type: { } t }] } => t,
        { OpCode: OpCode.Call, Operands: [_, MethodAnalysisContext { ReturnType: { } returned }, ..] } => returned,
        _ => null,
    };

    private static IEnumerable<Instruction> Uses(ISILControlFlowGraph graph, LocalVariable local)
        => graph.Instructions.Where(i => i.Operands.Select((o, k) => (o, k)).Any(p => (p.k > 0 || i.Destination == null) && Mentions(p.o, local)));

    private static bool Mentions(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        MemoryOperand m => ReferenceEquals(m.Base, local) || ReferenceEquals(m.Index, local),
        FieldReference f => ReferenceEquals(f.Local, local),
        ArrayAccess a => ReferenceEquals(a.Array, local) || ReferenceEquals(a.Index, local),
        ArrayLength length => ReferenceEquals(length.Array, local),
        AddressOf { Target: LocalVariable t } => ReferenceEquals(t, local),
        AddressOf { Target: FieldReference f } => ReferenceEquals(f.Local, local),
        _ => false,
    };

    // uses that accept the value whatever its class: the object a class test examines, a null / reference comparison
    private static bool Neutral(Instruction use, LocalVariable local) => use switch
    {
        { OpCode: OpCode.IsInst or OpCode.CastClass, Operands: [_, _, LocalVariable tested] } => ReferenceEquals(tested, local),
        { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var a, var b] }
            => a is LocalVariable or Immediate { Value: 0 } && b is LocalVariable or Immediate { Value: 0 }
               && !(a is MemoryOperand || b is MemoryOperand),
        _ => false,
    };

    private static bool SameOrDerives(TypeAnalysisContext type, TypeAnalysisContext ancestor)
        => TrivialConstructorRecovery.SameType(type, ancestor) || type.FullName == ancestor.FullName || StrictlyDerives(type, ancestor);

    private static bool StrictlyDerives(TypeAnalysisContext type, TypeAnalysisContext ancestor)
    {
        if (TrivialConstructorRecovery.SameType(type, ancestor) || type.FullName == ancestor.FullName) return false;
        var seen = new HashSet<TypeAnalysisContext>();
        for (var current = type.BaseType; current != null && seen.Add(current) && seen.Count <= 64; current = current.BaseType)
            if (TrivialConstructorRecovery.SameType(current, ancestor) || current.FullName == ancestor.FullName) return true;
        return false;
    }
}
