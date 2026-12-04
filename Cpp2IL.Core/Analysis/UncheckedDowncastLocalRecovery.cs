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
        count += Substitute(method, graph, definitions);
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

    // (gap-memory r20) a class-tested local whose declared class T is narrower than what its definitions supply (an Object[] element
    // stored into a GameObject local, then `isinst GameObject` on it - FieldConnector.<SetupOperation>d__19 and 20 spliced bodies
    // in bd203: the JIT may trust T and fold the test): the local takes back the widest source type W, and every use that needs T
    // reads the isinst result instead - each such use must lie where the test's success edge dominates it (the result is that
    // same object as T there), with no other definition of the local in that region. Anything else: unchanged.
    private static int Substitute(MethodAnalysisContext method, ISILControlFlowGraph graph, Dictionary<LocalVariable, List<Instruction>> definitions)
    {
        var count = 0;
        DominatorInfo? dominance = null;
        var homes = new Dictionary<Instruction, Block>();
        foreach (var block in graph.Blocks) foreach (var i in block.Instructions) homes[i] = block;
        static bool Copy(Instruction i) => i is { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [LocalVariable, LocalVariable] };
        bool Candidate(LocalVariable l) => l.Type is { IsValueType: false } t && !method.ParameterLocals.Contains(l) && !l.IsThis
            && !t.IsInterface && !t.HasAnyGenericParameters() && t is not (SzArrayTypeAnalysisContext or PointerTypeAnalysisContext
                or ByRefTypeAnalysisContext or RuntimeClassTypeAnalysisContext or GenericParameterTypeAnalysisContext);
        // (gap-memory r21) a copy `X = L` where an isinst on L has succeeded (its success edge dominates the copy, L not redefined
        // there) and L holds a value wider than its declared class: X gets the test's result - the same object, as the tested
        // class (SceneBrowser.IsFinishedPrepareForSceneSwitching: `callback as PrepareForSceneSwitching` built as a select of the
        // Delegate[] element). L and X then stop being one web, and L alone can take its wide type back.
        foreach (var test in graph.Instructions.Where(i => i is { OpCode: OpCode.IsInst, Operands: [LocalVariable, TypeAnalysisContext, LocalVariable] }).ToList())
        {
            var tested = (LocalVariable)test.Operands[2]; var result = (LocalVariable)test.Operands[0]; var target = (TypeAnalysisContext)test.Operands[1];
            if (!Candidate(tested) || !homes.TryGetValue(test, out var testBlock)
                || !(definitions.GetValueOrDefault(tested) ?? []).Any(d => WideSource(d) is { IsValueType: false } w && !w.HasAnyGenericParameters() && Wider(tested.Type!, w))
                || SuccessEdge(testBlock, result) is not { Predecessors.Count: 1 } success) continue;
            dominance ??= new DominatorInfo(graph);
            if ((definitions.GetValueOrDefault(tested) ?? []).Any(d => homes.TryGetValue(d, out var db) && dominance.Dominates(success, db))) continue;
            foreach (var copy in graph.Instructions.Where(Copy).ToList())
                if (ReferenceEquals(copy.Operands[1], tested) && copy.Operands[0] is LocalVariable to && !ReferenceEquals(to, tested)
                    && to.Type is { } toType && (SameOrDerives(target, toType) || ImplementsOrSame(target, toType))
                    && homes.TryGetValue(copy, out var copyBlock) && dominance.Dominates(success, copyBlock))
                    copy.SetOperand(1, result);
        }

        var done = new HashSet<LocalVariable>();
        foreach (var start in definitions.Keys.ToList())
        {
            if (done.Contains(start) || !Candidate(start)) continue;
            var narrow = start.Type!;
            // the web: locals of the same declared class joined by plain copies
            var web = new HashSet<LocalVariable> { start }; var work = new Stack<LocalVariable>(); work.Push(start);
            while (work.TryPop(out var member))
            {
                foreach (var i in graph.Instructions.Where(Copy))
                {
                    var to = (LocalVariable)i.Operands[0]; var from = (LocalVariable)i.Operands[1];
                    var other = ReferenceEquals(to, member) ? from : ReferenceEquals(from, member) ? to : null;
                    if (other == null || web.Contains(other) || !Candidate(other) || !TrivialConstructorRecovery.SameType(other.Type!, narrow)) continue;
                    web.Add(other); work.Push(other);
                }
            }
            foreach (var m in web) done.Add(m);
            var defs = web.SelectMany(m => definitions.GetValueOrDefault(m) ?? []).Where(d => !(Copy(d) && web.Contains((LocalVariable)d.Operands[1]))).ToList();
            var nonNull = defs.Where(d => !(d is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 }] })).Select(WideSource).ToList();
            if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_DOWNCAST") is { } filter && method.FullName.Contains(filter))
                System.Console.Error.WriteLine($"downcast web {string.Join(",", web)} narrow {narrow.FullName} defs [{string.Join(" | ", defs)}] sources [{string.Join(",", nonNull.Select(t => t?.FullName ?? "?"))}]");
            if (nonNull.Count == 0 || nonNull.Any(t => t == null || t.IsValueType || t.HasAnyGenericParameters())) continue;
            if (!nonNull.Any(t => Wider(narrow, t!))) continue;
            var wide = nonNull.FirstOrDefault(w => nonNull.All(o => SameOrDerives(o!, w!) || ImplementsOrSame(o!, w!)));
            if (wide == null) continue;
            var tests = graph.Instructions.Where(i => i is { OpCode: OpCode.IsInst or OpCode.CastClass, Operands: [LocalVariable, TypeAnalysisContext target, LocalVariable tested] }
                && web.Contains(tested) && (SameOrDerives(narrow, target) || ImplementsOrSame(narrow, target) || SameOrDerives(target, wide!) || ImplementsOrSame(target, wide!))).ToList();
            if (tests.Count == 0) continue;
            dominance ??= new DominatorInfo(graph);
            var plan = new List<(Instruction Use, LocalVariable Local, LocalVariable Result)>();
            var ok = true;
            foreach (var member in web)
            foreach (var use in Uses(graph, member))
            {
                if (Neutral(use, member) || Copy(use) && web.Contains((LocalVariable)use.Operands[0]) && ReferenceEquals(use.Operands[1], member)) continue;
                // a definition naming the local only as its destination (a call's result operand) does not read it
                if (ReferenceEquals(use.Destination, member) && use.Operands.Count(o => Mentions(o, member)) == 1) continue;
                // (gap-memory r21) a use that needs only a class W already is (a base class's field, a method declared on a base
                // class or interface of W, a parameter W fits) reads the local as it is (DanceSection.OnLeaveOtherPlayer's
                // player.PlayerType read before the class tests)
                var need = Need(method, use, member);
                if (need != null && Satisfies(wide, need)) continue;
                need ??= narrow;
                if (!homes.TryGetValue(use, out var useBlock)) { ok = false; break; }
                LocalVariable? chosen = null;
                foreach (var test in tests)
                {
                    // the test's class must be what the use needs (a SealPreviewViewSystem method on the `is SealPreviewViewSystem` result)
                    if (!Satisfies((TypeAnalysisContext)test.Operands[1], need)) continue;
                    if (!homes.TryGetValue(test, out var testBlock)) continue;
                    // castclass: everything after it in its block and what that block dominates (a failed cast throws)
                    if (test.OpCode == OpCode.CastClass)
                    {
                        var after = ReferenceEquals(testBlock, useBlock) ? testBlock.Instructions.IndexOf(test) < testBlock.Instructions.IndexOf(use)
                            : dominance.Dominates(testBlock, useBlock);
                        if (!after || !ReferenceEquals(test.Operands[2], member)
                            || (definitions.GetValueOrDefault(member) ?? []).Any(d => homes.TryGetValue(d, out var cdb) && !ReferenceEquals(d, test)
                                && (ReferenceEquals(cdb, testBlock) ? testBlock.Instructions.IndexOf(test) < testBlock.Instructions.IndexOf(d) : dominance.Dominates(testBlock, cdb)))) continue;
                        chosen = (LocalVariable)test.Operands[0];
                        break;
                    }
                    if (SuccessEdge(testBlock, (LocalVariable)test.Operands[0]) is not { } success
                        || success.Predecessors.Count != 1 || !dominance.Dominates(success, useBlock)) continue;
                    // the tested local is the used one's value there: the same local, defined nowhere the success edge leads
                    if (!ReferenceEquals(test.Operands[2], member)
                        || (definitions.GetValueOrDefault(member) ?? []).Any(d => homes.TryGetValue(d, out var db) && dominance.Dominates(success, db))) continue;
                    chosen = (LocalVariable)test.Operands[0];
                    break;
                }
                if (chosen == null) { ok = false; break; }
                plan.Add((use, member, chosen));
            }
            if (!ok) continue;
            foreach (var m in web) m.Type = wide;
            foreach (var (use, member, result) in plan)
                for (var n = 0; n < use.Operands.Count; n++)
                    if (!ReferenceEquals(use.Operands[n], use.Destination) && Mentions(use.Operands[n], member)) use.SetOperand(n, Replace(use.Operands[n], member, result));
            count++;
        }
        return count;
    }

    // the class a use needs its operand `local` to be, when the use names it exactly once in a place whose type is known: the
    // object of a field access, the receiver or an argument of a direct call, the value returned; null otherwise
    private static TypeAnalysisContext? Need(MethodAnalysisContext method, Instruction use, LocalVariable local)
    {
        var places = use.Operands.Select((o, k) => (o, k)).Where(p => Mentions(p.o, local)).ToList();
        if (places.Count != 1) return null;
        var (operand, index) = places[0];
        switch (operand)
        {
            case FieldReference { Parent: null } f when ReferenceEquals(f.Local, local) && f.Field.DeclaringType is { IsValueType: false } declaring:
                return use.OpCode == OpCode.Move ? declaring : null;
            case LocalVariable when use is { OpCode: OpCode.Call or OpCode.CallVoid, Operands: [MethodAnalysisContext callee, ..] }:
            {
                var ordinal = index - (use.OpCode == OpCode.CallVoid ? 1 : 2);
                if (ordinal < 0) return null;
                if (!callee.IsStatic && ordinal == 0) return callee.DeclaringType is { IsValueType: false } d ? d : null;
                var parameter = ordinal - (callee.IsStatic ? 0 : 1);
                return parameter < callee.Parameters.Count && callee.Parameters[parameter].ParameterType is { IsValueType: false } p
                    && p is not (ByRefTypeAnalysisContext or PointerTypeAnalysisContext or GenericParameterTypeAnalysisContext) && !p.HasAnyGenericParameters() ? p : null;
            }
            case LocalVariable when use is { OpCode: OpCode.Return } && method.ReturnType is { IsValueType: false } returned && !returned.HasAnyGenericParameters():
                return returned;
            default:
                return null;
        }
    }

    // a value of class `type` can stand where `need` is wanted
    private static bool Satisfies(TypeAnalysisContext type, TypeAnalysisContext need)
        => need.FullName == "System.Object" || SameOrDerives(type, need) || ImplementsOrSame(type, need);

    // the successor taken when the isinst result is non-null: the block's last branch on (result == 0) / (result != 0), through Nots
    private static Block? SuccessEdge(Block block, LocalVariable result)
    {
        if (block.Successors.Count != 2 || block.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump, Operands: [Block target, LocalVariable flag] }) return null;
        var inverted = false; var current = flag;
        for (var hop = 0; hop < 6; hop++)
        {
            var d = block.Instructions.LastOrDefault(i => ReferenceEquals(i.Destination, current));
            if (d is { OpCode: OpCode.Not, Operands: [_, LocalVariable inner] }) { inverted = !inverted; current = inner; continue; }
            if (d is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, LocalVariable tested, Immediate { Value: 0 }] } && ReferenceEquals(tested, result))
            {
                // jump taken when (result == 0) != inverted for CheckEqual
                var jumpOnNull = (d.OpCode == OpCode.CheckEqual) != inverted;
                return jumpOnNull ? block.Successors.First(b => !ReferenceEquals(b, target)) : target;
            }
            return null;
        }
        return null;
    }

    private static IOperand Replace(IOperand operand, LocalVariable from, LocalVariable to) => operand switch
    {
        LocalVariable l when ReferenceEquals(l, from) => to,
        MemoryOperand m => new MemoryOperand(m.Base == null ? null : Replace(m.Base, from, to), m.Index == null ? null : Replace(m.Index, from, to), m.Addend, m.Scale),
        FieldReference f => new FieldReference(f.Field, ReferenceEquals(f.Local, from) ? to : f.Local, f.Offset) { Parent = f.Parent == null ? null : (FieldReference)Replace(f.Parent, from, to) },
        ArrayAccess a => new ArrayAccess(ReferenceEquals(a.Array, from) ? to : a.Array, Replace(a.Index, from, to)),
        ArrayLength length => new ArrayLength(ReferenceEquals(length.Array, from) ? to : length.Array),
        AddressOf a => new AddressOf(Replace(a.Target, from, to)),
        _ => operand,
    };

    // T is strictly narrower than S: derives from it, or implements it when S is an interface
    private static bool Wider(TypeAnalysisContext narrow, TypeAnalysisContext source)
        => StrictlyDerives(narrow, source) || source.IsInterface && Implements(narrow, source);

    private static bool ImplementsOrSame(TypeAnalysisContext type, TypeAnalysisContext other)
        => TrivialConstructorRecovery.SameType(type, other) || other.IsInterface && Implements(type, other);

    private static bool Implements(TypeAnalysisContext type, TypeAnalysisContext iface)
    {
        var seen = new HashSet<TypeAnalysisContext>();
        for (var current = type; current != null && seen.Add(current) && seen.Count <= 64; current = current.BaseType)
            if (current.InterfaceContexts.Any(i => TrivialConstructorRecovery.SameType(i, iface) || i.FullName == iface.FullName)) return true;
        return false;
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

    // (gap-memory r20) the sources the 12-02 rule missed: a call's result (its target is operand 0), an array element (ldelem
    // of the array's element type), a field / call of an INTERFACE type
    private static TypeAnalysisContext? WideSource(Instruction definition) => definition switch
    {
        { OpCode: OpCode.Call, Operands: [MethodAnalysisContext { ReturnType: { } returned }, ..] } => returned,
        { OpCode: OpCode.Move, Operands: [_, ArrayAccess { Array.Type: SzArrayTypeAnalysisContext { ElementType: { } element } }] } => element,
        _ => Source(definition),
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
