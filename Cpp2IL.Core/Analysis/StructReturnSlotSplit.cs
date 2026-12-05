using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (BDSP 2026-12-02) clang reuses one frame slot as the hidden return buffer (x8) of several calls returning different structs:
// `foreach (var g in groups) foreach (var c in g.commands)` - List<Group>.GetEnumerator and List<Command>.GetEnumerator both
// write [x29, #-0xb0], each copy then taken into its own enumerator slot. The slot's address is taken by the calls, so it
// stays one local through SSA, and that local cannot have both struct types (verify: stores V:List<Command>.Enumerator into a
// V:List<Group>.Enumerator local). Split such a local into its webs: definitions reaching a common use stay together (reaching
// definitions over the CFG), every web gets its own local - exactly the slot's values, one type each.
public static class StructReturnSlotSplit
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var all = graph.Instructions.ToList();
        // (BDSP fork) a value-type constructor called on the whole slot (`new Vector3(..)` built in place) writes the slot like a
        // definition: its receiver is the destination
        static int CtorReceiver(Instruction i) => i.IsCall && i.Operands.Count > 0
            && i.Operands[0] is MethodAnalysisContext { Name: ".ctor", IsStatic: false, DeclaringType: { IsValueType: true } }
            ? (i.OpCode == OpCode.CallVoid ? 1 : 2) : -1;
        static bool ConstructsWhole(Instruction i, LocalVariable local) => CtorReceiver(i) is var k and >= 0 && k < i.Operands.Count
            && i.Operands[k] is AddressOf { Target: LocalVariable target } && ReferenceEquals(target, local);
        static int DestinationIndex(Instruction i) => i.Destination == null && CtorReceiver(i) is var k and >= 0 ? k
            : i.OpCode is OpCode.Call or OpCode.IndirectCall ? 1 : 0;
        // (gap-typetail r5b) the slot's address handed to an `out` parameter: the callee writes the whole slot before anything reads
        // it (InterviewWork.Check: [sp] is TryGetValue's `out int`, later get_tvData's hidden return buffer) - a definition too
        static int OutArgument(Instruction i, LocalVariable local)
        {
            if (!i.IsCall || i.Operands.Count == 0 || i.Operands[0] is not MethodAnalysisContext target) return -1;
            var first = (i.OpCode == OpCode.Call ? 2 : 1) + (target.IsStatic ? 0 : 1);
            for (var k = first; k < i.Operands.Count; k++)
                if (i.Operands[k] is AddressOf { Target: LocalVariable passed } && ReferenceEquals(passed, local)
                    && k - first < target.Parameters.Count && target.Parameters[k - first] is { ParameterType: ByRefTypeAnalysisContext } parameter
                    && (parameter.Attributes & (System.Reflection.ParameterAttributes.In | System.Reflection.ParameterAttributes.Out)) == System.Reflection.ParameterAttributes.Out
                    && i.Operands.Where((o, j) => j != k).All(o => !Contains(o, local)))
                    return k;
            return -1;
        }
        // the operand through which an instruction writes the whole slot by address (a value constructor's receiver, an out argument)
        static int WholeIndex(Instruction i, LocalVariable local) => ConstructsWhole(i, local) ? CtorReceiver(i) : OutArgument(i, local);
        // the type a definition writes into `local`: an out argument writes its parameter's element type (unknown when generic)
        TypeAnalysisContext? DefType(Instruction i, LocalVariable local)
        {
            if (OutArgument(i, local) is var k and >= 0)
            {
                var target = (MethodAnalysisContext)i.Operands[0];
                var element = ((ByRefTypeAnalysisContext)target.Parameters[k - (i.OpCode == OpCode.Call ? 2 : 1) - (target.IsStatic ? 0 : 1)].ParameterType).ElementType;
                return element is GenericParameterTypeAnalysisContext || element.HasAnyGenericParameters() ? null : element;
            }
            return CallReturn(i);
        }
        // the type of the value a definition writes, where it is plain: a call's return, a copy of a typed local or field
        static TypeAnalysisContext? CallReturn(Instruction i) => i switch
        {
            { Operands: [MethodAnalysisContext { Name: ".ctor", IsStatic: false, DeclaringType: { IsValueType: true } } ctor, ..] } when i.IsCall => ctor.DeclaringType,
            { OpCode: OpCode.Call, Operands: [MethodAnalysisContext target, ..] } => target.ReturnType,
            // (gap-typetail) not a NARROWER read of a struct local (one float lane of a Vector3 in a V register): that is a part,
            // not a value of the struct's type
            { OpCode: OpCode.Move, Operands: [_, LocalVariable { Type: { } t }] } when !(i.NativeReadSize > 0 && t.IsValueType && !t.IsEnumType
                && !Utils.TypeSizes.IsScalarValueType(t) && i.NativeReadSize < Utils.TypeSizes.UnboxedSize(t, 8)) => t,
            { OpCode: OpCode.Move, Operands: [_, FieldReference f] } => f.Field.FieldType,
            { OpCode: OpCode.Move, Operands: [_, DefaultStructValue zero] } => zero.Type,   // (BDSP fork) the slot zeroed for a constructor
            _ => null,
        };
        static bool Struct(TypeAnalysisContext t) => t.IsValueType && !t.IsEnumType && !Utils.TypeSizes.IsScalarValueType(t);
        // (gap-calls r8) the address of the whole slot handed to a call as a by-value struct argument of more than 16 bytes: the
        // caller's copy (AAPCS64 B.4), which the callee only reads - a use of the slot's value, not an escape
        static bool ByValueCopyArgument(Instruction i, int k, LocalVariable local) => i.IsCall && i.Operands.Count > 0
            && i.Operands[0] is MethodAnalysisContext target && i.Operands[k] is AddressOf { Target: LocalVariable passed } && ReferenceEquals(passed, local)
            && (k - (i.OpCode == OpCode.Call ? 2 : 1) - (target.IsStatic ? 0 : 1)) is var ordinal && ordinal >= 0 && ordinal < target.Parameters.Count
            && target.Parameters[ordinal].ParameterType is not (ByRefTypeAnalysisContext or PointerTypeAnalysisContext)
            && NativeIndirectValueArgumentRecovery.IsIndirectAggregate(target.Parameters[ordinal].ParameterType);
        // (gap-eh r4) the slot's address as the receiver of an instance method of a struct (MoveNext / get_Current / Dispose on
        // an enumerator living in the slot): the callee works on the value in place and cannot keep a managed `this` past the
        // call - a use of the current web, never an escape into another one
        static bool ReceiverAddress(Instruction i, int k, LocalVariable local) => i.IsCall && i.Operands.Count > k
            && i.Operands[0] is MethodAnalysisContext { IsStatic: false, Name: not ".ctor", DeclaringType: { } owner } && Struct(owner)
            && k == (i.OpCode == OpCode.Call ? 2 : 1) && i.Operands[k] is AddressOf { Target: LocalVariable passed } && ReferenceEquals(passed, local);
        // (gap-eh r4) the slot's address as the value a box copies (il2cpp_value_box(klass, &slot)): a read of the current value
        static bool BoxSource(Instruction i, int k, LocalVariable local) => i.OpCode == OpCode.Box && k == i.Operands.Count - 1
            && i.Operands[k] is AddressOf { Target: LocalVariable boxed } && ReferenceEquals(boxed, local);
        // locals written with a struct of one type and something of another (the frame slot reused across lifetimes)
        var written = all.Select(i => (i, Defined: i.Destination as LocalVariable
                ?? (CtorReceiver(i) is var k and >= 0 && k < i.Operands.Count && i.Operands[k] is AddressOf { Target: LocalVariable built } ? built : null)))
            .Where(p => p.Defined != null).ToList();
        foreach (var i in all.Where(i => i.IsCall))
            foreach (var o in i.Operands)
                if (o is AddressOf { Target: LocalVariable passed } && OutArgument(i, passed) >= 0) written.Add((i, passed));
        var candidates = written
            .GroupBy(p => p.Defined!, p => p.i)
            .Where(g => g.Select(i => DefType(i, g.Key)).Where(t => t != null).Select(t => t!.FullName).Distinct().Count() > 1
                        && g.Any(i => DefType(i, g.Key) is { } t && Struct(t)))
            .Select(g => g.Key).ToList();
        var split = 0;
        var retyped = new HashSet<LocalVariable>();
        var trace = System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_SLOTSPLIT") is { } tf && method.FullName.Contains(tf);
        void T(LocalVariable l, string why) { if (trace) System.Console.Error.WriteLine($"slotsplit {method.FullName} {l.Name}: {why}"); }
        if (trace) System.Console.Error.WriteLine($"slotsplit {method.FullName} candidates {string.Join(",", candidates.Select(c => c.Name))}");
        foreach (var local in candidates)
        {
            // (gap-memory r22) raw stores into the slot's own bytes that a value-type constructor on the whole slot overwrites next, in
            // the same block before anything else touches the slot (the zero init of `new Vector3(..)` built in a frame slot a HashSet
            // enumerator also uses: BTL_SEQ_FUNC_DEF_Sound3DFollowPoke) - dead, and they would join the constructor's web with the
            // enumerator's
            foreach (var deadBlock in graph.Blocks)
                for (var at0 = 0; at0 < deadBlock.Instructions.Count; at0++)
                {
                    // (or already bound to a field of the slot's current type: `v._index = 0f`, the Vector3's z zeroed in an enumerator slot)
                    if (deadBlock.Instructions[at0] is not { OpCode: OpCode.Move, Operands: [var piece, Immediate or FloatLiteral or DoubleLiteral] } dead
                        || PieceRange(dead, local) is not var (at, pieceWidth) || pieceWidth <= 0) continue;
                    // (the other raw constant stores into the slot before the constructor are skipped: they are dead the same way)
                    bool ConstantPiece(Instruction i, LocalVariable l) => i is { OpCode: OpCode.Move, Operands: [var p, Immediate or FloatLiteral or DoubleLiteral] }
                        && PieceRange(i, l) is (_, > 0);
                    var next = deadBlock.Instructions.Skip(at0 + 1).FirstOrDefault(i => i.Operands.Any(o => Contains(o, local)) && !ConstantPiece(i, local));
                    if (next == null || !ConstructsWhole(next, local) || ((MethodAnalysisContext)next.Operands[0]).DeclaringType is not { } built
                        || built.HasAnyGenericParameters() || at + pieceWidth > Utils.TypeSizes.UnboxedSize(built, 8)) continue;
                    dead.OpCode = OpCode.Nop; dead.SetOperands(); dead.NativeWriteSize = 0;
                }
            all = graph.Instructions.ToList();
            // (BDSP fork) except as the receiver of a value-type constructor on the whole slot: `new Vector3(..)` built in the frame
            // slot a HashSet enumerator also uses (ParticleFollowPoke) - the constructor writes the whole slot, so it is a definition
            // and starts its own web; any other address (MoveNext(ref e), a field's address, a pointer kept) could reach any web, so
            // it still stops the split
            if (all.Any(i => i.Operands.Select((o, k) => (o, k)).Any(p => p.o is AddressOf a && Contains(a, local)
                    && WholeIndex(i, local) != p.k && !ByValueCopyArgument(i, p.k, local)
                    && !ReceiverAddress(i, p.k, local) && !BoxSource(i, p.k, local)))) { if (trace) T(local, "address: " + all.First(i => i.Operands.Select((o, k) => (o, k)).Any(p => p.o is AddressOf a && Contains(a, local)
                    && WholeIndex(i, local) != p.k && !ByValueCopyArgument(i, p.k, local) && !ReceiverAddress(i, p.k, local) && !BoxSource(i, p.k, local)))); continue; }
            var receiverUses = all.Where(i => i.Operands.Select((o, k) => k).Any(k => ReceiverAddress(i, k, local))).ToHashSet();
            var byValueUses = all.Where(i => i.Operands.Select((o, k) => k).Any(k => ByValueCopyArgument(i, k, local))).ToHashSet();
            var defs = all.Where(i => (i.Destination is LocalVariable d && ReferenceEquals(d, local)) || WholeIndex(i, local) >= 0).ToList();
            var defId = defs.Select((d, k) => (d, k)).ToDictionary(p => p.d, p => p.k);
            // reaching definitions of this one local
            var blocks = graph.Blocks;
            var outSets = blocks.ToDictionary(b => b, _ => new HashSet<int>());
            var inSets = blocks.ToDictionary(b => b, _ => new HashSet<int>());
            for (var changed = true; changed;)
            {
                changed = false;
                foreach (var block in blocks)
                {
                    var incoming = new HashSet<int>(block.Predecessors.SelectMany(p => outSets[p]));
                    inSets[block] = incoming;
                    var current = new HashSet<int>(incoming);
                    foreach (var i in block.Instructions)
                        if (defId.TryGetValue(i, out var id)) { current.Clear(); current.Add(id); }
                    if (!current.SetEquals(outSets[block])) { outSets[block] = current; changed = true; }
                }
            }
            // webs: definitions reaching one use together
            var parent = Enumerable.Range(0, defs.Count).ToArray();
            int Find(int x) => parent[x] == x ? x : parent[x] = Find(parent[x]);
            var uses = new List<(Instruction Instruction, HashSet<int> Reaching)>();
            var ok = true;
            foreach (var block in blocks)
            {
                var current = new HashSet<int>(inSets[block]);
                foreach (var i in block.Instructions)
                {
                    var destination = i.IsAssignment ? DestinationIndex(i) : ConstructsWhole(i, local) ? CtorReceiver(i) : -1;
                    var whole = WholeIndex(i, local);
                    if (i.Operands.Where((o, k) => k != whole && (k != destination || o is not LocalVariable and not AddressOf)).Any(o => Contains(o, local)))
                    {
                        if (current.Count == 0) { ok = false; break; }
                        uses.Add((i, new HashSet<int>(current)));
                        var first = current.First();
                        foreach (var other in current) parent[Find(other)] = Find(first);
                    }
                    if (defId.TryGetValue(i, out var id)) { current.Clear(); current.Add(id); }
                }
                if (!ok) break;
            }
            if (!ok) { T(local, "use with nothing reaching"); continue; }
            var webs = defs.Select((d, k) => (d, k)).GroupBy(p => Find(p.k)).ToList();
            if (webs.Count < 2) { T(local, "one web"); continue; }
            // one struct type per web
            if (webs.Any(w => w.Select(p => DefType(p.d, local)?.FullName).Where(t => t != null).Distinct().Count() > 1)) { T(local, "web with two types"); continue; }
            // a receiver use belongs to a web of exactly its method's struct type
            if (uses.Where(u => receiverUses.Contains(u.Instruction)).Any(u =>
                    webs.First(w => w.Any(p => Find(p.k) == Find(u.Reaching.First()))).Select(p => DefType(p.d, local)?.FullName).FirstOrDefault(t => t != null)
                        is not { } webType || ((MethodAnalysisContext)u.Instruction.Operands[0]).DeclaringType!.FullName != webType)) { T(local, "receiver of another type"); continue; }
            var replacement = new Dictionary<int, LocalVariable>();
            var n = 0;
            foreach (var web in webs)
            {
                var type = web.Select(p => DefType(p.d, local)).FirstOrDefault(t => t != null) ?? local.Type;
                var target = n++ == 0 ? local : new LocalVariable(local.Name + "_w" + n, local.Register, type);
                if (ReferenceEquals(target, local)) local.Type = type;
                foreach (var (_, k) in web) replacement[Find(k)] = target;
            }
            foreach (var def in defs)
                if (replacement[Find(defId[def])] is var target && !ReferenceEquals(target, local))
                {
                    if (WholeIndex(def, local) is var wholeAt and >= 0) def.SetOperand(wholeAt, new AddressOf(target));
                    else def.SetOperand(DestinationIndex(def), target);
                }
            foreach (var (use, reaching) in uses)
            {
                var target = replacement[Find(reaching.First())];
                if (ReferenceEquals(target, local)) continue;
                var destination = use.IsAssignment ? DestinationIndex(use) : ConstructsWhole(use, local) ? CtorReceiver(use) : -1;
                var wholeUse = WholeIndex(use, local);
                for (var k = 0; k < use.Operands.Count; k++)
                    if (!(k == destination && use.Operands[k] is LocalVariable or AddressOf) && k != wholeUse && Contains(use.Operands[k], local))
                        use.SetOperand(k, InlineClassCastRecovery.Replace(use.Operands[k], local, target));
            }
            // (gap-classmeta r8) a field of the slot resolved, before the split, against ANOTHER web's struct type: stack_-B0 is first
            // HashSet<T>.Enumerator, then a PokeVoiceParameter written by GetPokeVoiceParams' hidden buffer, and its +0x10 read
            // (SwitchName) was named Enumerator._current (Sound3DPlayPokeVoice: ldfld of an Enumerator field on a PokeVoiceParameter).
            // Every field path rooted at a web of another struct type is resolved again by its offset and width in the web's own
            // type; where that type has no such field it becomes an unresolved memory access (a marker), never a field of the other
            var webLocals = replacement.Values.Where(t => t.Type is { } wt && Struct(wt)).ToHashSet();
            foreach (var (use, _) in uses)
                for (var k = 0; k < use.Operands.Count; k++)
                    if (RebindForeignField(use.Operands[k], webLocals, method) is { } rebound) use.SetOperand(k, rebound);
            foreach (var target in replacement.Values.Distinct())
            {
                if (!method.Locals.Contains(target)) method.Locals.Add(target);
                retyped.Add(target);
            }
            // the by-value copies handed on now name a local of the parameter's type: pass the value
            foreach (var (use, _) in uses)
                if (use.IsCall && use.Operands.Any(o => o is AddressOf { Target: LocalVariable }) && (!receiverUses.Contains(use) || byValueUses.Contains(use)))
                    NativeIndirectValueArgumentRecovery.Rewrite(method, use, CheckedUnboxRecovery.SupportsBinaryAgnostic(method.AppContext));
            split++;
        }
        if (retyped.Count > 0) split += RetypeCopies(method, all, retyped, ByValueCopyArgument);
        return split;
    }

    // (gap-calls r9) a local whose only definition is a whole copy of a web that was just given its own type, and which is used
    // only as the source of whole copies or as a by-value copy argument, carried the old shared type (WaterInteraction.OnUpdate:
    // `m = web_w7 (Matrix4x4); DrawMesh(.., &m, ..)` with m still typed RenderTargetIdentifier): it takes the web's type, along
    // copy chains, and its by-value copy arguments are passed as values again
    private static int RetypeCopies(MethodAnalysisContext method, List<Instruction> all, HashSet<LocalVariable> retyped,
        System.Func<Instruction, int, LocalVariable, bool> byValueCopyArgument)
    {
        var definitions = new Dictionary<LocalVariable, List<Instruction>>();
        foreach (var i in all)
            if (i.Destination is LocalVariable d)
            {
                if (!definitions.TryGetValue(d, out var list)) definitions[d] = list = [];
                list.Add(i);
            }
        var count = 0;
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var copy in all)
            {
                if (copy is not { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0, Operands: [LocalVariable to, LocalVariable from] }
                    || !retyped.Contains(from) || retyped.Contains(to) || from.Type is not { } fromType || !Struct(fromType)
                    || to.Type is not { } toType || !Struct(toType) || TrivialConstructorRecovery.SameType(toType, fromType)
                    || !definitions.TryGetValue(to, out var defs) || defs.Count != 1 || !ReferenceEquals(defs[0], copy)
                    || to.IsThis || to.IsMethodInfo || to.IsReturnBuffer || method.ParameterLocals.Contains(to)) continue;
                var uses = all.Where(i => !ReferenceEquals(i, copy) && i.Operands.Any(o => Contains(o, to))).ToList();
                if (!uses.All(i => i.Operands.Select((o, k) => (o, k)).Where(p => Contains(p.o, to)).All(p =>
                        p.o is LocalVariable && i is { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0 } && p.k == 1
                        || byValueCopyArgument(i, p.k, to)))) continue;
                to.Type = fromType;
                retyped.Add(to);
                foreach (var use in uses.Where(u => u.IsCall))
                    NativeIndirectValueArgumentRecovery.Rewrite(method, use, CheckedUnboxRecovery.SupportsBinaryAgnostic(method.AppContext));
                changed = true;
                count++;
            }
        }
        return count;
    }

    private static bool Struct(TypeAnalysisContext t) => t.IsValueType && !t.IsEnumType && !Utils.TypeSizes.IsScalarValueType(t);

    // (gap-classmeta r8) see the split: null = unchanged
    private static IOperand? RebindForeignField(IOperand operand, HashSet<LocalVariable> webs, MethodAnalysisContext method)
    {
        switch (operand)
        {
            case AddressOf address:
                return RebindForeignField(address.Target, webs, method) is { } target ? new AddressOf(target) : null;
            case MemoryOperand memory:
            {
                var b = memory.Base == null ? null : RebindForeignField(memory.Base, webs, method);
                var x = memory.Index == null ? null : RebindForeignField(memory.Index, webs, method);
                return b == null && x == null ? null : new MemoryOperand(b ?? memory.Base, x ?? memory.Index, memory.Addend, memory.Scale);
            }
            case FieldReference leaf:
            {
                var top = leaf; long offset = 0;
                var seen = new HashSet<FieldReference>();
                for (var link = leaf; link != null && seen.Add(link); link = link.Parent) { top = link; offset += link.Offset; }
                if (top.Parent != null || !webs.Contains(top.Local) || top.Local.Type is not { } webType || top.Field.DeclaringType is not { } owner) return null;
                static TypeAnalysisContext Definition(TypeAnalysisContext t) => t is GenericInstanceTypeAnalysisContext g ? g.GenericType : t;
                if (ReferenceEquals(Definition(owner), Definition(webType))) return null;
                var leafType = leaf.Field.FieldType;
                var width = leafType.IsValueType ? Utils.TypeSizes.UnboxedSize(leafType, 8) : 8;
                if (width > 0 && NestedFieldAccess.Find(webType, top.Local, offset, (int)width, method) is { } found
                    && (found.Field.FieldType.IsValueType ? found.Field.FieldType.FullName == leafType.FullName : !leafType.IsValueType))
                    return found;
                return new MemoryOperand(top.Local, null, offset, 0);
            }
            default:
                return null;
        }
    }

    // (gap-memory r22) the bytes a raw store / a direct field store writes inside the slot local: (offset, width), or null
    private static (long Offset, long Width)? PieceRange(Instruction store, LocalVariable local) => store.Operands[0] switch
    {
        MemoryOperand { Base: LocalVariable b, Index: null, Addend: >= 0 and var a } when ReferenceEquals(b, local) && store.NativeWriteSize > 0 => (a, store.NativeWriteSize),
        FieldReference { Parent: null, Local: var l, Field: { FieldType: var t } f } when ReferenceEquals(l, local) && f.Offset >= 0
            => (f.Offset, t.IsValueType ? Utils.TypeSizes.UnboxedSize(t.IsEnumType ? t.EnumUnderlyingType ?? t : t, 8) : 8),
        _ => null,
    };

    private static bool Contains(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable candidate => ReferenceEquals(candidate, local),
        MemoryOperand memory => (memory.Base != null && Contains(memory.Base, local)) || (memory.Index != null && Contains(memory.Index, local)),
        FieldReference field => ReferenceEquals(field.Local, local) || (field.Parent != null && Contains(field.Parent, local)),
        AddressOf address => Contains(address.Target, local),
        ArrayAccess access => ReferenceEquals(access.Array, local) || Contains(access.Index, local),
        ArrayLength length => ReferenceEquals(length.Array, local),
        _ => false,
    };
}
