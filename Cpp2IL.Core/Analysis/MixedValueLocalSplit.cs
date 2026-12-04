using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-eh verify r3) One native register carries unrelated values over a method's life - `w8 = 106` (an argument a call that
// was later resolved no longer reads) and later `x8 = desc.targets` - and out of SSA the copy coalescer and the register-named
// locals leave them in ONE local, which then holds an int and an object (verify: stores I4 into a O local / O into a I4 local,
// I8 into O, Vector3 into O). Such a local is split into its webs (definitions reaching a common use stay together: reaching
// definitions over the CFG, as StructReturnSlotSplit does for frame slots): the web(s) whose values agree with the local's type
// keep it, every web that positively writes another kind of value (an integer, a reference, a float, a struct of another type)
// gets its own local, typed by its definitions or left for the late scalar typing; a web nothing reads is dead and goes with
// the dead-code pass. Webs whose own definitions disagree, a local whose address is taken, a read no definition reaches, and
// a handler sees every definition made or live anywhere in its try.
public static class MixedValueLocalSplit
{
    private enum Kind { None, Zero, Integer, Float, Reference, Pointer, Struct }

    private static bool Integral(TypeAnalysisContext? type) => type?.FullName is
        "System.SByte" or "System.Byte" or "System.Int16" or "System.UInt16" or "System.Char" or "System.Boolean"
        or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64"
        || type is { IsEnumType: true };

    private static (Kind Kind, TypeAnalysisContext? Type) KindOf(TypeAnalysisContext? type) => type switch
    {
        null => (Kind.None, null),
        PointerTypeAnalysisContext or ByRefTypeAnalysisContext => (Kind.Pointer, type),
        _ when type.FullName is "System.IntPtr" or "System.UIntPtr" => (Kind.Pointer, type),
        _ when Integral(type) => (Kind.Integer, type),
        _ when type.FullName is "System.Single" or "System.Double" => (Kind.Float, type),
        GenericParameterTypeAnalysisContext => (Kind.None, null),
        _ when type.IsValueType => (Kind.Struct, type),
        _ => (Kind.Reference, type),
    };

    // what kind of value a definition writes, where that is plain
    private static (Kind Kind, TypeAnalysisContext? Type) ValueOf(Instruction i, MethodAnalysisContext method)
    {
        switch (i)
        {
            // (gap-verify r4) a field store of a struct local: that struct (whatever the field's value)
            case { OpCode: OpCode.Move, Operands: [FieldReference { Parent: null, Local.Type: { } written }, _] }: return KindOf(written);
            case { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 }] }: return (Kind.Zero, null);
            case { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, Immediate] }: return (Kind.Integer, null);
            case { OpCode: OpCode.Move, Operands: [_, FloatLiteral] }: return (Kind.Float, method.AppContext.SystemTypes.SystemSingleType);
            case { OpCode: OpCode.Move, Operands: [_, DoubleLiteral] }: return (Kind.Float, method.AppContext.SystemTypes.SystemDoubleType);
            case { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0, Operands: [_, LocalVariable source] }: return KindOf(source.Type);
            // (gap-dispatch r11) a register stored into a frame slot of exactly its type's width (str w22 / str s0, [sp, #0x84])
            case { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: > 0 and var written,
                    Operands: [LocalVariable { Register.Name: { } slot }, LocalVariable { Type: { IsValueType: true } stored }] }
                when slot.StartsWith("stack_") && (Integral(stored) || stored.FullName is "System.Single" or "System.Double")
                    && TypeSizes.UnboxedSize(stored.IsEnumType ? stored.EnumUnderlyingType ?? stored : stored, 8) == written:
                return KindOf(stored);
            case { OpCode: OpCode.Move, Operands: [_, FieldReference field] }: return KindOf(field.Field.FieldType);
            case { OpCode: OpCode.Move, Operands: [_, ArrayLength] }: return (Kind.Integer, method.AppContext.SystemTypes.SystemInt32Type);
            case { OpCode: OpCode.Move, Operands: [_, ArrayAccess { Array.Type: SzArrayTypeAnalysisContext { ElementType: var element } }] }: return KindOf(element);
            case { OpCode: OpCode.Call, Operands: [MethodAnalysisContext target, ..] } when !target.IsVoid: return KindOf(target.ReturnType);
            case { OpCode: OpCode.Newobj, Operands: [LocalVariable { Type: { } created }, ..] } when !created.IsValueType: return (Kind.Reference, created);
            case { OpCode: OpCode.Add or OpCode.Subtract, Operands: [_, Immediate, Immediate] }: return (Kind.Integer, null);
            case { OpCode: OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide or OpCode.Modulo or OpCode.And or OpCode.Or
                    or OpCode.Xor or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned, NativeFloatingPointSize: 0,
                    Operands: [_, var left, var right] }
                when new[] { left, right }.All(o => o is Immediate || o is LocalVariable { Type: var t } && Integral(t)):
                return (Kind.Integer, null);
            case { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual or OpCode.CheckLess or OpCode.CheckLessOrEqual
                    or OpCode.CheckGreater or OpCode.CheckGreaterOrEqual or OpCode.Not }:
                return (Kind.Integer, method.AppContext.SystemTypes.SystemBooleanType);
            default: return (Kind.None, null);
        }
    }

    private static string Key((Kind Kind, TypeAnalysisContext? Type) v) => v.Kind == Kind.Struct ? "S:" + v.Type!.FullName : v.Kind.ToString();

    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        // native try regions: the handler is entered from any point of its try, which the graph does not show (its only edge
        // comes from the try marker). Each handler block's incoming definitions also get every definition that reaches or is
        // made in a block of the try (a block partly in the span counts whole, as do the copy-only blocks between try blocks)
        var handlerFeeds = new List<(Graphs.Block Handler, List<Graphs.Block> Try)>();
        if (method.NativeTryRegions is { Count: > 0 } regions)
            foreach (var region in regions)
            {
                var handler = graph.Blocks.FirstOrDefault(b => b.Instructions.Any(i => NativeTryRegions.IsMarker(i, NativeTryRegions.CaughtMarker)
                    && NativeTryRegions.MarkerId(i) == region.Id));
                if (handler == null) return 0;
                var tryBlocks = graph.Blocks.Where(b => b.Instructions.Any(i => i.NativeAddress != 0 && region.Contains(i.NativeAddress))).ToHashSet();
                for (var grown = true; grown;)
                {
                    grown = false;
                    foreach (var block in graph.Blocks)
                        if (!tryBlocks.Contains(block) && !ReferenceEquals(block, handler) && block.Instructions.Count > 0
                            && block.Instructions.All(i => i.NativeAddress == 0) && block.Predecessors.Count > 0
                            && block.Predecessors.All(tryBlocks.Contains))
                        { tryBlocks.Add(block); grown = true; }
                }
                handlerFeeds.Add((handler, tryBlocks.ToList()));
            }
        var trace = System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_WEB_SPLIT")?.Split(",").Contains(method.UnderlyingPointer.ToString("X")) == true;
        var all = graph.Instructions.ToList();
        static int DestinationIndex(Instruction i) => i.OpCode is OpCode.Call or OpCode.IndirectCall ? 1 : 0;
        var definitions = new Dictionary<LocalVariable, List<Instruction>>();
        foreach (var i in all)
            if (i.Destination is LocalVariable d)
            {
                if (!definitions.TryGetValue(d, out var list)) definitions[d] = list = [];
                list.Add(i);
            }
            // (gap-verify r4) a store into a field of a struct local (the zeroing of a `new Vector4(..)` built in place) writes that
            // struct: a definition of its own kind too (struct webs all keep the local - only webs of other kinds move out)
            else if (i is { OpCode: OpCode.Move, Operands: [FieldReference { Parent: null, Local: { Type: { IsValueType: true } structType } owner }, _] }
                     && KindOf(structType).Kind == Kind.Struct)
            {
                if (!definitions.TryGetValue(owner, out var list)) definitions[owner] = list = [];
                list.Add(i);
            }
        var implicitWrites = all.Where(i => i.ImplicitDefinition != null)
            .Select(i => (i.ImplicitDefinition!.Value.Number, i.ImplicitDefinition.Value.Name)).ToHashSet();
        var split = 0;
        foreach (var (local, defs) in definitions)
        {
            if (defs.Count < 2 || local.IsThis || local.IsMethodInfo || local.IsReturnBuffer || local.IsReturn
                || method.ParameterLocals.Contains(local) || implicitWrites.Contains((local.Register.Number, local.Register.Name))) continue;
            var own = KindOf(local.Type);
            var values = defs.Select(d => ValueOf(d, method)).ToList();
            // (gap-verify r4) in a struct local, a scalar written exactly as wide as the struct's offset-0 leaf is that field's store
            // (IlGenerator emits it so: BicycleJump.FastGear's `v.x = 1f` as `Move v, 0x3F800000` [w4]) - the struct's kind; a
            // wider or narrower one (a spilled double over a Vector4's slot) stays a value of its own
            if (own.Kind == Kind.Struct && HeadLeafSize(local.Type!) is { } headSize)
                for (var k = 0; k < values.Count; k++)
                    if (values[k].Kind is Kind.Integer or Kind.Float or Kind.Reference or Kind.Pointer && defs[k] is { OpCode: OpCode.Move } scalar
                        && (scalar.NativeWriteSize > 0 ? scalar.NativeWriteSize
                            : values[k].Kind is Kind.Reference or Kind.Pointer ? 8 : values[k].Type is { } vt ? TypeSizes.UnboxedSize(vt, 8) : 0) == headSize)
                        values[k] = own;
            var known = values.Where(v => v.Kind is not (Kind.None or Kind.Zero)).Select(Key).ToHashSet();
            // mixed: two kinds of value, or a value of another kind than the local's own type
            if (!(known.Count > 1 || own.Kind != Kind.None && known.Any(k => k != Key(own)))) continue;
            if (trace) System.Console.Error.WriteLine($"web-split candidate {local}: {string.Join(", ", known)}");
            // (gap-dispatch r11) a box of the local through its address (il2cpp_value_box(&slot): a frame slot reused for an int
            // and later a float, each boxed for string.Format - MessageTextParseDataModel.CreateOneLineMessageDataArray) reads
            // the value there and then, like any read (the IL boxes it by value)
            if (all.Any(i => i.Operands.Any(o => o is AddressOf a && Contains(a, local))
                    && !(i is { OpCode: OpCode.Box, Operands: [_, TypeAnalysisContext, AddressOf { Target: LocalVariable boxed }] } && ReferenceEquals(boxed, local)
                        && i.Operands.Take(2).All(o => !Contains(o, local)))
                    && !ReceiverOnly(i, local))) { if (trace) System.Console.Error.WriteLine(" address taken"); continue; }
            // (a float register's phi typed by an integer bit move the bit-cast recovery later turned into Int32BitsToSingle: every
            // value written is that float type, every read takes it as one - the local is that float type)
            if (own.Kind == Kind.Integer && known.Count == 1 && known.Single() == nameof(Kind.Float)
                && values.Where(v => v.Kind == Kind.Float).Select(v => v.Type?.FullName).Distinct().ToList() is [{ } floatName]
                && values.All(v => v.Kind == Kind.Float)
                && all.Where(i => i.Operands.Any(o => Contains(o, local)) && !defs.Contains(i)).All(i =>
                    i is { OpCode: OpCode.Move, Operands: [var target, LocalVariable read] } && ReferenceEquals(read, local)
                    && (target is FieldReference f && f.Field.FieldType.FullName == floatName
                        || target is LocalVariable { Type: var t } && t?.FullName == floatName)))
            {
                local.Type = values.First(v => v.Kind == Kind.Float).Type;
                if (trace) System.Console.Error.WriteLine($" retyped {floatName}");
                split++;
                continue;
            }
            // (gap-verify r2) a try/finally whose register holds the method's result on the normal paths and the pending
            // exception in the finally's pad: the pad's `exception == null` exit joins the result's return, so one use is reached
            // by both kinds of value and they stay one web. On the edge a zero test of the local takes for zero, the local IS 0;
            // that edge then counts as a definition of 0 of its own (materialized as `local' = 0` before the test, when the web it
            // joins gets another local than the tested value and is dead on the test's other edges). Tried only when the plain
            // webs fail, so bodies split before keep their split.
            // (gap-verify r4) with the address used as a struct receiver, only webs of scalar values may move out (a spilled double):
            // a web of another struct type there is not proven apart from the receiver's (GiftContentsPanel.SetReceiveDateText's
            // DateTimeOffset local turned into DateTime reads of DateTimeOffset.m_dateTime)
            var receiverAddressed = all.Any(i => i.Operands.Any(o => o is AddressOf a && Contains(a, local)) && ReceiverOnly(i, local));
            var outcome = SplitWebs(method, graph, all, local, defs, values, own, handlerFeeds, false, trace, receiverAddressed);
            if (outcome == null) outcome = SplitWebs(method, graph, all, local, defs, values, own, handlerFeeds, true, trace, receiverAddressed);
            if (outcome == true) split++;
        }
        if (split > 0) DeadCodeEliminator.Run(method);
        return split;
    }

    // a block ending `T = local ==/!= 0; if (T) goto S`: the successor control reaches when the local is 0 (a full-width test)
    private static Graphs.Block? ZeroSuccessor(Graphs.Block block, LocalVariable local, out Instruction? compare)
    {
        compare = null;
        if (block.Instructions.Count < 2 || block.Successors.Count != 2 || ReferenceEquals(block.Successors[0], block.Successors[1])) return null;
        if (block.Instructions[^1] is not { OpCode: OpCode.ConditionalJump, Operands: [Graphs.Block taken, LocalVariable condition] }) return null;
        var test = block.Instructions[^2];
        if (test is not { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, NativeComparisonSize: 8, Operands: [LocalVariable result, var a, var b] }
            || !ReferenceEquals(result, condition)) return null;
        if (!(a is LocalVariable la && ReferenceEquals(la, local) && b is Immediate { Value: 0 }
              || b is LocalVariable lb && ReferenceEquals(lb, local) && a is Immediate { Value: 0 })) return null;
        if (!block.Successors.Contains(taken)) return null;
        compare = test;
        return test.OpCode == OpCode.CheckEqual ? taken : block.Successors.First(s => !ReferenceEquals(s, taken));
    }

    // true: split; false: refused; null: refused because the definitions form one web / a mixed web (worth a retry with the
    // zero edges)
    private static bool? SplitWebs(MethodAnalysisContext method, Graphs.ISILControlFlowGraph graph, List<Instruction> all, LocalVariable local,
        List<Instruction> defs, List<(Kind Kind, TypeAnalysisContext? Type)> realValues, (Kind Kind, TypeAnalysisContext? Type) own,
        List<(Graphs.Block Handler, List<Graphs.Block> Try)> handlerFeeds, bool zeroEdges, bool trace, bool scalarWebsOnly = false)
    {
        static int DestinationIndex(Instruction i) => i.OpCode is OpCode.Call or OpCode.IndirectCall ? 1 : 0;
        var defId = defs.Select((d, k) => (d, k)).ToDictionary(p => p.d, p => p.k);
        var values = realValues.ToList();
        // the zero edges: (test block, zero successor) -> pseudo definition id
        var edges = new List<(Graphs.Block Test, Graphs.Block Zero, Instruction Compare)>();
        if (zeroEdges)
            foreach (var block in graph.Blocks)
                if (ZeroSuccessor(block, local, out var compare) is { } zero) edges.Add((block, zero, compare!));
        if (zeroEdges && edges.Count == 0) return false;
        var edgeId = new Dictionary<(Graphs.Block, Graphs.Block), int>();
        foreach (var (test, zero, _) in edges) { edgeId[(test, zero)] = values.Count; values.Add((Kind.Zero, null)); }
        var total = values.Count;
        var blocks = graph.Blocks;
        var outSets = blocks.ToDictionary(b => b, _ => new HashSet<int>());
        var inSets = blocks.ToDictionary(b => b, _ => new HashSet<int>());
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var block in blocks)
            {
                var incoming = new HashSet<int>();
                foreach (var p in block.Predecessors)
                    if (edgeId.TryGetValue((p, block), out var pseudo)) incoming.Add(pseudo);
                    else incoming.UnionWith(outSets[p]);
                foreach (var (handler, tryBlocks) in handlerFeeds)
                    if (ReferenceEquals(handler, block))
                        foreach (var t in tryBlocks)
                        {
                            incoming.UnionWith(inSets[t]);
                            foreach (var i in t.Instructions) if (defId.TryGetValue(i, out var made)) incoming.Add(made);
                        }
                if (!incoming.SetEquals(inSets[block])) changed = true;
                inSets[block] = incoming;
                var current = new HashSet<int>(incoming);
                foreach (var i in block.Instructions)
                    if (defId.TryGetValue(i, out var id)) { current.Clear(); current.Add(id); }
                if (!current.SetEquals(outSets[block])) { outSets[block] = current; changed = true; }
            }
        }
        var parent = Enumerable.Range(0, total).ToArray();
        int Find(int x) => parent[x] == x ? x : parent[x] = Find(parent[x]);
        var uses = new List<(Instruction Instruction, HashSet<int> Reaching)>();
        foreach (var block in blocks)
        {
            var current = new HashSet<int>(inSets[block]);
            foreach (var i in block.Instructions)
            {
                var destination = i.Destination is LocalVariable || FieldStore(i, local) ? DestinationIndex(i) : -1;
                if (i.Operands.Where((o, k) => k != destination).Any(o => Contains(o, local)))
                {
                    if (current.Count == 0) { if (trace) System.Console.Error.WriteLine($" a read no definition reaches: {i}"); return false; }
                    uses.Add((i, new HashSet<int>(current)));
                    var first = current.First();
                    foreach (var other in current) parent[Find(other)] = Find(first);
                }
                if (defId.TryGetValue(i, out var id)) { current.Clear(); current.Add(id); }
            }
        }
        var read = uses.SelectMany(u => u.Reaching).ToHashSet();
        var webs = Enumerable.Range(0, total).Where(k => k < defs.Count || read.Contains(k)).GroupBy(Find).ToList();
        if (webs.Count < 2) { if (trace) System.Console.Error.WriteLine(" one web"); return zeroEdges ? false : null; }
        // every web one kind of value
        var webKinds = webs.ToDictionary(w => w.Key, w => w.Select(k => values[k]).Where(v => v.Kind is not (Kind.None or Kind.Zero)).ToList());
        if (webKinds.Values.Any(v => v.Select(Key).Distinct().Count() > 1)) { if (trace) System.Console.Error.WriteLine(" a web is mixed itself"); return zeroEdges ? false : null; }
        // the local keeps the webs of its own kind (or of no known kind); an untyped local keeps the first web
        var ownKey = own.Kind != Kind.None ? Key(own) : webKinds.Values.Where(v => v.Count > 0).Select(v => Key(v[0])).FirstOrDefault();
        var replacement = new Dictionary<int, LocalVariable>();
        var n = 0;
        foreach (var web in webs)
        {
            var kinds = webKinds[web.Key];
            if (kinds.Count == 0 || Key(kinds[0]) == ownKey) { replacement[web.Key] = local; continue; }
            // the web's type: the first typed definition's (an integer web of bare constants/arithmetic is typed later)
            var type = kinds.Select(v => v.Type).FirstOrDefault(t => t != null);
            if (kinds[0].Kind == Kind.Integer && kinds.Any(v => v.Type != null && v.Type.FullName != type!.FullName)) type = null;
            replacement[web.Key] = new LocalVariable(local.Name + "_s" + ++n, local.Register, type);
        }
        if (scalarWebsOnly && webs.Any(w => !ReferenceEquals(replacement[w.Key], local) && webKinds[w.Key].Any(v => v.Kind is not (Kind.Integer or Kind.Float))))
        { if (trace) System.Console.Error.WriteLine(" receiver-addressed: a non-scalar web would move"); return false; }
        if (n == 0) { if (trace) System.Console.Error.WriteLine($" no web of another kind ({webs.Count} webs)"); return false; }
        // (zero edges) an untyped integer web read only by returns (the result of a bool method kept in the finally's register)
        // has the method's return type
        if (zeroEdges && method.ReturnType is { } returned && (Integral(returned) || returned is { IsEnumType: true }))
            foreach (var web in webs)
                if (replacement[web.Key] is { Type: null } untyped && !ReferenceEquals(untyped, local)
                    && webKinds[web.Key].All(v => v.Kind == Kind.Integer && (v.Type == null || v.Type.FullName == returned.FullName))
                    && uses.Where(u => Find(u.Reaching.First()) == web.Key).ToList() is { Count: > 0 } webUses
                    && webUses.All(u => u.Instruction is { OpCode: OpCode.Return }))
                    untyped.Type = returned;
        // a zero edge read through another local than the tested value's: `that = 0` goes before the test, which is exact only
        // when that local is dead on the test's other edges (nothing reads it there before writing it) and the test block is
        // outside every try (a handler would see the new value)
        var useTarget = uses.ToDictionary(u => u.Instruction, u => replacement[Find(u.Reaching.First())]);
        var materialize = new List<(Instruction Compare, LocalVariable Target)>();
        foreach (var (test, zero, compare) in edges)
        {
            var pseudo = edgeId[(test, zero)];
            if (!read.Contains(pseudo)) continue;
            var target = replacement[Find(pseudo)];
            if (!useTarget.TryGetValue(compare, out var tested)) return false;
            if (ReferenceEquals(target, tested)) continue;
            if (handlerFeeds.Any(f => f.Try.Contains(test))) { if (trace) System.Console.Error.WriteLine(" zero edge in a try"); return false; }
            foreach (var other in test.Successors)
                if (!ReferenceEquals(other, zero) && LiveIn(other, target, useTarget, defs, defId, d => replacement[Find(d)], handlerFeeds))
                { if (trace) System.Console.Error.WriteLine($" zero edge: {target} live on the other edge"); return false; }
            materialize.Add((compare, target));
        }
        // (a field store moving to another local: never - struct webs keep the local; refused before anything changes)
        if (defs.Any(def => FieldStore(def, local) && !ReferenceEquals(replacement[Find(defId[def])], local))) { if (trace) System.Console.Error.WriteLine(" a field store web moves"); return false; }
        foreach (var def in defs)
            if (replacement[Find(defId[def])] is var target && !ReferenceEquals(target, local))
                def.SetOperand(DestinationIndex(def), target);
        foreach (var (use, reaching) in uses)
        {
            var target = replacement[Find(reaching.First())];
            if (ReferenceEquals(target, local)) continue;
            var destination = use.Destination is LocalVariable ? DestinationIndex(use) : -1;
            for (var k = 0; k < use.Operands.Count; k++)
                if (k != destination && Contains(use.Operands[k], local))
                    use.SetOperand(k, InlineClassCastRecovery.Replace(use.Operands[k], local, target));
        }
        var nextIndex = all.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        foreach (var (compare, target) in materialize)
        {
            var block = graph.Blocks.First(b => b.Instructions.Contains(compare));
            block.Instructions.Insert(block.Instructions.IndexOf(compare),
                new Instruction(nextIndex++, OpCode.Move, target, new Immediate(0)) { NativeAddress = compare.NativeAddress });
        }
        foreach (var target in replacement.Values.Distinct())
            if (!method.Locals.Contains(target)) method.Locals.Add(target);
        if (trace) System.Console.Error.WriteLine($" split into {n + 1}{(zeroEdges ? $" ({materialize.Count} zero edge(s) written)" : "")}");
        return true;
    }

    // is `target` read from the start of `start` before it is written (following successors, and a try block's handler)?
    private static bool LiveIn(Graphs.Block start, LocalVariable target, Dictionary<Instruction, LocalVariable> useTarget, List<Instruction> defs,
        Dictionary<Instruction, int> defId, System.Func<int, LocalVariable> defTarget, List<(Graphs.Block Handler, List<Graphs.Block> Try)> handlerFeeds)
    {
        var seen = new HashSet<Graphs.Block>();
        var work = new Stack<Graphs.Block>();
        work.Push(start);
        while (work.Count > 0)
        {
            var block = work.Pop();
            if (!seen.Add(block)) continue;
            var killed = false;
            foreach (var i in block.Instructions)
            {
                if (useTarget.TryGetValue(i, out var read) && ReferenceEquals(read, target)) return true;
                if (defId.TryGetValue(i, out var id) && ReferenceEquals(defTarget(id), target)) { killed = true; break; }
            }
            foreach (var (handler, tryBlocks) in handlerFeeds)
                if (tryBlocks.Contains(block)) work.Push(handler);
            if (!killed) foreach (var successor in block.Successors) work.Push(successor);
        }
        return false;
    }

    // (gap-verify r4) the local's address as the receiver of an instance method / constructor of its own struct type (a frame slot
    // reused for a spilled double and a `new Vector4(..)` built in place: CustomNodeProperty.UpdatePropertyBlock) and nowhere else in
    // the call: a struct's `this` cannot escape the call, so the call is a use (and a write) of the web reaching it
    // the size of the scalar leaf at offset 0 of a struct (descending into nested structs at offset 0)
    private static long? HeadLeafSize(TypeAnalysisContext type)
    {
        for (var depth = 0; depth < 6; depth++)
        {
            var head = type.Fields.FirstOrDefault(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0 && f.Offset == 0);
            if (head == null) return null;
            var fieldType = head.FieldType;
            if (!fieldType.IsValueType || fieldType.IsEnumType || TypeSizes.IsScalarValueType(fieldType))
                return fieldType.IsValueType ? TypeSizes.UnboxedSize(fieldType.IsEnumType ? fieldType.EnumUnderlyingType ?? fieldType : fieldType, 8) : 8;
            type = fieldType;
        }
        return null;
    }

    private static bool FieldStore(Instruction i, LocalVariable local)
        => i is { OpCode: OpCode.Move, Operands: [FieldReference { Parent: null, Local: var owner }, _] } && ReferenceEquals(owner, local);

    private static bool ReceiverOnly(Instruction i, LocalVariable local)
    {
        if (i is not { OpCode: OpCode.Call or OpCode.CallVoid, Operands: [MethodAnalysisContext target, ..] } || target.IsStatic
            || target.DeclaringType is not { IsValueType: true } owner || local.Type == null || !TrivialConstructorRecovery.SameType(owner, local.Type)) return false;
        var receiver = i.OpCode == OpCode.Call ? 2 : 1;
        if (i.Operands.Count <= receiver || i.Operands[receiver] is not AddressOf { Target: LocalVariable r } || !ReferenceEquals(r, local)) return false;
        for (var k = 1; k < i.Operands.Count; k++)
            if (k != receiver && Contains(i.Operands[k], local)) return false;
        return true;
    }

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
