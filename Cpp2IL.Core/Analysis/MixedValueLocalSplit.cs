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
        var trace = System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_WEB_SPLIT") == method.UnderlyingPointer.ToString("X");
        var all = graph.Instructions.ToList();
        static int DestinationIndex(Instruction i) => i.OpCode is OpCode.Call or OpCode.IndirectCall ? 1 : 0;
        var definitions = new Dictionary<LocalVariable, List<Instruction>>();
        foreach (var i in all)
            if (i.Destination is LocalVariable d)
            {
                if (!definitions.TryGetValue(d, out var list)) definitions[d] = list = [];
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
            var known = values.Where(v => v.Kind is not (Kind.None or Kind.Zero)).Select(Key).ToHashSet();
            // mixed: two kinds of value, or a value of another kind than the local's own type
            if (!(known.Count > 1 || own.Kind != Kind.None && known.Any(k => k != Key(own)))) continue;
            if (trace) System.Console.Error.WriteLine($"web-split candidate {local}: {string.Join(", ", known)}");
            // (gap-dispatch r11) a box of the local through its address (il2cpp_value_box(&slot): a frame slot reused for an int
            // and later a float, each boxed for string.Format - MessageTextParseDataModel.CreateOneLineMessageDataArray) reads
            // the value there and then, like any read (the IL boxes it by value)
            if (all.Any(i => i.Operands.Any(o => o is AddressOf a && Contains(a, local))
                    && !(i is { OpCode: OpCode.Box, Operands: [_, TypeAnalysisContext, AddressOf { Target: LocalVariable boxed }] } && ReferenceEquals(boxed, local)
                        && i.Operands.Take(2).All(o => !Contains(o, local))))) { if (trace) System.Console.Error.WriteLine(" address taken"); continue; }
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
            var defId = defs.Select((d, k) => (d, k)).ToDictionary(p => p.d, p => p.k);
            var blocks = graph.Blocks;
            var outSets = blocks.ToDictionary(b => b, _ => new HashSet<int>());
            var inSets = blocks.ToDictionary(b => b, _ => new HashSet<int>());
            for (var changed = true; changed;)
            {
                changed = false;
                foreach (var block in blocks)
                {
                    var incoming = new HashSet<int>(block.Predecessors.SelectMany(p => outSets[p]));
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
            var parent = Enumerable.Range(0, defs.Count).ToArray();
            int Find(int x) => parent[x] == x ? x : parent[x] = Find(parent[x]);
            var uses = new List<(Instruction Instruction, HashSet<int> Reaching)>();
            var ok = true;
            foreach (var block in blocks)
            {
                var current = new HashSet<int>(inSets[block]);
                foreach (var i in block.Instructions)
                {
                    var destination = i.Destination is LocalVariable ? DestinationIndex(i) : -1;
                    if (i.Operands.Where((o, k) => k != destination).Any(o => Contains(o, local)))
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
            if (!ok) { if (trace) System.Console.Error.WriteLine(" a read no definition reaches"); continue; }
            var webs = defs.Select((d, k) => (d, k)).GroupBy(p => Find(p.k)).ToList();
            if (webs.Count < 2) { if (trace) System.Console.Error.WriteLine(" one web"); continue; }
            // every web one kind of value
            var webKinds = webs.ToDictionary(w => w.Key, w => w.Select(p => values[p.k]).Where(v => v.Kind is not (Kind.None or Kind.Zero)).ToList());
            if (webKinds.Values.Any(v => v.Select(Key).Distinct().Count() > 1)) { if (trace) System.Console.Error.WriteLine(" a web is mixed itself"); continue; }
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
            if (n == 0) continue;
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
            foreach (var target in replacement.Values.Distinct())
                if (!method.Locals.Contains(target)) method.Locals.Add(target);
            if (trace) System.Console.Error.WriteLine($" split into {n + 1}");
            split++;
        }
        if (split > 0) DeadCodeEliminator.Run(method);
        return split;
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
