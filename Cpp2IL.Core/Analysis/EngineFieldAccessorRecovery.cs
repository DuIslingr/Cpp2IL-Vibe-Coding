using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// (BDSP gap-enginefields 2026-12-04) IL2CPP inlines engine / class-library accessors into game methods, and the recovered body names
/// the owner's non-public field (Keyframe.m_OutWeight, Vector3Int.m_Z, List`1._size, PointerEventData.&lt;position&gt;k__BackingField,
/// Nullable`1.has_value). Another assembly's non-public field is FieldAccessException in the CoreCLR player (MissingFieldException
/// where Mono's class libraries and CoreCLR's name it differently). ForeignFieldReadRecovery replaces the accesses whose accessor the
/// GAME binary proves; the stripped ones (Keyframe keeps only get_time, Vector3Int has no set_z) are left to this pass, which works
/// from EngineFieldAccessors.tsv: the public members of the PLAYER's assemblies whose IL is exactly that read / write (built by
/// efmap from the a23 + CoreCLR assemblies the player ships; renamed class-library fields only where the game's own 2019.4 unityaot
/// corlib proves the same public accessor exact over the game's field). Only `exact` rows are used: non-virtual (or sealed / struct)
/// `ldarg.0; ldfld F; ret` getters and `ldarg.0; ldarg.1; stfld F; ret` setters (static: ldsfld / stsfld). A setter that does more
/// (RectInt.set_xMin, GridLayoutGroup.set_cellSize -> SetDirty) is not the raw store; such writes stay as they are.
/// Rewrites, run last (typed, out of SSA):
///   read  `d = R.F` -> `d = get(R)`; nested `d = R.F.g` -> `t = get(R); d = t.g` (the outermost mapped link; every link below it
///         must be accessible, else nothing changes)
///   write `R.F = v` -> `set(R, v)`; `R.F.g = v` -> `t = get(R); t.g = v; set(R, t)` (both exact)
///   address `&amp;R.F[.g]` handed to an instruction -> `t = get(R); ..&amp;t[.g]..; set(R, t)` (both exact: copy in / copy out)
/// Accessors missing from the dumped type are injected into it before the assemblies are built (graft binds them by name and
/// signature against the player's assembly, as BitConverter.Int32BitsToSingle).
/// </summary>
public static class EngineFieldAccessorRecovery
{
    private sealed record Row(string Owner, string Field, string FieldType, bool Static, string Dir, string Accessor, string Return, string[] Parameters, string Assembly);

    private sealed class Catalog
    {
        // declared field -> exact getter / setter of the dumped type (existing, or injected at PrepareAssemblies)
        public readonly Dictionary<FieldAnalysisContext, MethodAnalysisContext> Getters = new();
        public readonly Dictionary<FieldAnalysisContext, MethodAnalysisContext> Setters = new();
        public bool Injected;
        // struct methods that never write their receiver (dir `readonly`): owner full name -> name + parameter types
        public readonly HashSet<string> Readonly = new();
        // structs whose only instance field (player and dump) is this one (dir `sole`): a.F = b.F is a = b
        public readonly HashSet<FieldAnalysisContext> Sole = new();
        // String.CreateString(P) -> the public string(P) constructor (dir `string-ctor`)
        public readonly Dictionary<MethodAnalysisContext, MethodAnalysisContext> StringConstructors = new();
    }

    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, Catalog> Catalogs = new();
    private static readonly bool Disabled = Environment.GetEnvironmentVariable("CPP2IL_ENGINE_FIELD_ACCESSORS") == "0";

    private static IEnumerable<Row> Rows()
    {
        using var stream = typeof(EngineFieldAccessorRecovery).Assembly.GetManifestResourceStream("Cpp2IL.Core.Analysis.EngineFieldAccessors.tsv");
        if (stream == null) yield break;
        using var reader = new StreamReader(stream);
        while (reader.ReadLine() is { } line)
        {
            if (line.StartsWith('#') || line.StartsWith("owner\t")) continue;
            var f = line.Split('\t');
            if (f.Length < 10 || f[5] != "exact") continue;
            if (f[4] is "enum" or "sole") { yield return new Row(f[0], f[1], f[2], false, f[4], "", "", [], f[9]); continue; }
            var sig = f[7];
            var open = sig.IndexOf('(');
            if (open <= 0 || !sig.EndsWith(')')) continue;
            var parameters = sig.Substring(open + 1, sig.Length - open - 2);
            yield return new Row(f[0], f[1], f[2], f[3] == "1", f[4], f[6], sig[..open], parameters.Length == 0 ? [] : SplitTopLevel(parameters), f[9]);
        }
    }

    private static string[] SplitTopLevel(string list)
    {
        var parts = new List<string>(); var depth = 0; var start = 0;
        for (var i = 0; i < list.Length; i++)
        {
            if (list[i] == '<') depth++;
            else if (list[i] == '>') depth--;
            else if (list[i] == ',' && depth == 0) { parts.Add(list[start..i]); start = i + 1; }
        }
        parts.Add(list[start..]);
        return parts.ToArray();
    }

    /// <summary>Called from AsmResolverDllOutputFormatIlRecovery.BuildAssemblies before the assembly shells are built: resolves every
    /// table row against the dumped types and injects the accessors the dump lacks.</summary>
    public static void PrepareAssemblies(ApplicationAnalysisContext app)
    {
        if (Disabled) return;
        lock (Catalogs)
        {
            // a catalog built earlier without injection (a processing layer analysed methods before the output stage) is replaced
            if (Catalogs.TryGetValue(app, out var existing))
            {
                if (existing.Injected) return;
                Catalogs.Remove(app);
            }
            Catalogs.Add(app, Build(app, inject: true));
        }
    }

    private static Catalog Get(ApplicationAnalysisContext app)
    {
        lock (Catalogs)
        {
            if (Catalogs.TryGetValue(app, out var catalog)) return catalog;
            // not prepared (another output format): existing accessors only - an injected member would miss the built shells
            catalog = Disabled ? new Catalog() : Build(app, inject: false);
            Catalogs.Add(app, catalog);
            return catalog;
        }
    }

    private static Catalog Build(ApplicationAnalysisContext app, bool inject)
    {
        var catalog = new Catalog { Injected = inject };
        var types = new Dictionary<string, TypeAnalysisContext>();
        foreach (var type in app.AllTypes)
            types.TryAdd(type.FullName, type);
        var rows = Rows().ToList();
        // enum types an accessor signature names that the dump stripped (Keyframe.weightedMode's UnityEngine.WeightedMode): declared
        // in the player's assembly of that name with their underlying value field, so the reference binds to the player's enum
        foreach (var row in rows.Where(r => r.Dir == "enum"))
        {
            if (!inject || types.ContainsKey(row.Owner) || row.Owner.Contains('+') || row.Owner.Contains('`')) continue;
            var assembly = app.Assemblies.FirstOrDefault(a => a.Name == row.Assembly);
            var underlying = types.GetValueOrDefault(row.FieldType);
            if (assembly == null || underlying == null || app.SystemTypes.EnumType is not { } enumBase) continue;
            var dot = row.Owner.LastIndexOf('.');
            var injected = assembly.InjectType(dot < 0 ? "" : row.Owner[..dot], row.Owner[(dot + 1)..], enumBase, TypeAttributes.Public | TypeAttributes.Sealed);
            injected.InjectFieldContext("value__", underlying, FieldAttributes.Public | FieldAttributes.SpecialName | FieldAttributes.RTSpecialName);
            types[row.Owner] = injected;
        }
        foreach (var row in rows.Where(r => r.Dir == "readonly"))
            catalog.Readonly.Add(row.Owner + "::" + row.Accessor + "(" + string.Join(",", row.Parameters) + ")");
        foreach (var row in rows.Where(r => r.Dir == "sole"))
        {
            if (!types.TryGetValue(row.Owner, out var owner) || !owner.IsValueType) continue;
            var instance = owner.Fields.Where(f => !f.IsStatic).ToList();
            if (instance is [var only] && only.Name == row.Field && Matches(only.FieldType, row.FieldType, owner)) catalog.Sole.Add(only);
        }
        foreach (var row in rows.Where(r => r.Dir == "string-ctor"))
        {
            if (!types.TryGetValue("System.String", out var stringType)) continue;
            bool Same(MethodAnalysisContext m) => m.Parameters.Count == row.Parameters.Length
                && m.Parameters.Select((p, i) => Matches(p.ParameterType, row.Parameters[i], stringType)).All(x => x);
            var create = stringType.Methods.FirstOrDefault(m => m.Name == "CreateString" && !m.IsStatic && Same(m));
            if (create == null) continue;
            var ctor = stringType.Methods.FirstOrDefault(m => m.Name == ".ctor" && !m.IsStatic && Same(m));
            if (ctor == null && inject)
            {
                var parameters = row.Parameters.Select(p => Resolve(p, stringType, types, app)).ToArray();
                if (parameters.Any(p => p == null) || app.SystemTypes.SystemVoidType is not { } voidType) continue;
                ctor = new InjectedMethodAnalysisContext(stringType, ".ctor", voidType,
                    MethodAttributes.Public | MethodAttributes.HideBySig | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName,
                    parameters!, create.Parameters.Select(p => p.Name).ToArray());
                stringType.Methods.Add(ctor);
            }
            if (ctor != null) catalog.StringConstructors[create] = ctor;
        }
        foreach (var row in rows.Where(r => r.Dir is "get" or "set"))
        {
            if (!types.TryGetValue(row.Owner, out var owner) || owner.DeclaringAssembly == null) continue;
            var field = owner.Fields.FirstOrDefault(f => f.Name == row.Field && f.IsStatic == row.Static && Matches(f.FieldType, row.FieldType, owner));
            if (field == null) continue;
            var map = row.Dir == "get" ? catalog.Getters : catalog.Setters;
            if (map.ContainsKey(field)) continue;   // the table lists the preferred exact accessor first
            if (row.Dir == "get" ? row.Parameters.Length != 0 : row.Parameters.Length != 1 || row.Return != "System.Void") continue;
            var accessor = owner.Methods.FirstOrDefault(m => m.Name == row.Accessor && m.IsStatic == row.Static && m.GenericParameters.Count == 0
                && m.Parameters.Count == row.Parameters.Length && Matches(m.ReturnType, row.Return, owner)
                && m.Parameters.Select((p, i) => Matches(p.ParameterType, row.Parameters[i], owner)).All(x => x));
            if (accessor == null && inject)
            {
                var result = Resolve(row.Return, owner, types, app);
                var parameters = row.Parameters.Select(p => Resolve(p, owner, types, app)).ToArray();
                if (result == null || parameters.Any(p => p == null)
                    || owner.Methods.Any(m => m.Name == row.Accessor && m.Parameters.Count == row.Parameters.Length)) continue;
                var attributes = MethodAttributes.Public | MethodAttributes.HideBySig
                    | (row.Accessor.StartsWith("get_") || row.Accessor.StartsWith("set_") ? MethodAttributes.SpecialName : 0)
                    | (row.Static ? MethodAttributes.Static : 0);
                accessor = new InjectedMethodAnalysisContext(owner, row.Accessor, result, attributes, parameters!,
                    row.Parameters.Length == 1 ? ["value"] : []);
                owner.Methods.Add(accessor);
            }
            if (accessor != null) map[field] = accessor;
        }
        return catalog;
    }

    // a table type name ("System.Single", "!0", "!0[]", "UnityEngine.UI.GridLayoutGroup+Corner") against a dumped type
    private static bool Matches(TypeAnalysisContext? type, string name, TypeAnalysisContext owner)
    {
        if (type == null) return false;
        if (name.EndsWith("[]")) return type is SzArrayTypeAnalysisContext array && Matches(array.ElementType, name[..^2], owner);
        if (name.StartsWith('!'))
            return int.TryParse(name[1..], out var index) && index < owner.GenericParameters.Count && type is GenericParameterTypeAnalysisContext
                && type.Name == owner.GenericParameters[index].Name;
        return type.FullName == name;
    }

    private static TypeAnalysisContext? Resolve(string name, TypeAnalysisContext owner, Dictionary<string, TypeAnalysisContext> types, ApplicationAnalysisContext app)
    {
        if (name.EndsWith("[]")) return Resolve(name[..^2], owner, types, app)?.MakeSzArrayType();
        if (name.StartsWith('!'))
            return int.TryParse(name[1..], out var index) && index < owner.GenericParameters.Count ? owner.GenericParameters[index] : null;
        if (name.Contains('<')) return null;
        return types.GetValueOrDefault(name);
    }

    // (gap-verify r8) whether a read of this field will become its public getter here (for passes that name a non-public field)
    internal static bool HasGetter(ApplicationAnalysisContext app, FieldAnalysisContext field) => !Disabled && Get(app).Getters.ContainsKey(Declared(field));

    public static int Run(MethodAnalysisContext method)
    {
        if (Disabled || method.ControlFlowGraph is not { } graph) return 0;
        var catalog = Get(method.AppContext);
        if (catalog.Getters.Count == 0 && catalog.Setters.Count == 0 && catalog.Sole.Count == 0 && catalog.StringConstructors.Count == 0) return 0;
        var count = DeadPieceStores(method, catalog, graph) + EmptyEnumerableReads(method, graph);
        foreach (var block in graph.Blocks)
        {
            for (var index = 0; index < block.Instructions.Count; index++)
            {
                var instruction = block.Instructions[index];
                if (instruction.OpCode == OpCode.Phi) continue;
                if (StringConstructor(catalog, block, index, instruction)) { count++; index++; continue; }
                if (SoleFieldCopy(method, catalog, instruction)) count++;
                var destinationSlot = DestinationSlot(instruction);
                var before = new List<Instruction>();
                var after = new List<Instruction>();
                var changed = false;
                for (var slot = 0; slot < instruction.Operands.Count; slot++)
                {
                    if (slot == destinationSlot) continue;
                    var operand = instruction.Operands[slot];
                    if (operand is FieldReference read && Read(method, catalog, read, instruction, before) is { } replaced)
                    {
                        instruction.SetOperand(slot, replaced); changed = true;
                    }
                    else if (operand is AddressOf { Target: FieldReference addressed } && Address(method, catalog, addressed, instruction, slot, before, after) is { } address)
                    {
                        instruction.SetOperand(slot, address); changed = true;
                    }
                }
                if (destinationSlot >= 0 && instruction.Operands[destinationSlot] is FieldReference write
                    && Write(method, catalog, write, instruction, destinationSlot, before, after))
                    changed = true;
                if (!changed) continue;
                block.Instructions.InsertRange(index, before);
                index += before.Count;
                block.Instructions.InsertRange(index + 1, after);
                index += after.Count;
                count++;
            }
        }
        return count;
    }

    // the operand an instruction writes (Instruction.Destination counts a FieldReference as a constant, so it is not asked here)
    internal static int DestinationSlot(Instruction instruction) => instruction.OpCode switch
    {
        OpCode.Call or OpCode.IndirectCall => instruction.Operands.Count >= 2 ? 1 : -1,
        OpCode.Move or OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide or OpCode.Modulo or OpCode.ShiftLeft
            or OpCode.ShiftRight or OpCode.ShiftRightUnsigned or OpCode.And or OpCode.Or or OpCode.Xor or OpCode.Not or OpCode.Negate
            or OpCode.Absolute or OpCode.CheckEqual or OpCode.CheckGreater or OpCode.CheckLess or OpCode.CheckNotEqual
            or OpCode.CheckGreaterOrEqual or OpCode.CheckLessOrEqual or OpCode.Newobj or OpCode.NewArr or OpCode.Box or OpCode.IsInst
            or OpCode.CastClass or OpCode.Unbox or OpCode.UnboxAny or OpCode.NumericConvert or OpCode.LoadVirtualFunction
            or OpCode.NewVirtualDelegate => instruction.Operands.Count >= 1 ? 0 : -1,
        _ => -1
    };

    // a store into a struct LOCAL through another assembly's non-public field that nothing can map (Nullable<T>.value has no setter:
    // `t.value.posX = 0` ahead of `t = new Nullable<LOCATION_WORK>(w)`, the zeroing of the temp IL2CPP kept from `new T {..}`) that
    // is dead: in its block, before anything else reads or addresses the local, the local is wholly re-initialised (a constructor
    // of its own type called on it, or a whole assignment). Removed; any other use keeps it.
    private static int DeadPieceStores(MethodAnalysisContext method, Catalog catalog, ISILControlFlowGraph graph)
    {
        var count = 0;
        var setters = catalog.Setters.Values.ToHashSet();
        // a store of part of local L: `L.chain = v`, or an exact setter called on &L.chain (ForeignFieldReadRecovery made
        // `n.value.m_X = 0` into Vector2Int.set_x(&n.value, 0)); v / the other arguments not reading L
        FieldReference? PieceStore(Instruction instruction)
        {
            if (instruction is { OpCode: OpCode.Move, Operands: [FieldReference store, var value] } && !Mentions(value, store.Local)) return store;
            if (instruction.OpCode == OpCode.CallVoid && instruction.Operands.Count >= 2 && instruction.Operands[0] is MethodAnalysisContext setter
                && instruction.Operands[1] is AddressOf { Target: FieldReference target }
                && setters.Contains(setter is ConcreteGenericMethodAnalysisContext c ? c.BaseMethodContext : setter)
                && !instruction.Operands.Skip(2).Any(o => Mentions(o, target.Local))) return target;
            return null;
        }
        var noHandlers = !graph.Instructions.Any(i => i.Operands.Count > 0 && i.Operands[0] is not MethodAnalysisContext
            && i.Operands[0]?.ToString()?.Contains("il2cpp_eh") == true);
        count += BoxedPieceValues(method, catalog, graph, PieceStore) + DeadUnmappableReads(method, catalog, graph);
        foreach (var block in graph.Blocks)
        {
            for (var index = 0; index < block.Instructions.Count; index++)
            {
                if (PieceStore(block.Instructions[index]) is not { } store
                    || store.Local is not { IsThis: false, ParameterIndex: < 0, Type: { IsValueType: true } localType } local || store.RequiresReceiver == false
                    || Chain(store) is not { } chain || !chain.Any(link => Foreign(method, link.Field) && !Writable(catalog, link.Field))) continue;
                // (r2) a piece copy `L.chain = M.chain` (the same field path) after `L = M` in this block with nothing between that
                // names L or M (other such copies aside): it stores what L already holds (an enumerator copied whole, then its
                // `current` again piece by piece: BattleShadowCastSystem.Dispose); a zero stored into a piece of L while L is still
                // default (nothing names it on any path from the entry: the zeroing IL2CPP kept of a `T? x` slot, UgFieldManager.
                // CheckWall) stores what L already holds too
                // (a ref to L kept in another local could read it unnamed: then only the in-block rule as before)
                var aliased = graph.Instructions.Any(i => i.OpCode != OpCode.Call && i.OpCode != OpCode.CallVoid
                    && i.Operands.Any(o => o is AddressOf a && Mentions(a, local)));
                // else dead when, on every path on (this block, then - with no exception handlers in the method - its successors),
                // L is wholly re-initialised before anything else names it, or the method ends
                var dead = RedundantPieceCopy(block, index, store)
                    || NextUseReinitialises(block, index + 1, local, localType, PieceStore, noHandlers && !aliased, new HashSet<Block>());
                if (!dead && !aliased && ZeroIntoDefault(graph, block, index, local, PieceStore, noHandlers))
                {
                    // L is read later: the zeroing says it whole - `L = default` (once: a later zero piece after it just goes)
                    if (!block.Instructions.Take(index).Any(i => i is { OpCode: OpCode.Move, Operands: [LocalVariable reset, DefaultStructValue] } && ReferenceEquals(reset, local)))
                    {
                        block.Instructions[index].OpCode = OpCode.Move;
                        block.Instructions[index].SetOperands(local, new DefaultStructValue(localType));
                        block.Instructions[index].NativeWriteSize = 0;
                        count++;
                        continue;
                    }
                    dead = true;
                }
                if (!dead) continue;
                if (Drop(block, index)) index--;
                count++;
            }
        }
        return count;
    }

    // the next instruction naming L, on every path from (block, from): a whole re-initialisation (`L = w` with w not naming L, or a
    // constructor of L's own type called on &L); other piece stores of L are skipped; a path that ends names nothing. Successor
    // blocks are followed only with no exception handlers in the method (an exceptional edge is not in the graph)
    private static bool NextUseReinitialises(Block block, int from, LocalVariable local, TypeAnalysisContext localType,
        Func<Instruction, FieldReference?> pieceStore, bool followSuccessors, HashSet<Block> seen)
    {
        for (var next = from; next < block.Instructions.Count; next++)
        {
            var later = block.Instructions[next];
            if (!later.Operands.Any(o => Mentions(o, local))) continue;
            if (pieceStore(later) is { } other && ReferenceEquals(other.Local, local)) continue;
            if (later is { OpCode: OpCode.Move, Operands: [LocalVariable whole, var w] } && ReferenceEquals(whole, local) && !Mentions(w, local)) return true;
            return later.OpCode == OpCode.CallVoid && later.Operands.Count >= 2 && later.Operands[0] is MethodAnalysisContext { Name: ".ctor", IsStatic: false } ctor
                && later.Operands[1] is AddressOf { Target: LocalVariable receiver } && ReferenceEquals(receiver, local)
                && !later.Operands.Skip(2).Any(o => Mentions(o, local)) && ctor.DeclaringType is { } ctorOwner
                && (TrivialConstructorRecovery.SameType(ctorOwner, localType)
                    || localType is GenericInstanceTypeAnalysisContext g && TrivialConstructorRecovery.SameType(ctorOwner is GenericInstanceTypeAnalysisContext c ? c.GenericType : ctorOwner, g.GenericType));
        }
        if (!followSuccessors) return false;
        // the block ends without a Return/Throw only into successors; a Return / Throw that does not name L ends the path
        if (block.Instructions.LastOrDefault() is { OpCode: OpCode.Return or OpCode.Throw }) return true;
        if (block.Successors.Count == 0) return false;
        foreach (var successor in block.Successors)
            if (seen.Add(successor) && !NextUseReinitialises(successor, 0, local, localType, pieceStore, true, seen)) return false;
        return true;
    }

    // a zero piece store into L where no instruction on any path from the method's entry to it names L except other zero piece stores
    // of L or `L = default`: L still holds its default (the IL declares its locals zero-initialised)
    private static bool ZeroIntoDefault(ISILControlFlowGraph graph, Block block, int index, LocalVariable local,
        Func<Instruction, FieldReference?> pieceStore, bool noHandlers)
    {
        static bool Zero(IOperand o) => o is Immediate { Value: 0 } || o is FloatLiteral f && BitConverter.SingleToInt32Bits(f.Value) == 0;
        // a zero stored whole into the piece, or passed to the piece's exact setter (set_x(&L.value, 0))
        bool ZeroPiece(Instruction i) => pieceStore(i) is { } p && ReferenceEquals(p.Local, local)
            && (i is { OpCode: OpCode.Move, Operands: [_, var stored] } && Zero(stored) || i is { OpCode: OpCode.CallVoid, Operands: [_, _, var set] } && Zero(set));
        if (!noHandlers || !ZeroPiece(block.Instructions[index])) return false;
        bool Harmless(Instruction i) => !i.Operands.Any(o => Mentions(o, local))
            || ZeroPiece(i)
            || i is { OpCode: OpCode.Move, Operands: [LocalVariable reset, DefaultStructValue] } && ReferenceEquals(reset, local);
        if (!block.Instructions.Take(index).All(Harmless)) return false;
        var seen = new HashSet<Block>();
        var work = new Stack<Block>(block.Predecessors);
        while (work.Count > 0)
        {
            var b = work.Pop();
            if (!seen.Add(b)) continue;
            // a loop back to the store's own block: everything in it runs before the store again
            if (!b.Instructions.All(Harmless)) return false;
            foreach (var p in b.Predecessors) work.Push(p);
        }
        return true;
    }

    // (r2) Mono's System.Core `Enumerable.Empty<T>() { return EmptyEnumerable<T>.Instance; }` inlined: the read of the internal
    // EmptyEnumerable<T>.Instance (a cached T[0]; CoreCLR has no such type - MissingFieldException / TypeLoad) is the public
    // Enumerable.Empty<T>() the source called (the player's returns Array.Empty<T>(), a cached T[0] as well, so `(byte[])
    // Enumerable.Empty<byte>()` in PiaPluginSession.CreateSessionSetting..ctor still casts)
    private static int EmptyEnumerableReads(MethodAnalysisContext method, ISILControlFlowGraph graph)
    {
        var count = 0;
        MethodAnalysisContext? empty = null;
        var casts = new List<(Instruction Call, Instruction Cast)>();
        foreach (var instruction in graph.Instructions.ToList())
        {
            if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable target, FieldReference { Field: { IsStatic: true, Name: "Instance" } field }] }
                || field.DeclaringType is not GenericInstanceTypeAnalysisContext { GenericType.FullName: "System.Linq.EmptyEnumerable`1", GenericArguments: [var element] }
                || target.Type is not SzArrayTypeAnalysisContext { ElementType: var targetElement } || !TrivialConstructorRecovery.SameType(targetElement, element)) continue;
            empty ??= method.AppContext.AllTypes.FirstOrDefault(t => t.FullName == "System.Linq.Enumerable")?.Methods
                .FirstOrDefault(m => m is { Name: "Empty", IsStatic: true } && m.GenericParameters.Count == 1 && m.Parameters.Count == 0);
            if (empty == null) return count;
            // `(T[])Enumerable.Empty<T>()`: the call returns IEnumerable<T>, the local is the array
            var call = new ConcreteGenericMethodAnalysisContext(empty, [], [element]);
            var name = "empty_enumerable_" + method.Locals.Count;
            var result = new LocalVariable(name, new Register(null, name), call.ReturnType);
            method.Locals.Add(result);
            casts.Add((instruction, new Instruction(instruction.Index, OpCode.CastClass, target, target.Type, result)));
            instruction.OpCode = OpCode.Call;
            instruction.SetOperands(call, result);
            instruction.NativeReadSize = 0;
            count++;
        }
        foreach (var (call, cast) in casts)
            foreach (var block in graph.Blocks)
                if (block.Instructions.IndexOf(call) is var at and >= 0) { block.Instructions.Insert(at + 1, cast); break; }
        return count;
    }

    // removes the instruction (true), or - the block's last one - makes it a Nop (false): an emptied block lost its branch target
    // ("Branch target block not in cfg": UgFieldManager.GetWallGridPos' `return null` arm)
    private static bool Drop(Block block, int index)
    {
        if (block.Instructions.Count > 1) { block.Instructions.RemoveAt(index); return true; }
        var only = block.Instructions[index];
        only.OpCode = OpCode.Nop; only.SetOperands(); only.NativeReadSize = 0; only.NativeWriteSize = 0;
        return false;
    }

    // `V = R.chain` into a local nothing else names, where the chain goes through an unmappable foreign field and cannot throw: its
    // root is `this` or a struct value local and every link after the root a field of a struct (a dead read of the inlined
    // Playable handle: PokemonPlayable.CreatePlayables' `_mixer.m_Handle.m_Handle`) - removed
    private static int DeadUnmappableReads(MethodAnalysisContext method, Catalog catalog, ISILControlFlowGraph graph)
    {
        var count = 0;
        foreach (var block in graph.Blocks)
            for (var index = 0; index < block.Instructions.Count; index++)
            {
                if (block.Instructions[index] is not { OpCode: OpCode.Move, Operands: [LocalVariable { IsThis: false, ParameterIndex: < 0 } target, FieldReference read] }
                    || Chain(read) is not { } chain || !chain.Any(link => Foreign(method, link.Field) && !catalog.Getters.ContainsKey(Declared(link.Field)))
                    || chain.Any(link => link.Field.IsStatic) || !(read.Local.IsThis || read.Local.Type is { IsValueType: true })
                    || chain.Skip(1).Any(link => link.Field.DeclaringType is not { IsValueType: true })
                    || graph.Instructions.Count(i => i.Operands.Any(o => Mentions(o, target))) != 1) continue;
                if (Drop(block, index)) index--;
                count++;
            }
        return count;
    }

    // `L.f = x` then, later in the block with nothing between naming L or redefining x, `Box T, &L` where f is L's field at offset 0
    // of type T: the box reads exactly f (the native code boxed the int it had just stored into a stack slot that a Nullable<int>
    // local shares: BoxSearchDescription.Apply) - it boxes x
    private static int BoxedPieceValues(MethodAnalysisContext method, Catalog catalog, ISILControlFlowGraph graph, Func<Instruction, FieldReference?> pieceStore)
    {
        var count = 0;
        foreach (var block in graph.Blocks)
            for (var index = 0; index < block.Instructions.Count; index++)
            {
                if (block.Instructions[index] is not { OpCode: OpCode.Box, Operands: [_, TypeAnalysisContext boxed, AddressOf { Target: LocalVariable { Type: { IsValueType: true } localType } local }] } box
                    || TrivialConstructorRecovery.SameType(localType, boxed)) continue;
                for (var back = index - 1; back >= 0; back--)
                {
                    var earlier = block.Instructions[back];
                    if (!earlier.Operands.Any(o => Mentions(o, local))) continue;
                    if (earlier is { OpCode: OpCode.Move, Operands: [FieldReference { Parent: null, Offset: 0 } piece, var value and (Immediate or LocalVariable)] }
                        && ReferenceEquals(piece.Local, local) && pieceStore(earlier) != null && !piece.Field.IsStatic
                        && Foreign(method, piece.Field) && !Writable(catalog, piece.Field)
                        && TrivialConstructorRecovery.SameType(piece.Field.FieldType, boxed)
                        && (value is not LocalVariable v || !block.Instructions.Skip(back + 1).Take(index - back - 1).Any(i => ReferenceEquals(i.Destination, v))))
                    {
                        box.SetOperand(2, value);
                        count++;
                    }
                    break;
                }
            }
        return count;
    }

    private static bool RedundantPieceCopy(Block block, int index, FieldReference store)
    {
        if (block.Instructions[index] is not { OpCode: OpCode.Move, Operands: [_, FieldReference source] } || Chain(store) is not { } to
            || Chain(source) is not { } from || from.Count != to.Count || source.Local is not { } other || ReferenceEquals(other, store.Local)
            || !from.Zip(to).All(p => ReferenceEquals(Declared(p.First.Field), Declared(p.Second.Field)))) return false;
        bool Copy(Instruction i) => i is { OpCode: OpCode.Move, Operands: [FieldReference a, FieldReference b] } && ReferenceEquals(a.Local, store.Local)
            && ReferenceEquals(b.Local, other) && Chain(a) is { } ca && Chain(b) is { } cb && ca.Count == cb.Count
            && ca.Zip(cb).All(p => ReferenceEquals(Declared(p.First.Field), Declared(p.Second.Field)));
        for (var back = index - 1; back >= 0; back--)
        {
            var earlier = block.Instructions[back];
            if (earlier is { OpCode: OpCode.Move, Operands: [LocalVariable whole, LocalVariable copied] } && ReferenceEquals(whole, store.Local) && ReferenceEquals(copied, other))
                return TrivialConstructorRecovery.SameType(whole.Type, copied.Type);
            if (Copy(earlier)) continue;
            if (earlier.Operands.Any(o => Mentions(o, store.Local) || Mentions(o, other))) return false;
        }
        return false;
    }

    // a link a store can go through as it is (public) or through an exact setter (get/modify/set when it is not the leaf)
    private static bool Writable(Catalog catalog, FieldAnalysisContext field)
    {
        var declared = Declared(field);
        return (declared.Attributes & FieldAttributes.FieldAccessMask) == FieldAttributes.Public || catalog.Setters.ContainsKey(declared);
    }

    private static bool Mentions(IOperand? operand, LocalVariable local) => operand switch
    {
        null => false,
        LocalVariable l => ReferenceEquals(l, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Mentions(f.Parent, local),
        AddressOf a => Mentions(a.Target, local),
        MemoryOperand m => m.Base != null && Mentions(m.Base, local) || m.Index != null && Mentions(m.Index, local),
        ArrayAccess a => ReferenceEquals(a.Array, local) || Mentions(a.Index, local),
        ArrayLength a => ReferenceEquals(a.Array, local),
        PointerAccess p => ReferenceEquals(p.Base, local) || Mentions(p.Index, local),
        _ => false
    };

    // `a.F = b.F` where F is the only instance field of its struct S (player and dump; DateTime.dateData, Playable.m_Handle) and both
    // holders are S: the whole value `a = b` (an S local, an S-typed field, or *p for an S& local)
    private static bool SoleFieldCopy(MethodAnalysisContext method, Catalog catalog, Instruction instruction)
    {
        if (catalog.Sole.Count == 0 || instruction is not { OpCode: OpCode.Move, Operands: [FieldReference destination, FieldReference source] }) return false;
        var field = Declared(destination.Field);
        if (!ReferenceEquals(field, Declared(source.Field)) || !catalog.Sole.Contains(field) || !Foreign(method, destination.Field)
            || field.DeclaringType is not { } owner || owner.GenericParameters.Count > 0) return false;
        if (Container(destination, owner) is not { } to || Container(source, owner) is not { } from) return false;
        instruction.SetOperands(to, from);
        instruction.NativeWriteSize = 0;
        instruction.NativeReadSize = 0;
        return true;
    }

    private static IOperand? Container(FieldReference access, TypeAnalysisContext owner)
    {
        if (access.Field.IsStatic) return null;
        if (access.Parent != null) return TrivialConstructorRecovery.SameType(access.Parent.Field.FieldType, owner) ? access.Parent : null;
        if (access.Local?.Type is ByRefTypeAnalysisContext { ElementType: { } element })
            return TrivialConstructorRecovery.SameType(element, owner) ? new MemoryOperand(access.Local) : null;
        return access.Local?.Type != null && !access.Local.IsThis && TrivialConstructorRecovery.SameType(access.Local.Type, owner) ? access.Local : null;
    }

    // `d = String.CreateString(null, args)` (IL2CPP's form of `new string(args)`, Mono binding the string constructors to
    // CreateString): `d = new string(args)` - Newobj d, String + the constructor call the IL emitter fuses into one newobj
    private static bool StringConstructor(Catalog catalog, Block block, int index, Instruction instruction)
    {
        if (catalog.StringConstructors.Count == 0 || instruction.OpCode != OpCode.Call || instruction.Operands.Count < 3
            || instruction.Operands[0] is not MethodAnalysisContext target || !catalog.StringConstructors.TryGetValue(target, out var ctor)
            || instruction.Operands[1] is not LocalVariable destination || ctor.DeclaringType is not { } stringType) return false;
        var arguments = instruction.Operands.Skip(3).Take(ctor.Parameters.Count).ToList();
        if (arguments.Count != ctor.Parameters.Count) return false;
        instruction.OpCode = OpCode.Newobj;
        instruction.SetOperands(destination, stringType);
        var call = new Instruction(instruction.Index, OpCode.CallVoid, [ctor, destination, .. arguments]);
        block.Instructions.Insert(index + 1, call);
        return true;
    }

    // (r2) for other passes: operand `slot` of `instruction` is the `this` of a struct method of `structType` the player's class library
    // proves never writes its receiver (a copy of the receiver gives the same result)
    internal static bool NeverWritesReceiver(MethodAnalysisContext method, Instruction instruction, int slot, TypeAnalysisContext structType)
        => !Disabled && ReadonlyReceiver(Get(method.AppContext), instruction, slot, structType);

    // operand `slot` is the `this` of a call to a readonly method of the addressed struct's own type
    private static bool ReadonlyReceiver(Catalog catalog, Instruction instruction, int slot, TypeAnalysisContext structType)
    {
        if (catalog.Readonly.Count == 0) return false;
        var receiverSlot = instruction.OpCode switch { OpCode.Call => 2, OpCode.CallVoid => 1, _ => -1 };
        if (slot != receiverSlot || instruction.Operands[0] is not MethodAnalysisContext target || target.IsStatic) return false;
        var declared = target is ConcreteGenericMethodAnalysisContext concrete ? concrete.BaseMethodContext : target;
        if (declared.DeclaringType is not { IsValueType: true } owner || declared.GenericParameters.Count != 0
            || !TrivialConstructorRecovery.SameType(owner, structType is GenericInstanceTypeAnalysisContext g ? g.GenericType : structType)) return false;
        return catalog.Readonly.Contains(owner.FullName + "::" + declared.Name + "(" + string.Join(",", declared.Parameters.Select(p => p.ParameterType.FullName)) + ")");
    }

    // the chain from the root link down to the leaf
    private static List<FieldReference>? Chain(FieldReference leaf)
    {
        var links = new List<FieldReference>();
        var seen = new HashSet<FieldReference>();
        for (var current = leaf; current != null; current = current.Parent)
        {
            if (!seen.Add(current)) return null;
            links.Add(current);
        }
        links.Reverse();
        return links;
    }

    private static FieldAnalysisContext Declared(FieldAnalysisContext field) => field is ConcreteGenericFieldAnalysisContext concrete ? concrete.BaseFieldContext : field;

    // a field the player cannot reach that this pass cannot map either: the chain is left as it is
    private static bool Foreign(MethodAnalysisContext method, FieldAnalysisContext field)
        => Declared(field).DeclaringType is { } owner && !ReferenceEquals(owner.DeclaringAssembly, method.DeclaringType?.DeclaringAssembly);

    private static int OutermostMapped(MethodAnalysisContext method, Dictionary<FieldAnalysisContext, MethodAnalysisContext> map, List<FieldReference> chain)
    {
        for (var i = 0; i < chain.Count; i++)
            if (map.ContainsKey(Declared(chain[i].Field)) && Foreign(method, chain[i].Field)) return i;
        return -1;
    }

    // the accessor for link `at` of the chain, its call operands (receiver) and the temp's type; null when the holder is not the owner
    private static (MethodAnalysisContext Target, IOperand? Receiver, TypeAnalysisContext ValueType)? Accessor(
        MethodAnalysisContext method, MethodAnalysisContext accessor, List<FieldReference> chain, int at)
    {
        var link = chain[at];
        var declared = Declared(link.Field);
        if (declared.DeclaringType is not { } owner) return null;
        if (declared.IsStatic)
        {
            if (owner.GenericParameters.Count > 0) return null;
            return (accessor, null, declared.FieldType);
        }
        TypeAnalysisContext? holder;
        LocalVariable? byRefRoot = null;
        if (at > 0) holder = chain[at - 1].Field.FieldType;
        else
        {
            if (link.Local == null) return null;
            holder = link.Local.Type;
            if (holder is ByRefTypeAnalysisContext { ElementType: { } element }) { holder = element; byRefRoot = link.Local; }
        }
        if (holder == null) return null;
        MethodAnalysisContext target = accessor;
        var valueType = declared.FieldType;
        if (owner.GenericParameters.Count > 0)
        {
            var instance = FindInstance(holder, owner);
            if (instance == null) return null;
            target = new ConcreteGenericMethodAnalysisContext(accessor, instance.GenericArguments, []);
            valueType = GenericInstantiation.Instantiate(declared.FieldType, instance.GenericArguments, []);
        }
        else if (!Derives(holder, owner)) return null;
        IOperand receiver;
        if (at > 0)
        {
            var parent = chain[at - 1];
            receiver = owner.IsValueType ? new AddressOf(parent) : parent;
        }
        else if (owner.IsValueType) receiver = byRefRoot != null ? link.Local : link.Local.IsThis ? link.Local : new AddressOf(link.Local);
        else
        {
            if (byRefRoot != null) return null;   // a class reference held by ref: not a receiver as it is
            receiver = link.Local;
        }
        return (target, receiver, valueType);
    }

    private static GenericInstanceTypeAnalysisContext? FindInstance(TypeAnalysisContext? type, TypeAnalysisContext owner)
    {
        for (var depth = 0; type != null && depth < 16; depth++)
        {
            if (type is GenericInstanceTypeAnalysisContext instance && TrivialConstructorRecovery.SameType(instance.GenericType, owner)) return instance;
            if (owner.IsValueType) return null;
            type = type.BaseType;
        }
        return null;
    }

    private static bool Derives(TypeAnalysisContext? type, TypeAnalysisContext owner)
    {
        for (var depth = 0; type != null && depth < 32; depth++)
        {
            if (TrivialConstructorRecovery.SameType(type, owner)) return true;
            if (owner.IsValueType) return false;
            type = type.BaseType;
        }
        return false;
    }

    private static LocalVariable Temp(MethodAnalysisContext method, TypeAnalysisContext type)
    {
        var name = "engine_field_" + method.Locals.Count;
        var local = new LocalVariable(name, new Register(null, name), type);
        method.Locals.Add(local);
        return local;
    }

    // the links below `at` re-rooted on the temp (each keeps its own field and offset)
    private static IOperand Rebase(List<FieldReference> chain, int at, LocalVariable temp)
    {
        IOperand current = temp;
        FieldReference? parent = null;
        for (var i = at + 1; i < chain.Count; i++)
        {
            var link = new FieldReference(chain[i].Field, temp, chain[i].Offset) { Parent = parent };
            parent = link; current = link;
        }
        return current;
    }

    // every link below `at` must be reachable as it is (public, or the game's own) - else the access would stay broken anyway
    private static bool RestAccessible(MethodAnalysisContext method, Catalog catalog, List<FieldReference> chain, int at)
        => Accessible(method, chain, at + 1, chain.Count);

    private static bool Accessible(MethodAnalysisContext method, List<FieldReference> chain, int from, int to)
    {
        for (var i = from; i < to; i++)
        {
            var declared = Declared(chain[i].Field);
            if (!Foreign(method, chain[i].Field)) continue;
            if ((declared.Attributes & FieldAttributes.FieldAccessMask) == FieldAttributes.Public) continue;
            return false;
        }
        return true;
    }

    private static IOperand? Read(MethodAnalysisContext method, Catalog catalog, FieldReference read, Instruction instruction, List<Instruction> before)
    {
        if (Chain(read) is not { } chain) return null;
        var at = OutermostMapped(method, catalog.Getters, chain);
        if (at < 0 || !Accessible(method, chain, 0, at)) return null;
        // links below a mapped one that are themselves mapped: resolved one after another on the temps
        var pending = new List<Instruction>();
        IOperand result = read;
        while (at >= 0)
        {
            if (Accessor(method, catalog.Getters[Declared(chain[at].Field)], chain, at) is not { } call) return null;
            var temp = Temp(method, call.ValueType);
            pending.Add(call.Receiver == null
                ? new Instruction(instruction.Index, OpCode.Call, call.Target, temp)
                : new Instruction(instruction.Index, OpCode.Call, call.Target, temp, call.Receiver));
            result = Rebase(chain, at, temp);
            if (result is not FieldReference rest) break;
            chain = Chain(rest)!;
            at = OutermostMapped(method, catalog.Getters, chain);
            if (!Accessible(method, chain, 0, at < 0 ? chain.Count : at)) return null;
        }
        before.AddRange(pending);
        return result;
    }

    private static bool Write(MethodAnalysisContext method, Catalog catalog, FieldReference write, Instruction instruction, int slot,
        List<Instruction> before, List<Instruction> after)
    {
        if (Chain(write) is not { } chain) return false;
        var leaf = chain.Count - 1;
        // the outermost link that is the player's business: a mapped setter for the leaf, or a getter + setter pair above it
        var at = -1;
        for (var i = 0; i < chain.Count; i++)
        {
            if (!Foreign(method, chain[i].Field)) continue;
            var declared = Declared(chain[i].Field);
            if (catalog.Setters.ContainsKey(declared) && (i == leaf || catalog.Getters.ContainsKey(declared))) { at = i; break; }
            if ((declared.Attributes & FieldAttributes.FieldAccessMask) != FieldAttributes.Public) return false;   // unmapped private link
        }
        if (at < 0 || !RestAccessible(method, catalog, chain, at)) return false;
        var declaredAt = Declared(chain[at].Field);
        if (Accessor(method, catalog.Setters[declaredAt], chain, at) is not { } set) return false;
        if (at == leaf)
        {
            if (instruction.OpCode == OpCode.Move && instruction.Operands is [_, LocalVariable value] && value.Type != null)
            {
                instruction.OpCode = OpCode.CallVoid;
                instruction.SetOperands(set.Receiver == null ? [set.Target, value] : [set.Target, set.Receiver, value]);
                instruction.NativeWriteSize = 0;
                return true;
            }
            var temp = Temp(method, set.ValueType);
            instruction.SetOperand(slot, temp);
            instruction.NativeWriteSize = 0;
            after.Add(set.Receiver == null
                ? new Instruction(instruction.Index, OpCode.CallVoid, set.Target, temp)
                : new Instruction(instruction.Index, OpCode.CallVoid, set.Target, set.Receiver, temp));
            return true;
        }
        if (Accessor(method, catalog.Getters[declaredAt], chain, at) is not { } get) return false;
        var copy = Temp(method, get.ValueType);
        before.Add(get.Receiver == null
            ? new Instruction(instruction.Index, OpCode.Call, get.Target, copy)
            : new Instruction(instruction.Index, OpCode.Call, get.Target, copy, get.Receiver));
        instruction.SetOperand(slot, Rebase(chain, at, copy));
        instruction.NativeWriteSize = 0;
        after.Add(set.Receiver == null
            ? new Instruction(instruction.Index, OpCode.CallVoid, set.Target, copy)
            : new Instruction(instruction.Index, OpCode.CallVoid, set.Target, set.Receiver, copy));
        return true;
    }

    // &R.F[.g] handed to an instruction (a struct method's receiver, a ref argument): copy in, the instruction on the copy, copy out
    private static IOperand? Address(MethodAnalysisContext method, Catalog catalog, FieldReference addressed, Instruction instruction,
        int slot, List<Instruction> before, List<Instruction> after)
    {
        if (Chain(addressed) is not { } chain) return null;
        // the receiver of a struct method that never writes it (efmap `readonly`: Rect.get_width on RawImage.m_UVRect): the call on
        // a copy is the same call - copy in, nothing to copy out
        if (ReadonlyReceiver(catalog, instruction, slot, chain[^1].Field.FieldType))
        {
            var mapped = OutermostMapped(method, catalog.Getters, chain);
            if (mapped >= 0 && Accessible(method, chain, 0, mapped) && RestAccessible(method, catalog, chain, mapped)
                && Accessor(method, catalog.Getters[Declared(chain[mapped].Field)], chain, mapped) is { } read)
            {
                var snapshot = Temp(method, read.ValueType);
                before.Add(read.Receiver == null
                    ? new Instruction(instruction.Index, OpCode.Call, read.Target, snapshot)
                    : new Instruction(instruction.Index, OpCode.Call, read.Target, snapshot, read.Receiver));
                return new AddressOf(Rebase(chain, mapped, snapshot));
            }
        }
        var at = -1;
        for (var i = 0; i < chain.Count; i++)
        {
            if (!Foreign(method, chain[i].Field)) continue;
            var declared = Declared(chain[i].Field);
            if (catalog.Getters.ContainsKey(declared) && catalog.Setters.ContainsKey(declared)) { at = i; break; }
            if ((declared.Attributes & FieldAttributes.FieldAccessMask) != FieldAttributes.Public) return null;
        }
        if (at < 0 || !RestAccessible(method, catalog, chain, at)) return null;
        var declaredAt = Declared(chain[at].Field);
        if (Accessor(method, catalog.Getters[declaredAt], chain, at) is not { } get
            || Accessor(method, catalog.Setters[declaredAt], chain, at) is not { } set) return null;
        var copy = Temp(method, get.ValueType);
        before.Add(get.Receiver == null
            ? new Instruction(instruction.Index, OpCode.Call, get.Target, copy)
            : new Instruction(instruction.Index, OpCode.Call, get.Target, copy, get.Receiver));
        after.Add(set.Receiver == null
            ? new Instruction(instruction.Index, OpCode.CallVoid, set.Target, copy)
            : new Instruction(instruction.Index, OpCode.CallVoid, set.Target, set.Receiver, copy));
        return new AddressOf(Rebase(chain, at, copy));
    }
}
