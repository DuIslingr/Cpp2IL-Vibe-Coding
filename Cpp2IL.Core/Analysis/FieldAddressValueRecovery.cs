using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) A field ADDRESS kept as a value: `ref SaveBoxData GetBoxData() => ref instance._saveData.boxData`
// (add x0, x0, #0x70; ret), or `ref float a = cond ? ref this.f : ref path.g; x = a` (two adds, a csel, one load).
// After SSA they are `A = obj + off` locals, merged by copies, read/written through [A]. When every value in such a
// copy-connected set is an exact field start of a reference-type object (one field type for all), and every use is a
// full-width load/store through it, another member of the set, or the method's `ref` return, the adds become
// `A = &obj.field` (ldflda) and the set is typed `ref T`. Anything else leaves the arithmetic as it was.
public static class FieldAddressValueRecovery
{
    // (BDSP fork) an address inside a struct field: the scalar leaf (Vector3.y of this._pos) that STARTS exactly there
    // (`x = cond ? this.a.x : this.b.x` selects between such addresses); the set's uses then prove the width
    private static FieldReference? LeafAt(TypeAnalysisContext owner, LocalVariable root, long offset, MethodAnalysisContext method)
    {
        foreach (var width in new[] { 4, 8, 2, 1 })
        {
            if (NestedFieldAccess.FindAddress(owner, root, offset, width, method) is not { } leaf || leaf.Parent == null) continue;
            long start = 0;
            for (var level = leaf; level != null; level = level.Parent) start += level.Offset;
            var type = leaf.Field.FieldType.IsEnumType ? leaf.Field.FieldType.EnumUnderlyingType : leaf.Field.FieldType;
            if (start != offset || type == null || !TypeSizes.IsScalarValueType(type) || TypeSizes.UnboxedSize(type, 8) != width) continue;
            return leaf;
        }
        return null;
    }

    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var defs = graph.Instructions.Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.ToList());
        // field address candidates, per add instruction (a select lowers to `a = this+0x40; if (c) a = b`: a local may have
        // several definitions, each a candidate add or a copy of another member)
        var cands = new Dictionary<Instruction, (FieldReference Field, FieldReference? Leaf)>();
        var sinks = new List<(Instruction Copy, FieldReference Field, FieldReference? Leaf)>();
        var folded = false;
        foreach (var add in graph.Instructions)
        {
            // (BDSP gap-classmeta) an address inside Il2CppClass::static_fields: the static field starting exactly there (ldsflda).
            // The storage pointer is one constant per class, so how often the local holding it is (re)loaded does not matter.
            if (add is { OpCode: OpCode.Add, NativeArithmeticSize: 8 or 0, NativeReadSize: 0, NativeWriteSize: 0, Operands: [LocalVariable, LocalVariable { Type: StaticFieldStorageTypeAnalysisContext storageType } storageLocal,
                    Immediate { Value: >= 0 and <= int.MaxValue } staticOffset] })
            {
                if (StaticFieldStorageRecovery.FieldAt(storageType.OwnerType, storageLocal, staticOffset.Value) is { } staticField)
                    cands[add] = (staticField, null);
                // (gap-memory r23) or a scalar leaf INSIDE a static struct field starting exactly there (UnionRoomManager.GetStartPos:
                // `p = netType == 0 ? &UnionWork.startPos : &UnionWork.startPosGlobal` read as x / y / z, the z addresses of both
                // arms merged into one local): as a leaf candidate, the set's uses prove the width
                else
                    foreach (var width in new[] { 4, 8, 2, 1 })
                        if (MetadataResolver.StaticStructInterior(storageType.OwnerType, storageLocal, staticOffset.Value, width, method) is { } interior
                            && LeafStart(interior) == staticOffset.Value
                            && (interior.Field.FieldType.IsEnumType ? interior.Field.FieldType.EnumUnderlyingType : interior.Field.FieldType) is { } interiorType
                            && TypeSizes.IsScalarValueType(interiorType) && TypeSizes.UnboxedSize(interiorType, 8) == width)
                        { cands[add] = (null!, interior); break; }
                continue;
            }
            // ... and the storage pointer itself kept as a `ref` value: the address of the static field at offset 0 (ref
            // _isCrossMode passed to a call: the static_fields load or a copy of it into a ref-typed local)
            // (gap-memory r18) also into a still untyped local (SceneDatabase.GetAssetBundleName: `p = IsNullOrEmpty(prop.name) ?
            // &String.Empty : &prop.name; return *p` - the storage pointer and a field add merged into one local); the set's uses
            // below still have to be full-width accesses through it
            if (add is { OpCode: OpCode.Move, NativeWriteSize: 0, Operands: [LocalVariable { Type: ByRefTypeAnalysisContext or null } refLocal, var pointerSource] }
                && (pointerSource is LocalVariable { Type: StaticFieldStorageTypeAnalysisContext storageAtZero } atZero
                        && StaticFieldStorageRecovery.FieldAt(storageAtZero.OwnerType, atZero, 0) is { } copiedField
                        && (cands[add] = (copiedField, null)) is var _
                    || add.NativeReadSize == 8 && pointerSource is MemoryOperand { Base: LocalVariable { Type: RuntimeClassTypeAnalysisContext { RepresentedType: var staticOwner } } klassAtZero, Index: null, Scale: 0 } storageRead
                        && storageRead.Addend == RuntimeMetadataLayout.For(method).StaticFields
                        && StaticFieldStorageRecovery.FieldAt(staticOwner, refLocal, 0) is { } loadedField
                        && (cands[add] = (new FieldReference(loadedField.Field, klassAtZero, 0), null)) is var _)) continue;
            // (gap-memory r22) the address of a struct LOCAL selected with a field address (BTL_SEQ_FUNC_DEF_CameraMoveRelativePoke:
            // `x9 = flag ? &vec : &camera.m_target; ldr w9, [x9]` - the frame Vector3 or the field's): as a member, its first scalar
            // leaf (the set then takes the leaves: vec.x / m_target.x)
            if (add is { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0, Operands: [LocalVariable { Type: null or ByRefTypeAnalysisContext }, AddressOf { Target: LocalVariable { Type: { IsValueType: true, IsEnumType: false } structType } addressed }] }
                && !TypeSizes.IsScalarValueType(structType) && !structType.HasAnyGenericParameters())
            {
                foreach (var width in new[] { 4, 8, 2, 1 })
                    if (NestedFieldAccess.Find(structType, addressed, 0, width, method) is { Parent: null, Offset: 0 } first
                        && (first.Field.FieldType.IsEnumType ? first.Field.FieldType.EnumUnderlyingType : first.Field.FieldType) is { } firstType
                        && TypeSizes.IsScalarValueType(firstType) && TypeSizes.UnboxedSize(firstType, 8) == width)
                    { cands[add] = (null!, first); break; }
                continue;
            }
            // (gap-dispatch) `p = this + 0x20; q = p + 0xC` (an inner field of a struct field, the outer address untyped and defined
            // once): q is one add of the chain's root - `this` or a root defined once, so it holds the same object at both adds
            LocalVariable? local = null, root = null; var offset = default(Immediate);
            if (add is { OpCode: OpCode.Add, NativeArithmeticSize: 8, Operands: [LocalVariable addLocal, LocalVariable addRoot, Immediate { Value: > 0 and <= int.MaxValue } addOffset] })
            {
                (local, root, offset) = (addLocal, addRoot, addOffset);
                if (addRoot.Type == null && defs.TryGetValue(addRoot, out var innerDefs)
                    && innerDefs is [{ OpCode: OpCode.Add, NativeArithmeticSize: 8, Operands: [_, LocalVariable innerRoot, Immediate { Value: > 0 and <= int.MaxValue } innerOffset] }]
                    && innerRoot.Type is { IsValueType: false } && (innerRoot.IsThis && !defs.ContainsKey(innerRoot) || defs.GetValueOrDefault(innerRoot)?.Count == 1)
                    && addOffset.Value + innerOffset.Value <= int.MaxValue)
                { root = innerRoot; offset = new Immediate(addOffset.Value + innerOffset.Value); folded = true; }
            }
            if (local == null || root == null
                || root.Type is not { IsValueType: false } owner || owner is SzArrayTypeAnalysisContext or ByRefTypeAnalysisContext
                    or PointerTypeAnalysisContext or RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext
                // (BDSP fork 2026-12-02) a root with several definitions (`grid = null; ... grid = GetComponent<>()`) only where
                // it is proven non-null at the add (ldflda dereferences the value it has there)
                || defs.TryGetValue(root, out var rootDefs) && rootDefs.Count != 1 && !NonNullAt(root, add, graph, defs)
                    && !FaultsFirstThroughAddress(add, graph)) continue;
            // (BDSP fork 2026-12-02) a generic class's own body, recovered from one instantiation's code
            // (TaskValueControl<TValue>.OnDispose at TaskValueControl<float>'s address: Mem.Del(ref _onUpdate) passes this+0x78):
            // the field every instantiation registered at this address has at that offset, as the definition's field
            if (owner.HasAnyGenericParameters())
            {
                if (OpenGenericFieldAt(method, owner, offset.Value) is { } open
                    && !(NullTested(root, graph) && !NonNullAt(root, add, graph, defs)))
                    cands[add] = (new FieldReference(open, root, (int)offset.Value), null);
                continue;
            }
            // already typed `ref T` (a ref return): the (possibly nested) field of exactly T at that offset
            var field = local.Type is ByRefTypeAnalysisContext { ElementType: { } wanted }
                && NestedFieldAccess.FindAddress(owner, root, offset.Value, (int)(wanted.IsValueType ? TypeSizes.UnboxedSize(wanted, 8) : 8), method) is { } nested
                && TrivialConstructorRecovery.SameType(nested.Field.FieldType, wanted)
                ? nested : FieldAt(owner, root, offset.Value, method) ?? LeafAt(owner, root, offset.Value, method);
            // (BDSP fork 2026-12-02) ldflda dereferences its object where the native add does not: `p = data + 0x20` computed
            // BEFORE `if (data != null)` (Array.Find's result) must not become ldflda there - only for a root that is
            // provably non-null at the add (this, a new object, or one this block already dereferenced) when the method itself
            // tests it against null (the native code expects a null there)
            if (field != null && NullTested(root, graph) && !NonNullAt(root, add, graph, defs) && !FaultsFirstThroughAddress(add, graph))
            {
                // (gap-memory r23) ... unless the address is only COPIED, behind that test, into the local it is selected into
                // (BtlvUtility.GetUniqueWazaDataTurnType: `p = &closure.turnType; data = Array.Find(..); q = data + 0x20;
                // if (data != null) p = q; return *p` - clang computes q before the test): the add moves to each such copy
                if (SinkBehindNullTest(add, local, root, graph, defs) is { } sunk)
                    foreach (var copy in sunk) sinks.Add((copy, field, LeafAt(owner, root, offset.Value, method)));
                continue;
            }
            // (gap-memory r23) a scalar field is its own first leaf (FieldTobariGymWallEntity.ApplySaveData: `p = c ? &this.pos.x :
            // &this.angle` - a Vector3's x and a float field selected into one address)
            if (field != null) cands[add] = (field, LeafAt(owner, root, offset.Value, method)
                ?? (field.Parent == null && (field.Field.FieldType.IsEnumType ? field.Field.FieldType.EnumUnderlyingType : field.Field.FieldType) is { } own
                    && TypeSizes.IsScalarValueType(own) ? field : null));
        }
        foreach (var (copy, field, leaf) in sinks) cands[copy] = (field, leaf);
        if (cands.Count == 0) return 0;
        static bool IsCopy(Instruction d) => d is { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, LocalVariable] };
        // members: every definition a candidate add or a copy of a member (at least one candidate somewhere in the set)
        var members = new HashSet<LocalVariable>(defs.Where(p => p.Value.All(cands.ContainsKey)).Select(p => p.Key));
        bool grew;
        do
        {
            grew = false;
            foreach (var (local, list) in defs)
                if (!members.Contains(local) && list.All(d => cands.ContainsKey(d) || IsCopy(d) && members.Contains((LocalVariable)d.Operands[1])))
                { members.Add(local); grew = true; }
        } while (grew);
        // union-find over copies
        var parent = members.ToDictionary(m => m, m => m);
        LocalVariable Find(LocalVariable x) { while (!ReferenceEquals(parent[x], x)) x = parent[x] = parent[parent[x]]; return x; }
        foreach (var local in members)
            // (a candidate can itself be a copy - the static storage pointer moved into a ref local: its source is no member)
            foreach (var d in defs[local].Where(d => IsCopy(d) && parent.ContainsKey((LocalVariable)d.Operands[1])))
                parent[Find(local)] = Find((LocalVariable)d.Operands[1]);
        var count = 0;
        var staticRoots = false;
        foreach (var set in members.GroupBy(Find))
        {
            var setMembers = set.ToHashSet();
            var adds = cands.Where(c => setMembers.Contains((LocalVariable)c.Key.Destination!)).Select(c => (Add: c.Key, c.Value.Field, c.Value.Leaf)).ToList();
            if (adds.Count == 0) continue;
            // the fields as found; or (BDSP fork) all as their first scalar leaves - a struct field and its first leaf start at
            // the same offset (Vector3 _a at +0x20 used as _a.x, a 4-byte load): whichever the set's types and uses fit
            List<FieldReference>? chosen = null; TypeAnalysisContext? fieldType = null; long size = 0;
            foreach (var option in new[] { adds.All(c => c.Field != null) ? adds.Select(c => c.Field).ToList() : null, adds.All(c => c.Leaf != null) ? adds.Select(c => c.Leaf!).ToList() : null })
            {
                if (option == null) continue;
                var type = option[0].Field.FieldType;
                // (BDSP fork) an enum and its underlying integer are the same storage (`cond ? ref c.turnType : ref data.DestTurnType`
                // with an enum on one side and an int on the other): the set is a ref to that integer
                static TypeAnalysisContext Storage(TypeAnalysisContext t) => t.IsEnumType ? t.EnumUnderlyingType ?? t : t;
                if (option.Any(f => !TrivialConstructorRecovery.SameType(f.Field.FieldType, type)))
                {
                    var storage = Storage(type);
                    if (!TypeSizes.IsScalarValueType(storage)
                        || option.Any(f => !TrivialConstructorRecovery.SameType(Storage(f.Field.FieldType), storage))) continue;
                    type = storage;
                }
                var width = type.IsValueType ? TypeSizes.UnboxedSize(type, 8) : 8;
                if (!graph.Instructions.All(i => UsesAllowed(i, setMembers, width, method, type))) continue;
                chosen = option; fieldType = type; size = width; break;
            }
            if (chosen == null || fieldType == null) continue;
            var byref = new ByRefTypeAnalysisContext(fieldType);
            for (var n = 0; n < adds.Count; n++)
            {
                var add = adds[n].Add;
                var local = (LocalVariable)add.Destination!;
                add.OpCode = OpCode.Move;
                add.SetOperands(local, new AddressOf(chosen[n]));
                add.NativeArithmeticSize = 0;
            }
            foreach (var local in setMembers) local.Type = byref;
            // (BDSP gap-classmeta) an untyped value read through the reference is the field's type (it became an object local)
            foreach (var read in graph.Instructions)
                if (read is { OpCode: OpCode.Move, Operands: [LocalVariable { Type: null } readInto, MemoryOperand { Base: LocalVariable through, Index: null, Scale: 0, Addend: 0 }] }
                    && setMembers.Contains(through) && !setMembers.Contains(readInto))
                    readInto.Type = fieldType;
            foreach (var access in graph.Instructions.Where(i => i.OpCode == OpCode.Move))
                for (var slot = 0; slot < 2 && slot < access.Operands.Count; slot++)
                    if (PrimitiveValueField(access.Operands[slot], setMembers, fieldType) && access.Operands[slot] is FieldReference viaValue)
                        access.SetOperand(slot, new MemoryOperand(viaValue.Local));
            foreach (var box in graph.Instructions)
                if (box is { OpCode: OpCode.Box, Operands: [_, _, LocalVariable boxedFrom] } && setMembers.Contains(boxedFrom))
                    box.SetOperand(2, new MemoryOperand(boxedFrom));
            count++;
            // (BDSP gap-classmeta) a static field's address no longer reads the storage pointer: let its class reads die
            staticRoots |= adds.Any(a => a.Field?.Field.IsStatic == true || a.Field == null && a.Leaf is { } leafRoot && TopOf(leafRoot).Field.IsStatic);
            // (gap-memory r23) the address computed before the null test is no longer read
            staticRoots |= adds.Any(a => sinks.Any(sink => ReferenceEquals(sink.Copy, a.Add)));
        }
        if (staticRoots || folded && count > 0) DeadCodeEliminator.Run(method);
        return count;
    }

    // (gap-dispatch) a root that may be null at the add, where nothing observable happens between the add and the first access
    // THROUGH the address: from the add on, only register copies, nops and unconditional jumps (each into a block entered at its
    // start) until a load/store of [address]. The native access faults on a null root exactly where ldflda would throw, with no
    // effect in between (UnionFrontDeskStateController.SwitchMessageTrade: `(i < n ? list[i] : null).onFinishedCloseWindow = a`
    // with the two field adds merged into one store)
    private static bool FaultsFirstThroughAddress(Instruction add, Cpp2IL.Core.Graphs.ISILControlFlowGraph graph)
    {
        if (add.Destination is not LocalVariable address) return false;
        var block = graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(add));
        if (block == null) return false;
        var position = block.Instructions.IndexOf(add) + 1;
        for (var hops = 0; hops < 4; hops++)
        {
            for (; position < block.Instructions.Count; position++)
            {
                var instruction = block.Instructions[position];
                if (instruction.OpCode == OpCode.Nop) continue;
                if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable to, var from] } && from is LocalVariable or Immediate)
                {
                    if (ReferenceEquals(to, address)) return false;
                    continue;
                }
                if (instruction is { OpCode: OpCode.Move } && instruction.Operands.Any(o => o is MemoryOperand { Base: LocalVariable b, Index: null, Addend: 0 }
                        && ReferenceEquals(b, address)))
                    return true;
                if (instruction.OpCode == OpCode.Jump && position == block.Instructions.Count - 1 && block.Successors.Count == 1) break;
                return false;
            }
            if (block.Successors.Count != 1) return false;
            block = block.Successors[0];
            position = 0;
        }
        return false;
    }

    private static FieldReference TopOf(FieldReference f) { while (f.Parent != null) f = f.Parent; return f; }

    private static long LeafStart(FieldReference f) { long start = 0; for (var level = f; level != null; level = level.Parent) start += level.Offset; return start; }

    // (gap-memory r23) the copies `m = q` of an address `q = root + k` (defined only there, used only by such copies), each in a
    // block the add dominates and where the root is proven non-null; the root defined at most once, so it holds the same object
    // at the add and at every copy - the address may be taken (ldflda) at the copies instead. Null when any use differs.
    private static List<Instruction>? SinkBehindNullTest(Instruction add, LocalVariable address, LocalVariable root,
        Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, Dictionary<LocalVariable, List<Instruction>> defs)
    {
        if (defs.GetValueOrDefault(address)?.Count != 1 || defs.GetValueOrDefault(root)?.Count > 1) return null;
        var home = graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(add));
        if (home == null) return null;
        Cpp2IL.Core.Graphs.DominatorInfo? dominance = null;
        var copies = new List<Instruction>();
        foreach (var block in graph.Blocks)
            foreach (var instruction in block.Instructions)
            {
                if (ReferenceEquals(instruction, add)) continue;
                bool Mentions(IOperand o) => o is LocalVariable l && ReferenceEquals(l, address)
                    || o is MemoryOperand m && (m.Base is { } b && Mentions(b) || m.Index is { } x && Mentions(x))
                    || o is FieldReference f && ReferenceEquals(f.Local, address) || o is AddressOf a && Mentions(a.Target)
                    || o is ArrayAccess aa && (Mentions(aa.Array) || Mentions(aa.Index));
                if (!instruction.Operands.Any(Mentions)) continue;
                if (instruction is not { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0, Operands: [LocalVariable { Type: null or ByRefTypeAnalysisContext } into, LocalVariable from] }
                    || !ReferenceEquals(from, address) || ReferenceEquals(into, address) || ReferenceEquals(into, root)) return null;
                if (ReferenceEquals(block, home))
                {
                    if (block.Instructions.IndexOf(instruction) < block.Instructions.IndexOf(add)) return null;
                }
                else if (!(dominance ??= new Cpp2IL.Core.Graphs.DominatorInfo(graph)).Dominates(home, block)) return null;
                if (!NonNullAt(root, instruction, graph, defs)) return null;
                copies.Add(instruction);
            }
        return copies.Count > 0 ? copies : null;
    }

    private static bool NullTested(LocalVariable root, Cpp2IL.Core.Graphs.ISILControlFlowGraph graph)
        => graph.Instructions.Any(i => i is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var x, var y] }
            && (x is LocalVariable a && ReferenceEquals(a, root) && y is Immediate { Value: 0 }
                || y is LocalVariable b && ReferenceEquals(b, root) && x is Immediate { Value: 0 }));

    // (BDSP fork) the root cannot be null at the add: it is `this` or a new object (through single-definition copies), or an
    // instruction that dereferences it (a field/memory access, Length, an instance call on it) runs before the add on every
    // path - earlier in the add's block or in a block dominating it
    private static bool NonNullAt(LocalVariable root, Instruction add, Cpp2IL.Core.Graphs.ISILControlFlowGraph graph,
        Dictionary<LocalVariable, List<Instruction>> defs)
    {
        var aliases = new HashSet<LocalVariable> { root };
        for (var origin = root; ;)
        {
            if (origin.IsThis) return true;
            if (!defs.TryGetValue(origin, out var originDefs) || originDefs.Count != 1) break;
            if (originDefs[0].OpCode == OpCode.Newobj) return true;
            if (originDefs[0] is not { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, LocalVariable source] } || !aliases.Add(source)) break;
            origin = source;
        }
        var home = graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(add));
        if (home == null) return false;
        bool Dereferences(IOperand o) => o is FieldReference { Parent: null } f && aliases.Contains(f.Local)
            || o is MemoryOperand { Base: LocalVariable b } && aliases.Contains(b) || o is ArrayLength l && l.Array is LocalVariable a && aliases.Contains(a);
        bool DereferencingInstruction(Instruction instruction) => instruction.Operands.Any(Dereferences)
            || instruction is { OpCode: OpCode.Call or OpCode.CallVoid, Operands: [MethodAnalysisContext { IsStatic: false }, ..] } call
                && call.Operands.Skip(call.OpCode == OpCode.CallVoid ? 1 : 2).FirstOrDefault() is LocalVariable receiver && aliases.Contains(receiver);
        foreach (var instruction in home.Instructions)
        {
            if (ReferenceEquals(instruction, add)) break;
            if (DereferencingInstruction(instruction)) return true;
        }
        var dominance = new Cpp2IL.Core.Graphs.DominatorInfo(graph);
        if (graph.Blocks.Any(b => !ReferenceEquals(b, home) && dominance.Dominates(b, home) && b.Instructions.Any(DereferencingInstruction)))
            return true;
        // or the add sits behind the non-null edge of the method's own test (`if (r == null) goto out; p = r + 0x18`)
        foreach (var test in graph.Blocks)
        {
            if (test.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump, Operands: [var targetOperand, LocalVariable condition] }
                || test.Successors.Count != 2) continue;
            var target = targetOperand as Cpp2IL.Core.Graphs.Block
                ?? test.Successors.FirstOrDefault(b => targetOperand is Instruction t && b.Instructions.FirstOrDefault() == t);
            if (target == null || !test.Successors.Contains(target)) continue;
            var fallthrough = test.Successors.First(b => !ReferenceEquals(b, target));
            // takenMeansNull: the jump is taken exactly when the root is null (a CheckEqual/CheckNotEqual against 0, through
            // Nots and boolean tests of an earlier result; (BDSP fork 2026-12-02) or a UnityEngine.Object equality/implicit-bool
            // call on it: `if (grid != null)` - whose true outcome also proves a live object, so only that edge is trusted)
            bool? TrueMeansNull(LocalVariable value, int depth)
            {
                if (depth > 4) return null;
                var definition = test.Instructions.LastOrDefault(i => ReferenceEquals(i.Destination, value))
                    ?? (defs.TryGetValue(value, out var valueDefs) && valueDefs.Count == 1 ? valueDefs[0] : null);
                bool IsRoot(IOperand o) => o is LocalVariable l && aliases.Contains(l);
                bool IsNull(IOperand o) => o is Immediate { Value: 0 };
                switch (definition)
                {
                    case { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var x, var y] } when IsRoot(x) && IsNull(y) || IsRoot(y) && IsNull(x):
                        return definition.OpCode == OpCode.CheckEqual;
                    // a test of a boolean result: result == 0 is its negation
                    case { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, LocalVariable inner, var zero] } when IsNull(zero):
                        return TrueMeansNull(inner, depth + 1) is { } innerAnswer ? definition.OpCode == OpCode.CheckEqual ? !innerAnswer : innerAnswer : null;
                    case { OpCode: OpCode.Not, Operands: [_, LocalVariable negated] }:
                        return TrueMeansNull(negated, depth + 1) is { } negatedAnswer ? !negatedAnswer : null;
                    case { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, LocalVariable copied] }:
                        return TrueMeansNull(copied, depth + 1);
                    case { OpCode: OpCode.Call, Operands: [MethodAnalysisContext { DeclaringType.FullName: "UnityEngine.Object" } call, _, ..] }:
                        var arguments = definition.Operands.Skip(2).ToList();
                        if (call.Name == "op_Implicit" && arguments is [var tested] && IsRoot(tested)) return false;
                        if (call.Name is "op_Inequality" or "op_Equality" && arguments is [var left, var right]
                            && (IsRoot(left) && IsNull(right) || IsRoot(right) && IsNull(left)))
                            return call.Name == "op_Equality";
                        return null;
                }
                return null;
            }
            var takenMeansNull = TrueMeansNull(condition, 0);
            if (takenMeansNull == null) continue;
            var nonNull = takenMeansNull.Value ? fallthrough : target;
            if (nonNull.Predecessors.Count == 1 && (ReferenceEquals(nonNull, home) || dominance.Dominates(nonNull, home))) return true;
        }
        return false;
    }

    private static FieldAnalysisContext? OpenGenericFieldAt(MethodAnalysisContext method, TypeAnalysisContext owner, long offset)
    {
        var definition = owner is GenericInstanceTypeAnalysisContext g ? g.GenericType : owner;
        if (definition.GenericParameters.Count == 0 || method.UnderlyingPointer == 0
            || !method.AppContext.MethodsByAddress.TryGetValue(method.UnderlyingPointer, out var registered)) return null;
        FieldAnalysisContext? found = null;
        var instances = 0;
        var trace = System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_FIELDADDR") == method.UnderlyingPointer.ToString("X");
        foreach (var candidate in registered)
        {
            if (trace) System.Console.Error.WriteLine($"fieldaddr open {owner} ({owner.GetType().Name}) cand {candidate.DeclaringType} ({candidate.DeclaringType?.GetType().Name}) "
                + (candidate.DeclaringType is GenericInstanceTypeAnalysisContext gi ? $"same={ReferenceEquals(gi.GenericType, definition)} open={gi.HasAnyGenericParameters()} at={GenericInstanceFieldLayout.FindInheritedFieldAtOffset(gi, offset)}" : ""));
            if (candidate.DeclaringType is not GenericInstanceTypeAnalysisContext instance
                || !ReferenceEquals(instance.GenericType, definition) || instance.HasAnyGenericParameters()) continue;
            if (GenericInstanceFieldLayout.FindInheritedFieldAtOffset(instance, offset) is not { } at) return null;
            var original = at is ConcreteGenericFieldAnalysisContext concrete ? concrete.BaseFieldContext : at;
            if (!ReferenceEquals(original.DeclaringType, definition) || found != null && !ReferenceEquals(found, original)) return null;
            found = original;
            instances++;
        }
        return instances > 0 ? found : null;
    }

    // the one instance field of the object (or a base class) that starts exactly at offset
    private static FieldReference? FieldAt(TypeAnalysisContext owner, LocalVariable root, long offset, MethodAnalysisContext method)
    {
        FieldAnalysisContext? found = null;
        for (var type = owner; type != null; type = type.BaseType)
        {
            if (type is GenericInstanceTypeAnalysisContext || type.HasAnyGenericParameters()) return null;
            foreach (var field in type.Fields)
            {
                if (field.IsStatic || (field.Attributes & System.Reflection.FieldAttributes.Literal) != 0 || field.Offset != offset) continue;
                if (found != null) return null;
                found = field;
            }
        }
        return found == null ? null : new FieldReference(found, root, (int)offset);
    }

    // `member.m_value` (the primitive's own instance field at offset 0) on a member of the set, for a field of that primitive
    private static bool PrimitiveValueField(IOperand operand, HashSet<LocalVariable> set, TypeAnalysisContext fieldType)
    {
        var storage = fieldType.IsEnumType ? fieldType.EnumUnderlyingType ?? fieldType : fieldType;
        return operand is FieldReference { Parent: null, Offset: 0 } f && set.Contains(f.Local) && !f.Field.IsStatic
               && TypeSizes.IsScalarValueType(storage) && f.Field.DeclaringType is { } owner
               && (TrivialConstructorRecovery.SameType(owner, storage) || TrivialConstructorRecovery.SameType(owner, fieldType))
               && TrivialConstructorRecovery.SameType(f.Field.FieldType.IsEnumType ? f.Field.FieldType.EnumUnderlyingType ?? f.Field.FieldType : f.Field.FieldType, storage);
    }

    private static bool UsesAllowed(Instruction instruction, HashSet<LocalVariable> set, long size, MethodAnalysisContext method, TypeAnalysisContext fieldType)
    {
        for (var slot = 0; slot < instruction.Operands.Count; slot++)
        {
            var operand = instruction.Operands[slot];
            bool Mentions(IOperand? o) => o is LocalVariable l && set.Contains(l)
                || o is MemoryOperand m && (Mentions(m.Base) || Mentions(m.Index))
                || o is FieldReference f && set.Contains(f.Local)
                || o is AddressOf a && Mentions(a.Target) || o is ArrayAccess aa && (Mentions(aa.Array) || Mentions(aa.Index));
            if (!Mentions(operand)) continue;
            // the definition of a member (add or copy) is checked by the caller
            if (slot == 0 && instruction.Destination is LocalVariable d && set.Contains(d)) continue;
            if (instruction.OpCode == OpCode.Add && slot == 0) continue;
            if (instruction is { OpCode: OpCode.Move } && slot == 1 && operand is LocalVariable && instruction.Operands[0] is LocalVariable target && set.Contains(target)) continue;
            // (BDSP fork) the value boxed from that address (il2cpp_codegen_box(klass, &obj.field): field.ToString()) - a box of
            // exactly the field's type; rewritten to box the value read through the ref
            if (instruction is { OpCode: OpCode.Box, Operands: [_, TypeAnalysisContext boxed, LocalVariable] } && slot == 2
                && TrivialConstructorRecovery.SameType(boxed, fieldType)) continue;
            // [member] full-width load or store
            if (instruction.OpCode == OpCode.Move && operand is MemoryOperand { Base: LocalVariable, Index: null, Scale: 0, Addend: 0 }
                && (slot == 1 ? instruction.NativeReadSize : instruction.NativeWriteSize) is var width && (width == size || width == 0 && size == 8)) continue;
            // (gap-calls r4) a load/store through the address that typing read as the primitive's own value field (`p.m_value = 0` for
            // `str wzr, [x20]` with p = this + 0x3C typed ref int: MainModule.setup_comm_*): the full-width access through the ref
            if (instruction.OpCode == OpCode.Move && PrimitiveValueField(operand, set, fieldType)) continue;
            // the receiver of an instance method of the field's own value type (struct calls take `ref this`: ldflda; call),
            // or a ref/in argument of exactly that type
            // (BDSP fork) a reference-typed field passed to a `ref T` parameter too (Mem.Del<Action<T>>(ref _onUpdate))
            if (instruction.OpCode is OpCode.Call or OpCode.CallVoid && instruction.Operands[0] is MethodAnalysisContext callee
                && operand is LocalVariable)
            {
                var first = instruction.OpCode == OpCode.Call ? 2 : 1;
                var ordinal = slot - first - (callee.IsStatic ? 0 : 1);
                if (fieldType.IsValueType && !callee.IsStatic && slot == first && TrivialConstructorRecovery.SameType(callee.DeclaringType, fieldType)) continue;
                if (ordinal >= 0 && ordinal < callee.Parameters.Count
                    && callee.Parameters[ordinal].ParameterType is ByRefTypeAnalysisContext { ElementType: { } byRefParam }
                    && TrivialConstructorRecovery.SameType(byRefParam, fieldType)) continue;
            }
            // (BDSP fork) `return *p` folded into the return: a full-width load of the method's (same-storage) return value
            if (instruction.OpCode == OpCode.Return && operand is MemoryOperand { Base: LocalVariable, Index: null, Scale: 0, Addend: 0 }
                && method.ReturnType is { IsValueType: true } valueReturn
                && TrivialConstructorRecovery.SameType(valueReturn.IsEnumType ? valueReturn.EnumUnderlyingType : valueReturn,
                    fieldType.IsEnumType ? fieldType.EnumUnderlyingType : fieldType)
                && instruction.NativeReadSize is var returnWidth && (returnWidth == 0 || returnWidth == size)) continue;
            // (BDSP fork 2026-12-02) a field of the struct read or written through the address (p = &this._pos; p.y, p.z:
            // ldfld/stfld on a managed pointer to the struct)
            if (operand is FieldReference { Parent: null } through && set.Contains(through.Local) && fieldType.IsValueType
                && !TypeSizes.IsScalarValueType(fieldType) && TrivialConstructorRecovery.SameType(through.Field.DeclaringType, fieldType)) continue;
            // (BDSP fork 2026-12-02) the same for a reference (string battleBgm => p = cond ? &this.a : &data.b; return *p)
            if (instruction.OpCode == OpCode.Return && operand is MemoryOperand { Base: LocalVariable, Index: null, Scale: 0, Addend: 0 }
                && method.ReturnType is { IsValueType: false } referenceReturn && referenceReturn is not (ByRefTypeAnalysisContext or PointerTypeAnalysisContext)
                && !fieldType.IsValueType && TrivialConstructorRecovery.SameType(referenceReturn, fieldType)
                && instruction.NativeReadSize is 0 or 8) continue;
            // the method's ref return
            if (instruction.OpCode == OpCode.Return && operand is LocalVariable
                && method.ReturnType is ByRefTypeAnalysisContext { ElementType: { } returned } && TrivialConstructorRecovery.SameType(returned, fieldType)) continue;
            return false;
        }
        return true;
    }
}
