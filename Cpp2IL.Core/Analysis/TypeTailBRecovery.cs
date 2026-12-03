using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-typetail-b) Type recovery for memory accesses whose base local is typed too generally to name the field: one entry point,
// called once from MethodAnalysisContext's pipeline after SelectedFieldOffsetRecovery (post-SSA, after the class tests).
public static class TypeTailBRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph == null) return 0;
        var count = SealedSelectCast(method);
        count += MultiDefinitionTypeRefinement(method);
        count += CastBaseRedirect(method);
        if (count > 0)
        {
            for (var round = 0; round < 4; round++)
            {
                MetadataResolver.ResolveFieldOffsets(method);
                if (LateFieldLoadTyping.Run(method) == 0) break;
            }
            // (gap-typetail r8) a receiver typed only now (the select's result of a sealed cast): its inlined virtual calls
            LateReceiverVirtualCallRecovery.Run(method);
        }
        count += SelectedFieldsAcrossBlocks(method);
        return count;
    }

    // (early hook, right after SingleDefinitionTypeRefinement.Run, in SSA) an array read from a field into a local that a USE
    // typed as an interface arrays implement (passed to a method taking IList / ICollection / IEnumerable, or Object / Array):
    // the local has one definition, that field read, so it holds the array - typed as the array, its Length and element reads
    // ([x + 0x18], [x + 0x20 + i*8]) resolve in the array passes that follow (SingleDefinitionTypeRefinement leaves arrays out).
    public static int RunEarly(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var system = method.AppContext.SystemTypes;
        var array = system.SystemObjectType.DeclaringAssembly.GetTypeByFullName("System.Array");
        if (array == null) return 0;
        var defs = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .Where(g => g.Count() == 1).ToDictionary(g => g.Key, g => g.Single());
        var count = 0;
        var refined = new Dictionary<LocalVariable, SzArrayTypeAnalysisContext>();
        // a phi input: an array local refined here, or the null constant (a single-definition copy of 0)
        bool NullConstant(IOperand o) => o is Immediate { Value: 0 }
            || o is LocalVariable l && defs.GetValueOrDefault(l) is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 }] };
        for (var changed = true; changed;)
        {
            changed = false;
        foreach (var (local, d) in defs)
        {
            if (refined.ContainsKey(local)) continue;
            SzArrayTypeAnalysisContext? arrayType = d switch
            {
                { OpCode: OpCode.Move, Operands: [_, FieldReference { Field.FieldType: SzArrayTypeAnalysisContext a }] } => a,
                // (SSA) a phi of such arrays and null
                { OpCode: OpCode.Phi } when d.Operands.Skip(1).All(o => NullConstant(o) || o is LocalVariable l && refined.ContainsKey(l))
                    && d.Operands.Skip(1).OfType<LocalVariable>().Where(refined.ContainsKey).Select(l => refined[l]).ToList() is [var first, ..] arrays
                    && arrays.All(a => TrivialConstructorRecovery.SameType(a, first)) => first,
                _ => null,
            };
            if (local.Type is not { IsValueType: false } current || current is SzArrayTypeAnalysisContext or PointerTypeAnalysisContext
                    or ByRefTypeAnalysisContext or GenericParameterTypeAnalysisContext || method.ParameterLocals.Contains(local) || local.IsThis
                || arrayType == null || arrayType.ElementType is GenericParameterTypeAnalysisContext || arrayType.HasAnyGenericParameters()) continue;
            // only the non-generic interfaces System.Array implements, System.Array itself and Object
            if (!(TrivialConstructorRecovery.SameType(current, array) || current.FullName == "System.Object"
                  || current.IsInterface && current.GenericParameters.Count == 0 && current is not GenericInstanceTypeAnalysisContext && Assignable(array, current)))
                continue;
            local.Type = arrayType;
            refined[local] = arrayType;
            changed = true;
            count++;
        }
        }
        return count;
    }

    // SelectedFieldOffsetRecovery's `cond ? this.a : this.b` (a select of the FIELD OFFSET, one load) when the offset's constant
    // definitions are not in the load block's own predecessors: two csels on one condition (Vector2 x and y of two fields,
    // ldr s0, [x19, x9]; ldr s1, [x19, x8]) become two diamonds, and the second load's offsets are defined in the FIRST diamond's
    // arms. Each definition block D of the selector (every definition `sel = constant`, the last write of sel in D):
    //   - every path from D reaches the load (no exit, no return, nothing else leaves the region before it), and the load is not
    //     reached again from itself without passing a D (no loop around it);
    //   - every block on those paths, D after the definition and the load block before the load, does nothing but copies of
    //     locals / constants / instance field reads, pure arithmetic and comparisons into locals and branches (no call, no store,
    //     no unresolved memory read), and defines neither the selector nor the root;
    //   - the root is `this` / a parameter never assigned, the field at D's constant (+ the load's addend) has the load's width,
    //     and all fields have one type.
    // Then the field is read at the end of each D into one new local (root is not null there: the load reads it on every path
    // from D, with nothing that could throw first that the field read could pre-empt with a different exception - only reads)
    // and the load reads that local.
    private static int SelectedFieldsAcrossBlocks(MethodAnalysisContext method)
    {
        var graph = method.ControlFlowGraph!;
        if (method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var count = 0;
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        foreach (var block in graph.Blocks.ToArray())
        foreach (var load in block.Instructions.ToArray())
        {
            if (load is not { OpCode: OpCode.Move, Operands: [LocalVariable, MemoryOperand { Base: LocalVariable root, Index: LocalVariable selector, Scale: 0 or 1 } memory], NativeReadSize: > 0 and var width }
                || root.Type is null or SzArrayTypeAnalysisContext or RuntimeClassTypeAnalysisContext or PointerTypeAnalysisContext or ByRefTypeAnalysisContext
                    or GenericParameterTypeAnalysisContext
                || root.Type.IsValueType || ReferenceEquals(root, selector) || method.ParameterLocals.Contains(selector)
                || !(root.IsThis || method.ParameterLocals.Contains(root)) || graph.Instructions.Any(i => ReferenceEquals(i.Destination, root))) continue;
            var selectorDefs = graph.Instructions.Where(i => ReferenceEquals(i.Destination, selector)).ToList();
            if (selectorDefs.Count < 2 || selectorDefs.Any(d => d is not { OpCode: OpCode.Move, Operands: [_, Immediate] })) continue;
            var homes = selectorDefs.Select(d => graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(d))).ToList();
            if (homes.Any(h => h == null) || homes.Distinct().Count() != homes.Count || homes.Contains(block)) continue;
            // the load block before the load
            var at = block.Instructions.IndexOf(load);
            if (!block.Instructions.Take(at).All(i => Harmless(i, selector, root))) continue;
            // the region: blocks reachable from each definition block, stopping at the load block
            var valid = true;
            var region = new HashSet<Block>();
            foreach (var home in homes)
            {
                var from = home!.Instructions.IndexOf(selectorDefs[homes.IndexOf(home)]);
                if (!home.Instructions.Skip(from + 1).All(i => Harmless(i, selector, root))) { valid = false; break; }
                var pending = new Stack<Block>(home.Successors);
                if (home.Successors.Count == 0) { valid = false; break; }
                while (pending.Count > 0 && valid)
                {
                    var next = pending.Pop();
                    if (ReferenceEquals(next, block)) continue;
                    if (homes.Contains(next) || next.Successors.Count == 0 || !region.Add(next)) { if (homes.Contains(next) || next.Successors.Count == 0) valid = false; continue; }
                    if (region.Count > 64 || !next.Instructions.All(i => Harmless(i, selector, root))) { valid = false; break; }
                    foreach (var successor in next.Successors) pending.Push(successor);
                }
                if (!valid) break;
            }
            if (!valid) continue;
            // no way back to the load from itself without a definition block in between
            var seen = new HashSet<Block>();
            var walk = new Stack<Block>(block.Successors);
            while (walk.Count > 0 && valid)
            {
                var next = walk.Pop();
                if (ReferenceEquals(next, block)) { valid = false; break; }
                if (homes.Contains(next) || !seen.Add(next) || seen.Count > 4096) continue;
                foreach (var successor in next.Successors) walk.Push(successor);
            }
            if (!valid) continue;
            var fields = new List<FieldReference>();
            foreach (var d in selectorDefs)
            {
                var offset = ((Immediate)d.Operands[1]).Value + memory.Addend;
                if ((NestedFieldAccess.Find(root.Type, root, offset, width, method) ?? SelectedFieldOffsetRecovery.ReferenceSlot(root.Type, root, offset, width)) is not { } field)
                { valid = false; break; }
                fields.Add(field);
            }
            if (!valid) continue;
            var type = fields[0].Field.FieldType;
            if (fields.Any(f => !TrivialConstructorRecovery.SameType(f.Field.FieldType, type))) continue;
            var name = "selected_field_" + nextIndex;
            var value = new LocalVariable(name, new Register(null, name), type);
            method.Locals.Add(value);
            for (var k = 0; k < homes.Count; k++)
            {
                var home = homes[k]!;
                var insert = home.Instructions.Count > 0 && home.Instructions[^1].OpCode is OpCode.Jump or OpCode.ConditionalJump
                    ? home.Instructions.Count - 1 : home.Instructions.Count;
                home.Instructions.Insert(insert, new Instruction(nextIndex++, OpCode.Move, value, fields[k]));
            }
            load.SetOperand(1, value);
            load.NativeReadSize = 0;
            if (load.Operands[0] is LocalVariable { Type: null } loaded && !method.ParameterLocals.Contains(loaded)
                && graph.Instructions.Count(i => ReferenceEquals(i.Destination, loaded)) == 1)
                loaded.Type = type;
            count++;
        }
        if (count > 0) DeadCodeEliminator.Run(method);
        return count;
    }

    private static readonly HashSet<OpCode> PureOps =
    [
        OpCode.Add, OpCode.Subtract, OpCode.Multiply, OpCode.And, OpCode.Or, OpCode.Xor, OpCode.ShiftLeft, OpCode.ShiftRight,
        OpCode.ShiftRightUnsigned, OpCode.Not, OpCode.NumericConvert, OpCode.CheckEqual, OpCode.CheckNotEqual, OpCode.CheckLess,
        OpCode.CheckGreater, OpCode.CheckLessOrEqual, OpCode.CheckGreaterOrEqual,
    ];

    // no call, no store, no memory read the IL would not make the same way; defines neither the selector nor the root
    private static bool Harmless(Instruction i, LocalVariable selector, LocalVariable root)
    {
        if (i.OpCode is OpCode.Nop or OpCode.Jump) return true;
        if (i is { OpCode: OpCode.ConditionalJump, Operands: [_, LocalVariable] }) return true;
        if (i.Destination is not LocalVariable d || ReferenceEquals(d, selector) || ReferenceEquals(d, root) || i.NativeReadSize > 0
            || i.ImplicitDefinition != null) return false;
        if (i is { OpCode: OpCode.Move, Operands: [_, LocalVariable or Immediate] }) return true;
        if (i is { OpCode: OpCode.Move, Operands: [_, FieldReference { Local: not null } f] } && f.RequiresReceiver) return true;
        return PureOps.Contains(i.OpCode) && i.Operands.Skip(1).All(o => o is LocalVariable or Immediate or TypeAnalysisContext);
    }

    // `var x = y as T; if (x != null) ... x.f` and `x = cond ? a.f : b.g` (two fields of one class type): after SSA a local has
    // several definitions, and the early type fixpoint gave it the type a USE wants (UnityEngine.Object for op_Inequality, the
    // interface a call takes) - a class test recovered only after the fixpoint (`isinst T`) does not change it, so [x + off]
    // names no field of that type. When EVERY definition of the local in the method is a register copy of the null constant or
    // of a value whose static type is one class S (a local / isinst result, a field read), S strictly derives from (or implements)
    // the local's type, the local is not a parameter / `this`, its address is never taken and no call clobbers its register,
    // the local only ever holds null or an S: it takes S (each use accepts it as an implicit upcast). Only locals that are still
    // the base of an unresolved [x + offset] are touched; their offsets are then resolved against S.
    private static int MultiDefinitionTypeRefinement(MethodAnalysisContext method)
    {
        var graph = method.ControlFlowGraph!;
        var all = graph.Instructions.ToList();
        var bases = all.SelectMany(i => i.Operands).OfType<MemoryOperand>().Select(m => m.Base).OfType<LocalVariable>().ToHashSet();
        if (bases.Count == 0) return 0;
        var definitions = all.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.ToList());
        var addressed = new HashSet<LocalVariable>();
        foreach (var instruction in all)
        foreach (var operand in instruction.Operands)
            AddressTaken(operand, addressed);
        var count = 0;
        foreach (var local in bases)
        {
            if (local.Type is not { IsValueType: false } current || method.ParameterLocals.Contains(local) || local.IsThis
                || addressed.Contains(local) || !definitions.TryGetValue(local, out var defs) || defs.Count < 1
                || current is SzArrayTypeAnalysisContext or PointerTypeAnalysisContext or ByRefTypeAnalysisContext
                    or RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext
                    or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext or GenericParameterTypeAnalysisContext
                || all.Any(i => i.ImplicitDefinition is { } r && r.Number == local.Register.Number && r.Name == local.Register.Name)) continue;
            var rewrites = new List<(Instruction Definition, TypeAnalysisContext? CastTo)>();
            var (valid, common) = CommonDefinitionType(local, defs, definitions, method, addressed, [local], 0, rewrites);
            if (!valid || common == null || common.IsValueType || common.IsInterface || common.HasAnyGenericParameters()
                || common is SzArrayTypeAnalysisContext or PointerTypeAnalysisContext or ByRefTypeAnalysisContext
                    or RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext
                    or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext or GenericParameterTypeAnalysisContext
                || TrivialConstructorRecovery.SameType(common, current) || !Assignable(common, current)) continue;
            local.Type = common;
            // the copies proven to hold null / an exact T on the only paths where they are read: ldnull / isinst T (never fails)
            foreach (var (definition, castTo) in rewrites)
            {
                var source = (LocalVariable)definition.Operands[1];
                if (castTo == null) { definition.SetOperand(1, new Immediate(0)); continue; }
                definition.OpCode = OpCode.IsInst;
                definition.SetOperands(definition.Operands[0], castTo, source);
            }
            count++;
        }
        return count;
    }

    // `if (x is T t) ... t.f` where the native code reads t.f through x itself: the class test is recovered as `s = x isinst T`
    // and a branch on s == null, but the access in the success arm still reads [x + off] with x typed by its declaration (an
    // interface, a base class) - no field there. When the access's block is dominated by the NON-NULL successor of that branch
    // (a block whose only predecessor is the test's block), s is defined only by that isinst and x only once (or is a parameter
    // never assigned), then on every path to the access s == x and s is a T: the access reads [s + off], resolved against T.
    private static int CastBaseRedirect(MethodAnalysisContext method)
    {
        var graph = method.ControlFlowGraph!;
        var all = graph.Instructions.ToList();
        var accesses = new List<(Block Block, Instruction Instruction, int Slot, MemoryOperand Memory)>();
        foreach (var block in graph.Blocks)
        foreach (var instruction in block.Instructions)
            for (var k = 0; k < instruction.Operands.Count; k++)
                // (a field past the object header: not the class pointer / monitor reads of dispatch and class tests)
                if (instruction.Operands[k] is MemoryOperand { Base: LocalVariable { Type: { IsValueType: false } }, Index: null, Addend: >= 0x10 } memory)
                    accesses.Add((block, instruction, k, memory));
        if (accesses.Count == 0) return 0;
        var casts = all.Where(i => i is { OpCode: OpCode.IsInst, Destination: LocalVariable, Operands: [_, _, LocalVariable] }).ToList();
        if (casts.Count == 0) return 0;
        var defCount = all.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.Count());
        DominatorInfo? dominators = null;
        var count = 0;
        foreach (var (block, instruction, slot, memory) in accesses)
        {
            var x = (LocalVariable)memory.Base!;
            var xDefs = defCount.GetValueOrDefault(x);
            if (method.ParameterLocals.Contains(x) || x.IsThis ? xDefs != 0 : xDefs != 1) continue;
            foreach (var cast in casts)
            {
                if (!ReferenceEquals(cast.Operands[2], x) || cast.Destination is not LocalVariable { Type: { IsValueType: false, IsInterface: false } t } s
                    || defCount.GetValueOrDefault(s) != 1 || t is SzArrayTypeAnalysisContext or GenericParameterTypeAnalysisContext
                    || t.HasAnyGenericParameters()) continue;
                if (NonNullSuccessor(graph, cast, s) is not { } success) continue;
                dominators ??= new DominatorInfo(graph);
                if (!dominators.Dominates(success, block)) continue;
                instruction.SetOperand(slot, new MemoryOperand(s, memory.Index, memory.Addend, memory.Scale));
                count++;
                break;
            }
        }
        return count;
    }

    // the block entered only when s != null: the test block ends `c = s == 0 / s != 0; ConditionalJump target, c`, and the
    // successor taken when s is not null has that block as its only predecessor
    private static Block? NonNullSuccessor(ISILControlFlowGraph graph, Instruction cast, LocalVariable s)
    {
        var block = graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(cast));
        if (block == null || block.Successors.Count != 2 || block.Successors.Distinct().Count() != 2) return null;
        var last = block.Instructions[^1];
        if (last is not { OpCode: OpCode.ConditionalJump, Operands: [var target, LocalVariable condition] }) return null;
        var test = block.Instructions.LastOrDefault(i => ReferenceEquals(i.Destination, condition));
        if (test is not { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var a, var b] }
            || !(ReferenceEquals(a, s) && b is Immediate { Value: 0 } || ReferenceEquals(b, s) && a is Immediate { Value: 0 })) return null;
        // nothing between the test and the jump redefines the condition; nothing after the cast redefines s (one definition)
        var taken = target switch { Block tb => tb, Instruction ti => graph.FindBlockByInstruction(ti), _ => null };
        if (taken == null || !block.Successors.Contains(taken)) return null;
        var other = block.Successors.First(b => !ReferenceEquals(b, taken));
        var success = test.OpCode == OpCode.CheckNotEqual ? taken : other;
        return success.Predecessors.Count == 1 ? success : null;
    }

    // every definition null or a value of one static type (a copy, a field / element read, a call's result): (true, that type),
    // (true, null) when only null; (false, _) otherwise. A
    // copy of another local that is itself typed no more precisely than this one (a register copy typed Object by a use) is
    // followed to its own definitions under the same rule (WaterInteraction: x = player; y = x; [y + off]).
    private static (bool Valid, TypeAnalysisContext? Type) CommonDefinitionType(LocalVariable local, List<Instruction> defs,
        Dictionary<LocalVariable, List<Instruction>> definitions, MethodAnalysisContext method, HashSet<LocalVariable> addressed,
        HashSet<LocalVariable> visiting, int depth, List<(Instruction Definition, TypeAnalysisContext? CastTo)> rewrites)
    {
        if (depth > 8) return (false, null);
        TypeAnalysisContext? common = null;
        foreach (var d in defs)
        {
            // a call's result: its (instantiated) declared return type (List<PokemonPartyItem>.get_Item)
            if (d is { OpCode: OpCode.Call, Operands: [MethodAnalysisContext called, LocalVariable result, ..] } && ReferenceEquals(result, local)
                && d.ImplicitDefinition == null)
            {
                if (called.ReturnType is not { IsValueType: false } returned || returned is GenericParameterTypeAnalysisContext
                    || returned.HasAnyGenericParameters()) return (false, null);
                if (common == null) common = returned;
                else if (!TrivialConstructorRecovery.SameType(common, returned)) return (false, null);
                continue;
            }
            if (d is not { OpCode: OpCode.Move, Operands: [_, var source] }) return (false, null);
            // a register copy or a resolved field / element read (whatever its native load width), or the reference read whole
            // through a `ref T` of a class T (x = *p; p = &this._plate)
            if (source is MemoryOperand { Base: LocalVariable { Type: ByRefTypeAnalysisContext { ElementType: { IsValueType: false } referenced } }, Index: null, Addend: 0 }
                && d.NativeReadSize == 8 && referenced is not GenericParameterTypeAnalysisContext)
            {
                if (common == null) common = referenced;
                else if (!TrivialConstructorRecovery.SameType(common, referenced)) return (false, null);
                continue;
            }
            if (d.NativeReadSize != 0 && source is not (FieldReference or ArrayAccess)) return (false, null);
            TypeAnalysisContext? type;
            switch (source)
            {
                case Immediate { Value: 0 }:
                    continue;
                case LocalVariable { Type: { } t } l when !ReferenceEquals(l, local) && depth == 0 && NullOnLiveEdge(method, d, local, l):
                    rewrites.Add((d, null));
                    continue;
                case LocalVariable { Type: { } t } l when !ReferenceEquals(l, local) && depth == 0 && ExactClassEdge(method, d, l, definitions) is { } exact:
                    rewrites.Add((d, exact));
                    type = exact;
                    break;
                case LocalVariable { Type: { } t } l when !ReferenceEquals(l, local):
                    if (local.Type is { } mine && (TrivialConstructorRecovery.SameType(t, mine) || Assignable(mine, t))
                        && !method.ParameterLocals.Contains(l) && !l.IsThis && !addressed.Contains(l) && visiting.Add(l)
                        && definitions.TryGetValue(l, out var inner)
                        && !method.ControlFlowGraph!.Instructions.Any(i => i.ImplicitDefinition is { } r && r.Number == l.Register.Number && r.Name == l.Register.Name))
                    {
                        // no more precise than this local: its own definitions decide
                        var (ok, innerType) = CommonDefinitionType(l, inner, definitions, method, addressed, visiting, depth + 1, rewrites);
                        if (!ok) return (false, null);
                        if (innerType == null) continue;
                        type = innerType;
                    }
                    else type = t;
                    break;
                case FieldReference f:
                    type = f.Field.FieldType;
                    break;
                case ArrayAccess { Array.Type: SzArrayTypeAnalysisContext array }:
                    type = array.ElementType;
                    break;
                default:
                    return (false, null);
            }
            if (common == null) common = type;
            else if (!TrivialConstructorRecovery.SameType(common, type)) return (false, null);
        }
        return (true, common);
    }

    // `(l as T).f` for a sealed T compiled as a select on the exact class pointer, no null test:
    //     ldr x9, [l]; cmp x9, T; csel x8, l, xzr, eq; ldr x20, [x8, #f]
    // Out of SSA: test block P { k = [l]; c = k ==/!= T; if c goto } with one arm x = l, the other x = 0, both straight into J,
    // and J dereferences x before anything with an effect. For a sealed (closed) T the exact class test is `isinst T`; a null l
    // faults on the class read natively and on J's dereference here - nothing observable happens in between. P becomes
    // k = l isinst T; c = k ==/!= null, and the arm copies k.
    private static int SealedSelectCast(MethodAnalysisContext method)
    {
        var graph = method.ControlFlowGraph!;
        var all = graph.Instructions.ToList();
        var defCount = all.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.Count());
        var count = 0;
        foreach (var test in graph.Blocks.ToList())
        {
            if (test.Successors.Count != 2 || test.Successors.Distinct().Count() != 2 || test.Instructions.Count < 3
                || test.Instructions[^1] is not { OpCode: OpCode.ConditionalJump, Operands: [var target, LocalVariable condition] }) continue;
            var compare = test.Instructions.LastOrDefault(i => ReferenceEquals(i.Destination, condition));
            if (compare is not { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, LocalVariable klass, TypeAnalysisContext type] }
                || !type.IsSealed || type.IsValueType || type.IsInterface || !SealedClassCastRecovery.ClosedTarget(type)
                || type is SzArrayTypeAnalysisContext or PointerTypeAnalysisContext or ByRefTypeAnalysisContext or RuntimeClassTypeAnalysisContext
                || defCount.GetValueOrDefault(klass) != 1 || defCount.GetValueOrDefault(condition) != 1) continue;
            var read = test.Instructions.LastOrDefault(i => ReferenceEquals(i.Destination, klass));
            if (read is not { OpCode: OpCode.Move, NativeReadSize: 8, Operands: [_, MemoryOperand { Base: LocalVariable l, Index: null, Addend: 0 }] }
                || l.Type is not { IsValueType: false } || l.Type is PointerTypeAnalysisContext or ByRefTypeAnalysisContext or RuntimeClassTypeAnalysisContext
                || test.Instructions.IndexOf(read) > test.Instructions.IndexOf(compare)) continue;
            // the class pointer: read only by the compare
            if (all.Count(i => !ReferenceEquals(i, read) && i.Operands.Any(o => Reads(o, klass))) != 1) continue;
            var taken = target switch { Block tb => tb, Instruction ti => graph.FindBlockByInstruction(ti), _ => null };
            if (taken == null || !test.Successors.Contains(taken)) continue;
            var equal = compare.OpCode == OpCode.CheckEqual ? taken : test.Successors.First(b => !ReferenceEquals(b, taken));
            var other = test.Successors.First(b => !ReferenceEquals(b, equal));
            if (equal.Predecessors.Count != 1 || other.Predecessors.Count != 1) continue;
            // the other form: the null arm only dereferences null (`x = 0; [x + off]`, or that already folded into `throw new
            // NullReferenceException()` by a later pass), and the equal arm reads [l + off] itself. A null l faults on the class read natively; here isinst gives null and the throwing arm
            // raises the same exception. Accesses [l + off] dominated by the equal arm read through k (== l there, a T).
            if (FaultsFirst(other))
            {
                if (method.ParameterLocals.Contains(l) || l.IsThis ? defCount.GetValueOrDefault(l) != 0 : defCount.GetValueOrDefault(l) != 1) continue;
                var dominators = new DominatorInfo(graph);
                var redirected = 0;
                foreach (var block in graph.Blocks)
                {
                    if (!dominators.Dominates(equal, block)) continue;
                    foreach (var i in block.Instructions)
                        for (var k = 0; k < i.Operands.Count; k++)
                            if (i.Operands[k] is MemoryOperand { Base: LocalVariable b, Index: null, Addend: >= 0x10 } m && ReferenceEquals(b, l))
                            {
                                i.SetOperand(k, new MemoryOperand(klass, null, m.Addend, m.Scale));
                                redirected++;
                            }
                }
                if (redirected == 0) continue;
                read.OpCode = OpCode.IsInst;
                read.SetOperands(klass, type, l);
                read.NativeReadSize = 0;
                klass.Type = type;
                compare.OpCode = compare.OpCode == OpCode.CheckEqual ? OpCode.CheckNotEqual : OpCode.CheckEqual;
                compare.SetOperands(condition, klass, new Immediate(0));
                count++;
                continue;
            }
            if (equal.Successors.Count != 1 || other.Successors.Count != 1 || !ReferenceEquals(equal.Successors[0], other.Successors[0])) continue;
            var join = equal.Successors[0];
            var copies = equal.Instructions.Where(i => i.OpCode is not (OpCode.Nop or OpCode.Jump)).ToList();
            var zeros = other.Instructions.Where(i => i.OpCode is not (OpCode.Nop or OpCode.Jump)).ToList();
            if (copies is not [{ OpCode: OpCode.Move, NativeReadSize: 0, Operands: [LocalVariable x, LocalVariable copied] } copy] || !ReferenceEquals(copied, l)
                || zeros is not [{ OpCode: OpCode.Move, Operands: [LocalVariable x0, Immediate { Value: 0 }] }] || !ReferenceEquals(x, x0)
                || defCount.GetValueOrDefault(x) != 2 || method.ParameterLocals.Contains(x)) continue;
            // J dereferences x before anything with an effect
            var dereferenced = false;
            foreach (var i in join.Instructions)
            {
                if (i.OpCode is OpCode.Nop) continue;
                if (i is { OpCode: OpCode.Move, Operands: [LocalVariable, MemoryOperand { Base: LocalVariable b, Addend: >= 0x10 }] } && ReferenceEquals(b, x)
                    || i is { OpCode: OpCode.Move, Operands: [LocalVariable, FieldReference { Local: var fl }] } && ReferenceEquals(fl, x))
                { dereferenced = true; break; }
                if (i.Destination is not LocalVariable d || ReferenceEquals(d, x) || i.NativeReadSize > 0 || i.ImplicitDefinition != null
                    || !(i.OpCode == OpCode.Move && i.Operands[1] is LocalVariable or Immediate)) break;
            }
            if (!dereferenced) continue;
            read.OpCode = OpCode.IsInst;
            read.SetOperands(klass, type, l);
            read.NativeReadSize = 0;
            klass.Type = type;
            compare.OpCode = compare.OpCode == OpCode.CheckEqual ? OpCode.CheckNotEqual : OpCode.CheckEqual;
            compare.SetOperands(condition, klass, new Immediate(0));
            copy.SetOperand(1, klass);
            count++;
        }
        return count;
    }

    // the block's first effect is a NullReferenceException: `throw new NullReferenceException()`, or a read / write through a
    // local it set to 0 (only copies of constants before it)
    private static bool FaultsFirst(Block block)
    {
        var zeros = new HashSet<LocalVariable>();
        foreach (var i in block.Instructions)
        {
            if (i.OpCode == OpCode.Nop) continue;
            if (i is { OpCode: OpCode.Throw, Operands: [TypeAnalysisContext { FullName: "System.NullReferenceException" }] }) return true;
            if (i.Operands.Any(o => o is MemoryOperand { Base: LocalVariable b } && zeros.Contains(b))) return true;
            if (i is { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [LocalVariable z, Immediate { Value: 0 }] }) { zeros.Add(z); continue; }
            return false;
        }
        return false;
    }

    // `x = l` placed before `if (l == null) goto N` (the copy the native code makes for both edges): on the null edge x is null,
    // and on the other edge x is dead (every path redefines it before reading it) - the copy is a null for every read of x
    private static bool NullOnLiveEdge(MethodAnalysisContext method, Instruction copy, LocalVariable x, LocalVariable l)
    {
        var graph = method.ControlFlowGraph!;
        var block = graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(copy));
        if (block == null || block.Successors.Count != 2 || block.Successors.Distinct().Count() != 2) return false;
        var last = block.Instructions[^1];
        if (last is not { OpCode: OpCode.ConditionalJump, Operands: [var target, LocalVariable condition] }) return false;
        var at = block.Instructions.IndexOf(copy);
        // after the copy: neither l nor x written, x not read, the condition computed from l
        Instruction? test = null;
        foreach (var i in block.Instructions.Skip(at + 1).Take(block.Instructions.Count - at - 2))
        {
            if (ReferenceEquals(i.Destination, l) || ReferenceEquals(i.Destination, x) || i.Operands.Skip(i.Destination != null ? 1 : 0).Any(o => Reads(o, x))) return false;
            if (ReferenceEquals(i.Destination, condition)) test = i;
        }
        test ??= block.Instructions.Take(at).LastOrDefault(i => ReferenceEquals(i.Destination, condition));
        if (test is not { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var a, var b] }
            || !(ReferenceEquals(a, l) && b is Immediate { Value: 0 } || ReferenceEquals(b, l) && a is Immediate { Value: 0 })) return false;
        var taken = target switch { Block tb => tb, Instruction ti => graph.FindBlockByInstruction(ti), _ => null };
        if (taken == null || !block.Successors.Contains(taken)) return false;
        var nonNull = test.OpCode == OpCode.CheckEqual ? block.Successors.First(s => !ReferenceEquals(s, taken)) : taken;
        // x not live into the non-null successor
        var seen = new HashSet<Block>();
        var pending = new Stack<Block>();
        pending.Push(nonNull);
        while (pending.Count > 0)
        {
            var next = pending.Pop();
            if (!seen.Add(next)) continue;
            if (seen.Count > 256) return false;
            var defined = false;
            foreach (var i in next.Instructions)
            {
                if (i.Operands.Skip(i.Destination != null ? 1 : 0).Any(o => Reads(o, x)) || i.Destination is MemoryOperand m && Reads(m, x)) return false;
                if (ReferenceEquals(i.Destination, x)) { defined = true; break; }
            }
            if (defined) continue;
            if (next.Successors.Count == 0) continue;
            foreach (var successor in next.Successors) pending.Push(successor);
        }
        return true;
    }

    // `x = l` on the edge where l's class pointer equals typeof(T) (`ldr x9, [l]; cmp x9, T; csel x8, l, xzr, eq`): x holds an
    // object of exactly class T there. The copy's block has only the test block as predecessor and is entered on equality; the
    // class read is [l] (8 bytes, offset 0) in the test block; l is a parameter never assigned or has one definition.
    private static TypeAnalysisContext? ExactClassEdge(MethodAnalysisContext method, Instruction copy, LocalVariable l,
        Dictionary<LocalVariable, List<Instruction>> definitions)
    {
        var graph = method.ControlFlowGraph!;
        var lDefs = definitions.GetValueOrDefault(l)?.Count ?? 0;
        if (method.ParameterLocals.Contains(l) || l.IsThis ? lDefs != 0 : lDefs != 1) return null;
        var block = graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(copy));
        if (block is not { Predecessors: [var test] } || test.Successors.Count != 2 || test.Successors.Distinct().Count() != 2) return null;
        if (test.Instructions.Count == 0 || test.Instructions[^1] is not { OpCode: OpCode.ConditionalJump, Operands: [var target, LocalVariable condition] }) return null;
        var compare = test.Instructions.LastOrDefault(i => ReferenceEquals(i.Destination, condition));
        // (gap-typetail r8) the same select after the class-test recovery made its compare an isinst of the sealed class:
        // `k = l isinst T; c = k ==/!= null`, the copy entered on the non-null edge (UIManager.CastSprite: `(asset as Texture2D)`
        // then virtual get_width/get_height on the select's result)
        if (compare is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, LocalVariable tested, Immediate { Value: 0 }] }
            && test.Instructions.LastOrDefault(i => ReferenceEquals(i.Destination, tested)) is
                { OpCode: OpCode.IsInst, Operands: [_, TypeAnalysisContext sealedType, LocalVariable cast] }
            && ReferenceEquals(cast, l) && (definitions.GetValueOrDefault(tested)?.Count ?? 0) == 1
            && sealedType.IsSealed && !sealedType.IsInterface && !sealedType.IsValueType && sealedType is not GenericParameterTypeAnalysisContext
            && !sealedType.HasAnyGenericParameters() && SealedClassCastRecovery.ClosedTarget(sealedType)
            && sealedType is not (SzArrayTypeAnalysisContext or PointerTypeAnalysisContext or ByRefTypeAnalysisContext or RuntimeClassTypeAnalysisContext))
        {
            var takenArm = target switch { Block tb => tb, Instruction ti => graph.FindBlockByInstruction(ti), _ => null };
            if (takenArm == null || !test.Successors.Contains(takenArm)) return null;
            var nonNull = compare.OpCode == OpCode.CheckNotEqual ? takenArm : test.Successors.First(s => !ReferenceEquals(s, takenArm));
            return ReferenceEquals(nonNull, block) ? sealedType : null;
        }
        if (compare is not { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, LocalVariable klass, TypeAnalysisContext type] }
            || type.IsInterface || type.IsValueType || type is GenericParameterTypeAnalysisContext || type.HasAnyGenericParameters()) return null;
        var read = test.Instructions.LastOrDefault(i => ReferenceEquals(i.Destination, klass));
        if (read is not { OpCode: OpCode.Move, NativeReadSize: 8, Operands: [_, MemoryOperand { Base: LocalVariable r, Index: null, Addend: 0 }] }
            || !ReferenceEquals(r, l) || (definitions.GetValueOrDefault(klass)?.Count ?? 0) != 1) return null;
        var taken = target switch { Block tb => tb, Instruction ti => graph.FindBlockByInstruction(ti), _ => null };
        if (taken == null || !test.Successors.Contains(taken)) return null;
        var equal = compare.OpCode == OpCode.CheckEqual ? taken : test.Successors.First(s => !ReferenceEquals(s, taken));
        return ReferenceEquals(equal, block) ? type : null;
    }

    private static bool Reads(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        MemoryOperand m => ReferenceEquals(m.Base, local) || ReferenceEquals(m.Index, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Reads(f.Parent, local),
        AddressOf a => Reads(a.Target, local),
        ArrayAccess a => ReferenceEquals(a.Array, local) || Reads(a.Index, local),
        ArrayLength a => ReferenceEquals(a.Array, local),
        _ => false,
    };

    private static void AddressTaken(IOperand operand, HashSet<LocalVariable> into)
    {
        switch (operand)
        {
            case AddressOf { Target: LocalVariable l }: into.Add(l); break;
            case AddressOf a: AddressTaken(a.Target, into); break;
            case FieldReference { Parent: { } parent }: AddressTaken(parent, into); break;
        }
    }

    // `type` strictly derives from `ancestor` (a class) or implements it (an interface), through base classes and interface bases
    internal static bool Assignable(TypeAnalysisContext type, TypeAnalysisContext ancestor)
    {
        var seen = new HashSet<TypeAnalysisContext>();
        var pending = new Stack<TypeAnalysisContext>();
        pending.Push(type);
        while (pending.Count > 0 && seen.Count <= 256)
        {
            var current = pending.Pop();
            if (!seen.Add(current)) continue;
            if (!ReferenceEquals(current, type) && (TrivialConstructorRecovery.SameType(current, ancestor) || current.FullName == ancestor.FullName))
                return true;
            if (current.BaseType is { } baseType) pending.Push(baseType);
            if (ancestor.IsInterface)
                foreach (var i in current.InterfaceContexts)
                    if (i != null) pending.Push(i);
        }
        return false;
    }
}
