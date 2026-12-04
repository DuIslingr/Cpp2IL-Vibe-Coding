using System;
using System.Collections.Generic;
using System.Linq;
using System.Security.Cryptography;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Analysis;

// Do NOT turn a runtime array element class into a static isinst token.
// A proven following stelem.ref supplies the same runtime covariance check.
public static class CovariantArrayStoreRecovery
{
    private const string HelperHash = "93a0b8c8fe701340287e21b34675e26bfe4d03a475897d57d48e1560dc356e51";

    public static int Run(MethodAnalysisContext method)
    {
        _traceMethod = method.FullName;
        var app = method.AppContext;
        // (BDSP fork) 2019.4 too: element_class stays at Il2CppClass+0x40 there; an IsInst helper the key-function file names
        // stands in for the 2018.4 body hash
        if (app.Binary.PointerSizeBytes != 8 || !RuntimeMetadataLayout.IsVerifiedProfile(app.UnityVersion)) return 0;
        try
        {
            var keys = app.GetOrCreateKeyFunctionAddresses();
            var address = keys.il2cpp_vm_object_is_inst;
            var named = keys.Overridden.Contains(nameof(keys.il2cpp_vm_object_is_inst)) && address != 0;
            if (!named)
            {
            var offset = checked((int)app.Binary.MapVirtualAddressToRaw(address));
            var bytes = app.Binary.GetRawBinaryContent();
            if (offset < 0 || offset > bytes.Length - 0xf0) return 0;
            using var sha = Cpp2IL.Core.Utils.ManagedSha256.Create();
            if (string.Concat(sha.ComputeHash(bytes.Slice(offset, 0xf0).ToArray()).Select(b => b.ToString("x2"))) != HelperHash) return 0;
            }
        }
        catch (Exception) { return 0; }
        // (BDSP fork) reads of array.Length through a hoisted &array->max_length become ArrayLength first (the proof is
        // HoistedLength's; the pointer's add is then dead unless something else uses it)
        var cfgForLengths = method.ControlFlowGraph!;
        var lengths = 0;
        // (BDSP 2026-12-02) every definition of each local, built once: HoistedLength asked the whole graph per 4/8-byte load
        var definitionsOf = DefinitionsByDestination(cfgForLengths);
        foreach (var block in cfgForLengths.Blocks)
        foreach (var load in block.Instructions.ToArray())
        {
            if (load is { OpCode: OpCode.Move, NativeReadSize: 4, Operands: [LocalVariable lengthTarget, MemoryOperand lengthSource] }
                && HoistedLength(cfgForLengths, lengthSource, definitionsOf) is { } hoistedLength)
            {
                load.SetOperand(1, hoistedLength);
                lengthTarget.Type ??= app.SystemTypes.SystemInt32Type;
                lengths++;
            }
            // (BDSP fork) max_length is pointer-sized: an 8-byte read of it (ldr x9, [x22, #-8] through &arr[0]) is the
            // length widened - (long)array.Length (never negative, so either extension)
            else if (load is { OpCode: OpCode.Move, NativeReadSize: 8, Operands: [LocalVariable wideTarget, MemoryOperand wideSource] }
                && wideTarget.Type?.FullName is null or "System.Int64" or "System.UInt64"
                && HoistedLength(cfgForLengths, wideSource, definitionsOf) is { } wideLength)
            {
                var name = "hoisted_length_" + load.Index;
                var narrow = new LocalVariable(name, new Register(null, name), app.SystemTypes.SystemInt32Type);
                method.Locals.Add(narrow);
                var narrowMove = new Instruction(load.Index, OpCode.Move, narrow, wideLength);
                block.Instructions.Insert(block.Instructions.IndexOf(load), narrowMove);
                definitionsOf[narrow] = [narrowMove];
                wideTarget.Type ??= app.SystemTypes.SystemInt64Type;
                load.OpCode = OpCode.NumericConvert;
                load.SetOperands(wideTarget, wideTarget.Type, app.SystemTypes.SystemInt32Type, narrow);
                load.NativeReadSize = 0;
                lengths++;
            }
        }
        if (lengths > 0) DeadCodeEliminator.Run(method);
        SelectedElementStores(method);
        AnalysisProfiler.Here();
        var changes = 0;
        // (BDSP 2026-12-02) one index of the graph for all the guards, kept exact through each rewrite (quadratic before:
        // every guard's proof scanned the whole graph a dozen times, and a 100 KB table constructor has a thousand guards)
        MergeGuardTails(method.ControlFlowGraph!);
        _index = new GraphIndex(method.ControlFlowGraph!);
        try
        {
            foreach (var guard in method.ControlFlowGraph!.Blocks.ToArray())
                if (TryRecover(method, guard)) changes++;
        }
        finally { _index = null; }
        AnalysisProfiler.Here();
        if (changes != 0)
        {
            method.ControlFlowGraph.RemoveUnreachableBlocks();
            DeadCodeEliminator.Run(method);
        }
        return changes;
    }

    // (gap-memory r20) the helper call ended its block and the null test sits alone in the only successor (BattleCameraSystem
    // ..ctor): the two are one straight line - join them so the guard holds its own test
    private static void MergeGuardTails(ISILControlFlowGraph cfg)
    {
        var merged = false;
        foreach (var guard in cfg.Blocks.ToArray())
        {
            if (guard.Instructions.LastOrDefault(i => i.OpCode != OpCode.Nop) is not { OpCode: OpCode.Call, Operands: [StringLiteral { Value: "il2cpp_vm_object_is_inst" }, ..] }
                || guard.Successors is not [var tail] || tail.Predecessors is not [var only] || !ReferenceEquals(only, guard) || ReferenceEquals(tail, guard)
                || tail.Successors.Count != 2 || !tail.Instructions.All(i => i.OpCode is OpCode.Nop || PureFlag(i))) continue;
            guard.Instructions.AddRange(tail.Instructions);
            tail.Instructions = [];
            guard.Successors.Clear();
            foreach (var next in tail.Successors.ToArray())
            {
                guard.Successors.Add(next);
                next.Predecessors[next.Predecessors.IndexOf(tail)] = guard;
            }
            tail.Successors.Clear(); tail.Predecessors.Clear();
            guard.CalculateBlockType();
            merged = true;
        }
        if (merged) cfg.RemoveUnreachableBlocks();
    }

    // (gap-memory r20) one element store through an address chosen among elements (`if (t[0] == null) t[0] = x; else t[1] = x`
    // as P = t + 0x20 / P = t + 0x28 on the two paths, then one `str x, [P]` - EvDataManager.TrainerEyeCheck): a local P whose every
    // definition is `P = A + (0x20 + k * size)` (one SZArray local A of a reference or scalar element, A defined once and never
    // after any P definition, k >= 0) and whose only uses are whole-element stores `[P] = v` / loads `v = [P]` becomes an index
    // I (I = k at each definition) and the accesses A[I] - stelem / ldelem with their own bounds check, which the native code
    // made before forming P (an index the explicit check let through is in range)
    private static void SelectedElementStores(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } cfg) return;
        var defs = DefinitionsByDestination(cfg);
        var changed = false;
        foreach (var (pointer, pointerDefs) in defs.ToList())
        {
            if (pointerDefs.Count < 2 || pointer.Type is { } pt && pt is not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext)
                && pt.FullName is not ("System.Int64" or "System.UInt64" or "System.IntPtr")) continue;
            LocalVariable? array = null; var ks = new List<long>(); var ok = true; long size = 0;
            foreach (var d in pointerDefs)
            {
                if (d is not { OpCode: OpCode.Add, Operands: [_, LocalVariable { Type: SzArrayTypeAnalysisContext { ElementType: { } element } } a, Immediate { Value: var c }] }
                    || array != null && !ReferenceEquals(array, a)) { ok = false; break; }
                array = a;
                size = element.IsValueType ? (TypeSizes.IsScalarValueType(element) ? TypeSizes.UnboxedSize(element, 8) : 0) : 8;
                if (size <= 0 || c < 0x20 || (c - 0x20) % size != 0 || (c - 0x20) / size > int.MaxValue) { ok = false; break; }
                ks.Add((c - 0x20) / size);
            }
            if (!ok || array == null || !defs.TryGetValue(array, out var arrayDefs) && !method.ParameterLocals.Contains(array)) continue;
            if (arrayDefs is { Count: > 1 }) continue;
            // the array's one definition must not run after any P definition: it dominates them (or A is a parameter)
            if (arrayDefs is [var arrayDef])
            {
                var home = cfg.Blocks.FirstOrDefault(b => b.Instructions.Contains(arrayDef));
                var dominance = new DominatorInfo(cfg);
                if (home == null || pointerDefs.Any(d => cfg.Blocks.FirstOrDefault(b => b.Instructions.Contains(d)) is not { } db
                        || !(ReferenceEquals(db, home) ? home.Instructions.IndexOf(arrayDef) < home.Instructions.IndexOf(d) : dominance.Dominates(home, db)))) continue;
            }
            // the uses: whole-element accesses [P] only
            var uses = cfg.Instructions.Where(i => !pointerDefs.Contains(i) && i.Operands.Any(o => o is LocalVariable l && ReferenceEquals(l, pointer)
                || o is MemoryOperand m && (ReferenceEquals(m.Base, pointer) || ReferenceEquals(m.Index, pointer)))).ToList();
            if (uses.Count == 0 || uses.Any(u => !(u is { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable sb, Index: null, Addend: 0 }, var stored] }
                    && ReferenceEquals(sb, pointer) && u.NativeWriteSize == size && stored is not MemoryOperand
                || u is { OpCode: OpCode.Move, Operands: [LocalVariable, MemoryOperand { Base: LocalVariable lb, Index: null, Addend: 0 }] }
                    && ReferenceEquals(lb, pointer) && u.NativeReadSize == size))) continue;
            var name = "selected_index_" + pointer.Name;
            var index = new LocalVariable(name, new Register(null, name), method.AppContext.SystemTypes.SystemInt32Type);
            method.Locals.Add(index);
            for (var n = 0; n < pointerDefs.Count; n++)
            {
                pointerDefs[n].OpCode = OpCode.Move;
                pointerDefs[n].SetOperands(index, new Immediate(ks[n]));
            }
            foreach (var u in uses)
            {
                var slot = u.Operands[0] is MemoryOperand ? 0 : 1;
                u.SetOperand(slot, new ArrayAccess(array, index));
            }
            changed = true;
        }
        if (changed) DeadCodeEliminator.Run(method);
        SelectedReferences(method);
    }

    // (gap-memory r20) one access through an address that is an array element on one path and an object's field on another
    // (BattleObjectEntity.GetJoint: `return ok ? _locators[j] : transform` with the cached transform getter inlined - P = arr +
    // (j << 3) + 0x20 or P = this + 0x50, then one `ldr x0, [P]`): a local P whose every definition is such an address of ONE
    // element type T (reference or scalar; the field exactly of type T at its offset, the element index an int widened and
    // scaled by T's size) and whose only uses are whole accesses [P] becomes a `ref T` local (&arr[j] / &obj.field): the access
    // reads or writes the location at the time it runs, as the native one does
    private static void SelectedReferences(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } cfg) return;
        var defs = DefinitionsByDestination(cfg);
        var changed = false;
        foreach (var (pointer, pointerDefs) in defs.ToList())
        {
            if (pointerDefs.Count < 2 || pointer.Type != null && pointer.Type.FullName is not ("System.Int64" or "System.UInt64" or "System.IntPtr")) continue;
            TypeAnalysisContext? common = null; var targets = new List<IOperand>(); var ok = true;
            foreach (var d in pointerDefs)
            {
                if (d is not { OpCode: OpCode.Add, Operands: [_, LocalVariable basis, Immediate { Value: var offset }] }) { ok = false; break; }
                TypeAnalysisContext? type = null; IOperand? target = null;
                if (offset == 0x20 && defs.TryGetValue(basis, out var basisDefs) && basisDefs is [{ OpCode: OpCode.Add, Operands: [_, LocalVariable { Type: SzArrayTypeAnalysisContext { ElementType: { } element } } array, LocalVariable scaled] }]
                    && defs.TryGetValue(scaled, out var scaledDefs) && scaledDefs is [{ OpCode: OpCode.ShiftLeft, Operands: [_, LocalVariable widened, Immediate { Value: var shift }] }]
                    && (element.IsValueType ? (TypeSizes.IsScalarValueType(element) ? TypeSizes.UnboxedSize(element, 8) : 0) : 8) is var size and > 0 && (1L << (int)shift) == size)
                {
                    IOperand index = widened;
                    for (var hop = 0; hop < 3 && index is LocalVariable w && defs.TryGetValue(w, out var wd) && wd is [{ OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext to, TypeAnalysisContext from, var inner] }]
                         && TypeSizes.IsScalarValueType(to) && (from.IsEnumType || TypeSizes.IsScalarValueType(from)) && from.FullName is not ("System.Single" or "System.Double")
                         && TypeSizes.UnboxedSize(to, 8) >= TypeSizes.UnboxedSize(from.IsEnumType ? from.EnumUnderlyingType ?? from : from, 8); hop++) index = inner;
                    type = element; target = new AddressOf(new ArrayAccess(array, index));
                }
                else if (basis.Type is { IsValueType: false } owner && owner is not (SzArrayTypeAnalysisContext or ArrayTypeAnalysisContext or PointerTypeAnalysisContext
                             or ByRefTypeAnalysisContext or RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext)
                         && !owner.HasAnyGenericParameters() && owner is not GenericInstanceTypeAnalysisContext
                         && NestedFieldAccess.FindAddress(owner, basis, offset, 8, method) is { Parent: null } field && field.Offset == field.Field.Offset)
                { type = field.Field.FieldType; target = new AddressOf(field); }
                if (type == null || target == null || common != null && !TrivialConstructorRecovery.SameType(common, type))
                {
                    if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_COVARIANT") != null) System.Console.Error.WriteLine($"selected reference {pointer}: def {d} type {type?.FullName} common {common?.FullName}");
                    ok = false; break;
                }
                common = type; targets.Add(target);
            }
            if (!ok || common == null || common.IsValueType && !TypeSizes.IsScalarValueType(common)) continue;
            var width = common.IsValueType ? TypeSizes.UnboxedSize(common, 8) : 8;
            var uses = cfg.Instructions.Where(i => !pointerDefs.Contains(i) && i.Operands.Any(o => o is LocalVariable l && ReferenceEquals(l, pointer)
                || o is MemoryOperand m && (ReferenceEquals(m.Base, pointer) || ReferenceEquals(m.Index, pointer)))).ToList();
            if (uses.Count == 0 || uses.Any(u => !(u is { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable sb, Index: null, Addend: 0 }, var stored] }
                    && ReferenceEquals(sb, pointer) && (u.NativeWriteSize is 0 || u.NativeWriteSize == width) && stored is not MemoryOperand
                || u is { OpCode: OpCode.Move, Operands: [LocalVariable, MemoryOperand { Base: LocalVariable lb, Index: null, Addend: 0 }] }
                    && ReferenceEquals(lb, pointer) && (u.NativeReadSize is 0 || u.NativeReadSize == width)))) continue;
            if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_COVARIANT") != null) System.Console.Error.WriteLine($"selected reference {pointer} -> ref {common.FullName}");
            pointer.Type = new ByRefTypeAnalysisContext(common);
            for (var n = 0; n < pointerDefs.Count; n++)
            {
                pointerDefs[n].OpCode = OpCode.Move;
                pointerDefs[n].SetOperands(pointer, targets[n]);
            }
            changed = true;
        }
        if (changed) DeadCodeEliminator.Run(method);
    }

    // Structural proof is separate from the native profile gate for unit tests.
    public static bool TryRecover(MethodAnalysisContext method, Block guard)
    {
        var cfg = method.ControlFlowGraph!;

        var calls = guard.Instructions.Where(i => i.IsCall).ToArray();
        // (gap-memory r20) other calls BEFORE the helper in the guard block run either way (BattleCameraSystem..ctor:
        // SetListenerRotation, then Cameras[type] = camera's check): only the last call is the guard's
        if (calls.Length > 1 && calls[^1] is { OpCode: OpCode.Call, Operands: [StringLiteral { Value: "il2cpp_vm_object_is_inst" }, ..] }) calls = [calls[^1]];
        // (BDSP 2026-12-02) the whole-graph definition map only for a block that holds the helper call (it was built for every
        // block: quadratic on 100 KB static constructors); the same refusal otherwise
        if (calls.Length != 1 || calls[0] is not { OpCode: OpCode.Call,
            Operands: [StringLiteral { Value: "il2cpp_vm_object_is_inst" }, LocalVariable, _, _, ..] }) return calls.Length != 0 && Fail(71);
        var graphIndex = Active(cfg);
        IReadOnlyDictionary<LocalVariable, Instruction> defs = graphIndex != null ? graphIndex.Single : cfg.Instructions.Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!).Where(g => g.Count() == 1)
            .ToDictionary(g => g.Key, g => g.Single());
        AnalysisProfiler.Here();
        if (calls.Length != 1 || calls[0] is not { OpCode: OpCode.Call,
            Operands: [StringLiteral { Value: "il2cpp_vm_object_is_inst" }, LocalVariable result, var value,
                var elementClass, ..] } call
            || ResolveSnapshot(cfg,guard,call,elementClass,8) is not
                MemoryOperand { Base: LocalVariable klass, Addend: 0x40, Index: null }
            || value is not LocalVariable && value is not StringLiteral
                && value is not FieldReference { Field.FieldType: { IsValueType: false,
                    Type: Il2CppTypeEnum.IL2CPP_TYPE_CLASS or Il2CppTypeEnum.IL2CPP_TYPE_STRING
                        or Il2CppTypeEnum.IL2CPP_TYPE_OBJECT or Il2CppTypeEnum.IL2CPP_TYPE_SZARRAY
                        or Il2CppTypeEnum.IL2CPP_TYPE_ARRAY or Il2CppTypeEnum.IL2CPP_TYPE_GENERICINST } }
            || !defs.TryGetValue(klass, out var klassDef)
            || klassDef is not { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: LocalVariable array, Addend: 0, Index: null }] }
            || array.Type is not SzArrayTypeAnalysisContext represented || represented.ElementType.IsValueType
            || klass.Type != null && (klass.Type is not RuntimeClassTypeAnalysisContext knownClass
                || !TrivialConstructorRecovery.SameType(knownClass.RepresentedType, represented))) return Fail(72);
        // ArrayRecovery can establish the allocation's SZArray type only after
        // the type fixpoint. Its exact unique [array+0] definition still proves
        // the runtime class load; do not guess a static element type or mutate
        // an unknown handle into a CIL isinst token. Contradictory known types
        // and multiply defined handles continue to fail closed.
        AnalysisProfiler.Here();
        if (graphIndex != null ? graphIndex.UsedOutside(result, guard)
            : cfg.Instructions.Where(i => !guard.Instructions.Contains(i)).Any(i => i.Operands.Any(o =>
            !(o is LocalVariable && ReferenceEquals(o, i.Destination)) && Contains(o, result)))) return Fail(79);
        AnalysisProfiler.Here();
        // Even a local copy can make the tested result escape via a second
        // variable. Only the exact null predicate may consume the result.
        if (guard.Instructions.Where(i => !ReferenceEquals(i, call)).Any(i => i.Operands.Any(o => Contains(o, result))
            && !(i.OpCode is OpCode.CheckEqual or OpCode.CheckNotEqual && i.Operands is [_, var left, var right]
                && ((ReferenceEquals(left, result) && right is Immediate { Value: 0 })
                    || (ReferenceEquals(right, result) && left is Immediate { Value: 0 }))))) return Fail(85);
        if (guard.Instructions.Skip(guard.Instructions.IndexOf(call) + 1).Any(i => i.OpCode != OpCode.Nop
            && !PureFlag(i) && !(i.OpCode == OpCode.Move && i.Destination is LocalVariable))) return Fail(87);
        var dependent = new HashSet<LocalVariable> { result };
        bool grew;
        do
        {
            grew = false;
            foreach (var i in guard.Instructions.Where(i => !ReferenceEquals(i, call)))
                if (i.Destination is LocalVariable destination
                    && i.Sources.Any(o => dependent.Any(local => Contains(o, local)))) grew |= dependent.Add(destination);
        } while (grew);
        AnalysisProfiler.Here();
        if (graphIndex != null ? dependent.Any(local => graphIndex.UsedOutside(local, guard))
            : cfg.Instructions.Where(i => !guard.Instructions.Contains(i)).Any(i => i.Operands.Any(o =>
            !(o is LocalVariable && ReferenceEquals(o, i.Destination)) && dependent.Any(local => Contains(o, local))))) return Fail(98);
        AnalysisProfiler.Here();
        if (!Branch(cfg, guard, defs, result, out var success, out var failure)
            // (BDSP fork) clang shares ONE ArrayTypeMismatch throw block between all the
            // element stores of an array initializer; only this guard's edge to it is removed.
            || !PlainThrow(cfg, failure, "System.ArrayTypeMismatchException")) return Fail(102);
        AnalysisProfiler.Here();

        var visited = new HashSet<Block>();
        IOperand? boundsIndex = null;
        Instruction? boundsComparison = null;
        var current = success;
        var found = false;
        // (BDSP fork) phi copies of the tested value on the success path (`v = "literal"` before
        // the merge into the store block) name the same reference on this path
        var aliases = new HashSet<LocalVariable>();
        while (visited.Add(current) && visited.Count <= 6)
        {
            foreach (var instruction in current.Instructions)
            {
                if (instruction.OpCode == OpCode.Nop) continue;
                if (instruction is { OpCode: OpCode.Move, Operands: [ArrayAccess access, var stored] })
                {
                    if (!ReferenceEquals(access.Array, array)
                        || !SameReferenceValue(stored, value) && !(stored is LocalVariable copy && aliases.Contains(copy))
                        || (boundsIndex != null && !SameIndex(access.Index, boundsIndex) && !Widened(access.Index, boundsIndex, defs)
                            && !SameZeroExtended(access.Index, boundsIndex, defs)
                            && !SameExpression(cfg, access.Index, boundsIndex, defs)
                            && !Word32ArrayIndexProof.SameIndex(method,boundsComparison,boundsIndex,access.Index,instruction)))
                    {
                        if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_COVARIANT") is { } f && f != "1" && _traceMethod?.Contains(f) == true)
                            System.Console.Error.WriteLine($"  L122 array {access.Array}=={array}:{ReferenceEquals(access.Array, array)} stored {stored} value {value} same {SameReferenceValue(stored, value)} index {access.Index} bounds {boundsIndex}");
                        return Fail(122);
                    }
                    found = true; break;
                }
                if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable alias, var copied] }
                    && !ReferenceEquals(alias, array) && (SameReferenceValue(copied, value)
                        || copied is LocalVariable chained && aliases.Contains(chained)))
                { aliases.Add(alias); continue; }
                if (instruction.Destination is LocalVariable overwritten && aliases.Contains(overwritten)) return Fail(129);
                if (!PureFlag(instruction) && instruction.OpCode != OpCode.Jump
                    && !PureBoundsCalculation(instruction,array,cfg,current,defs)
                    && !Word32ArrayIndexProof.PureConversion(method,instruction))
                { if(System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_COVARIANT")=="1") System.Console.Error.WriteLine("covariant L132 "+instruction.OpCode+" | "+instruction); return Fail(132); }
            }
            if (found) break;
            if (current.Successors.Count == 1) { current = current.Successors[0]; continue; }
            if (boundsIndex != null || current.Successors.Count != 2
                || current.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump, Operands: [Block target, var condition] }) return Fail(137);
            var invert = false;
            var comparison = ResolveFlag(condition, defs, ref invert);
            IOperand index;
            bool passOnTarget;
            if (comparison is { OpCode: OpCode.CheckLess, Operands: [_, var testedIndex, var testedLength] }
                && ResolveSnapshot(cfg,current,comparison,testedLength,4) is ArrayLength length
                && ReferenceEquals(length.Array,array))
            { index=testedIndex; passOnTarget=!invert; }
            else if (comparison is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual,
                    Operands: [_, var zeroLengthOperand, Immediate { Value: 0 }] }
                && ResolveSnapshot(cfg,current,comparison,zeroLengthOperand,4) is ArrayLength zeroLength
                && ReferenceEquals(zeroLength.Array,array))
            {
                // SZArray length is nonnegative. A constant-index-zero store
                // checks length != 0 without materializing 0 < length.
                index=new Immediate(0);
                passOnTarget=(comparison.OpCode==OpCode.CheckNotEqual)!=invert;
            }
            else if (TryCompoundBounds(comparison,defs,array,cfg,current,out var compoundIndex,out var negated))
            { index=compoundIndex; passOnTarget=!invert!=negated; }
            else if (boundsIndex == null && MultiPathStore(method, cfg, success, array, value, defs)) { found = true; break; }
            else return Fail(158);
            var pass = passOnTarget ? target : current.Successors.Single(b => !ReferenceEquals(b, target));
            var fail = current.Successors.Single(b => !ReferenceEquals(b, pass));
            if (!PlainThrow(cfg, fail, "System.IndexOutOfRangeException")) return Fail(161);
            boundsIndex = index; boundsComparison = comparison; current = pass;
        }
        AnalysisProfiler.Here();
        if (!found) return Fail(164);
        var jump = guard.Instructions.Last();
        var phis = failure.Instructions.Where(i => i.OpCode == OpCode.Phi).ToArray();
        // (each instruction counted as often as the reachable blocks hold it, as the scans counted it)
        var callTimes = graphIndex?.Forget(call) ?? 0; var jumpTimes = graphIndex?.Forget(jump) ?? 0;
        var phiTimes = phis.Select(phi => graphIndex?.Forget(phi) ?? 0).ToArray();
        call.OpCode = OpCode.Nop; call.SetOperands();
        jump.OpCode = OpCode.Jump;
        jump.SetOperands(success);
        cfg.RemoveEdge(guard, failure); guard.CalculateBlockType();
        graphIndex?.Learn(call, callTimes); graphIndex?.Learn(jump, jumpTimes);
        for (var n = 0; n < phis.Length; n++) graphIndex?.Learn(phis[n], phiTimes[n]);
        graphIndex?.CheckReachability(failure);
        return true;
    }

    // (gap-memory r20) the store after a non-bounds branch (`if (t[0] == null) t[0] = x; else t[1] = x` with ONE hoisted covariance
    // check - EvDataManager.TrainerEyeCheck): every path from the guard's success, through blocks of pure flags / length reads /
    // element reads of the array / constant index moves / jumps, ends at a store `array[i] = value` (or leaves to a plain
    // IndexOutOfRange throw). Each such store is a stelem.ref doing the same runtime covariance check, so the guard is redundant
    // as in the single-path case.
    private static bool MultiPathStore(MethodAnalysisContext method, ISILControlFlowGraph cfg, Block success, LocalVariable array, IOperand value,
        IReadOnlyDictionary<LocalVariable, Instruction> defs)
    {
        var seen = new HashSet<Block>(); var work = new Stack<Block>(); work.Push(success); var stores = 0;
        while (work.TryPop(out var block))
        {
            if (!seen.Add(block)) continue;
            if (seen.Count > 12) return false;
            var stored = false;
            foreach (var instruction in block.Instructions)
            {
                if (instruction.OpCode is OpCode.Nop or OpCode.Jump || PureFlag(instruction)) continue;
                if (instruction is { OpCode: OpCode.Move, Operands: [ArrayAccess access, var v] })
                {
                    if (!ReferenceEquals(access.Array, array) || !SameReferenceValue(v, value)) return false;
                    stored = true; stores++; break;
                }
                if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable, Immediate] }) continue;
                if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable, ArrayLength length] } && ReferenceEquals(length.Array, array)) continue;
                if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable read, ArrayAccess { Array: var readArray }] } && ReferenceEquals(readArray, array)
                    && !ReferenceEquals(read, array)) continue;
                if (PureBoundsCalculation(instruction, array, cfg, block, defs)) continue;
                return false;
            }
            if (stored) continue;
            if (block.Successors.Count == 0) return false;
            foreach (var next in block.Successors)
            {
                if (ReferenceEquals(next, success)) return false;   // a loop back
                if (PlainThrow(cfg, next, "System.IndexOutOfRangeException")) continue;
                work.Push(next);
            }
        }
        return stores > 0;
    }

    [System.ThreadStatic] private static string? _traceMethod;
    // CPP2IL_TRACE_COVARIANT=1 (all) or a substring of the method's full name
    private static bool Fail(int line)
    {
        var filter = System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_COVARIANT");
        if (filter == "1" || filter != null && _traceMethod != null && _traceMethod.Contains(filter))
            System.Console.Error.WriteLine("covariant fail L" + line + " " + _traceMethod);
        return false;
    }

    private static bool PureFlag(Instruction i) => i.OpCode is OpCode.Not or OpCode.ConditionalJump
        || i.OpCode is >= OpCode.CheckEqual and <= OpCode.CheckLessOrEqual;

    // Recognition only: retained loads are not substituted into the graph or
    // moved across effects. Only one same-block, exact-width definition before
    // its consumer can identify the snapshot's source.
    private static IOperand? ResolveSnapshot(ISILControlFlowGraph cfg,Block block,Instruction consumer,
        IOperand operand,int width)
    {
        if(operand is not LocalVariable snapshot)return operand;
        if(width==4 && SameLength(cfg,snapshot) is { } same)return same;
        var index=Active(cfg);
        var definitions=index!=null?index.DefinitionsOf(snapshot).ToArray():cfg.Instructions.Where(i=>ReferenceEquals(i.Destination,snapshot)).ToArray();
        if(definitions.Length!=1 || definitions[0] is not
            {OpCode:OpCode.Move,Operands:[_,var source]} load || load.NativeReadSize!=width
            || !block.Instructions.Contains(load))return null;
        var start=block.Instructions.IndexOf(load);var end=block.Instructions.IndexOf(consumer);
        if(end<=start || block.Instructions.Skip(start+1).Take(end-start-1).Any(i=>i.IsCall)
            || (index!=null?index.Escapes(snapshot):cfg.Instructions.Any(i=>i.Operands.Any(o=>AddressEscapes(o,snapshot)))))return null;
        return width==4 && HoistedLength(cfg,source) is { } hoisted ? hoisted : source;
    }

    // (BDSP fork) clang keeps &array->max_length (array + 24) in a register across a loop and reads the length
    // through it: [p] is array.Length when every definition of p is `p = array + k` (one array local, one k,
    // k + addend = 24) and every redefinition of the array is followed in its block by p's re-derivation with no
    // read of p in between (so p always points into the CURRENT array).
    private static Dictionary<LocalVariable,List<Instruction>> DefinitionsByDestination(ISILControlFlowGraph cfg)
    {
        var map=new Dictionary<LocalVariable,List<Instruction>>(ReferenceEqualityComparer.Instance);
        foreach(var instruction in cfg.Instructions)
            if(instruction.Destination is LocalVariable local)
            {
                if(!map.TryGetValue(local,out var list))map[local]=list=[];
                list.Add(instruction);
            }
        return map;
    }

    private static ArrayLength? HoistedLength(ISILControlFlowGraph cfg,IOperand source,
        Dictionary<LocalVariable,List<Instruction>>? definitionsOf=null)
    {
        if(source is not MemoryOperand { Base: LocalVariable pointer, Index: null, Scale: 0, Addend: var addend })return null;
        var index=Active(cfg);
        var definitions=definitionsOf!=null
            ? (definitionsOf.TryGetValue(pointer,out var known)?known.ToArray():[])
            : index!=null ? index.DefinitionsOf(pointer).ToArray()
            : cfg.Instructions.Where(i=>ReferenceEquals(i.Destination,pointer)).ToArray();
        LocalVariable? array=null;
        foreach(var definition in definitions)
        {
            if(definition is not { OpCode: OpCode.Add, NativeReadSize: 0, NativeWriteSize: 0,
                    Operands: [_, LocalVariable { Type: SzArrayTypeAnalysisContext } candidate, Immediate { Value: var displacement }] }
                || displacement+addend!=24 || array!=null && !ReferenceEquals(array,candidate))return null;
            array=candidate;
        }
        if(array==null)return null;
        // (BDSP fork) an array defined once (or a parameter never written) is the only array any pointer from it can name
        if((index!=null?index.DefinitionsOf(array).Count:cfg.Instructions.Count(i=>ReferenceEquals(i.Destination,array)))<=1)return new ArrayLength(array);
        foreach(var block in cfg.Blocks)
            for(var n=0;n<block.Instructions.Count;n++)
            {
                if(!ReferenceEquals(block.Instructions[n].Destination,array))continue;
                var rederived=false;
                for(var m=n+1;m<block.Instructions.Count && !rederived;m++)
                {
                    var later=block.Instructions[m];
                    if(definitions.Contains(later)){rederived=true;break;}
                    if(later.Operands.Any(o=>!ReferenceEquals(o,later.Destination) && Contains(o,pointer))
                        || ReferenceEquals(later.Destination,array))return null;
                }
                if(!rederived)return null;
            }
        return new ArrayLength(array);
    }

    // (BDSP fork) a length snapshot re-read on several paths (`len = arr.Length` before the loop and again in the store
    // block): when EVERY definition reads the length of one array local that is itself defined at most once (or a
    // parameter never written), the snapshot is that array's Length wherever it is read - an array's length never changes
    private static ArrayLength? SameLength(ISILControlFlowGraph cfg,LocalVariable snapshot)
    {
        LocalVariable? array=null;
        var index=Active(cfg);
        foreach(var definition in index!=null?index.DefinitionsOf(snapshot):cfg.Instructions.Where(i=>ReferenceEquals(i.Destination,snapshot)))
        {
            if(definition is not {OpCode:OpCode.Move,Operands:[_,ArrayLength length],NativeReadSize:4 or 0}
                || array!=null && !ReferenceEquals(array,length.Array))return null;
            array=length.Array;
        }
        if(index!=null)
        {
            if(array==null || index.DefinitionsOf(array).Count>1 || index.ImplicitlyDefined(snapshot) || index.ImplicitlyDefined(array)
                || index.Escapes(snapshot) || index.Escapes(array))return null;
            return new ArrayLength(array);
        }
        if(array==null || cfg.Instructions.Count(i=>ReferenceEquals(i.Destination,array))>1
            || cfg.Instructions.Any(i=>i.ImplicitDefinition is { } d && (d.Number==snapshot.Register.Number && d.Name==snapshot.Register.Name
                || d.Number==array.Register.Number && d.Name==array.Register.Name))
            || cfg.Instructions.Any(i=>i.Operands.Any(o=>AddressEscapes(o,snapshot) || AddressEscapes(o,array))))return null;
        return new ArrayLength(array);
    }

    private static bool AddressEscapes(IOperand operand,LocalVariable local) => operand switch
    {
        AddressOf address => Contains(address.Target,local),
        MemoryOperand memory => memory.Base!=null && AddressEscapes(memory.Base,local)
            || memory.Index!=null && AddressEscapes(memory.Index,local),
        ArrayAccess access => AddressEscapes(access.Index,local),
        FieldReference field => field.Parent!=null && AddressEscapes(field.Parent,local),
        _ => false
    };

    private static bool PureBoundsCalculation(Instruction instruction,LocalVariable array,
        ISILControlFlowGraph cfg,Block block,IReadOnlyDictionary<LocalVariable,Instruction> defs) => instruction switch
    {
        {OpCode:OpCode.Move,Operands:[LocalVariable snapshot,ArrayLength length],NativeReadSize:4}
            => ReferenceEquals(length.Array,array) && (defs.TryGetValue(snapshot,out var definition)
                && ReferenceEquals(definition,instruction)
                && !EscapesAnywhere(cfg,snapshot)
                || SameLength(cfg,snapshot) is { } same && ReferenceEquals(same.Array,array)),
        // (BDSP fork) the same length read through a hoisted &array->max_length
        {OpCode:OpCode.Move,Operands:[LocalVariable hoistedSnapshot,MemoryOperand hoisted],NativeReadSize:4}
            => HoistedLength(cfg,hoisted) is { } hoistedLength && ReferenceEquals(hoistedLength.Array,array)
                && defs.TryGetValue(hoistedSnapshot,out var hoistedDefinition) && ReferenceEquals(hoistedDefinition,instruction)
                && !EscapesAnywhere(cfg,hoistedSnapshot),
        // ... and that pointer's own computation
        {OpCode:OpCode.Add,NativeReadSize:0,NativeWriteSize:0,Operands:[LocalVariable,LocalVariable addressed,Immediate { Value: 24 }]}
            => ReferenceEquals(addressed,array),
        { OpCode: OpCode.Subtract, Operands: [LocalVariable { Type.FullName: "System.Int32" },
            var lengthOperand,Immediate { Value: >=0 and <=int.MaxValue }] }
            => ResolveSnapshot(cfg,block,instruction,lengthOperand,4) is ArrayLength length
                && ReferenceEquals(length.Array,array),
        // (BDSP fork) length - idx for the Z half of a variable-index B.LS check
        { OpCode: OpCode.Subtract, Operands: [LocalVariable, var variableLengthOperand, LocalVariable or Immediate { Value: >=0 and <=int.MaxValue }] }
            => ResolveSnapshot(cfg,block,instruction,variableLengthOperand,4) is ArrayLength variableLength
                && ReferenceEquals(variableLength.Array,array),
        // (BDSP fork) integer widening/narrowing of the index (conv.* never throws)
        { OpCode: OpCode.NumericConvert, Operands: [LocalVariable, TypeAnalysisContext { FullName: "System.Byte" or "System.UInt16" or "System.UInt32"
                or "System.Int32" or "System.UInt64" or "System.Int64" }, TypeAnalysisContext { FullName: "System.Byte" or "System.UInt16"
                or "System.UInt32" or "System.Int32" or "System.UInt64" or "System.Int64" }, LocalVariable or Immediate] } => true,
        // (BDSP fork) integer arithmetic by a constant (an induction offset turned back into an index: (off - 32) / 8)
        // writes only its own local and never throws (no division by 0 or -1)
        { OpCode: OpCode.Add or OpCode.Subtract or OpCode.Multiply, Operands: [LocalVariable { Type: { } t1 }, LocalVariable, Immediate] }
            when t1.FullName is "System.Int32" or "System.Int64" => true,
        { OpCode: OpCode.Divide, Operands: [LocalVariable { Type: { } t2 }, LocalVariable, Immediate { Value: > 0 }] }
            when t2.FullName is "System.Int32" or "System.Int64" => true,
        { OpCode: OpCode.And or OpCode.Or, Operands: [LocalVariable { Type.FullName: "System.Boolean" },
            LocalVariable { Type.FullName: "System.Boolean" },LocalVariable { Type.FullName: "System.Boolean" }] } => true,
        _ => false
    };

    // ARM64 HI after CMP length,k is represented as (!C-borrow && !Z).
    // Require BOTH predicates and the identical array/constant: length>=k
    // and (length-k)!=0 imply length>k. Never accept a mere length!=k test.
    private static bool TryCompoundBounds(Instruction? comparison,IReadOnlyDictionary<LocalVariable,Instruction> defs,
        LocalVariable array,ISILControlFlowGraph cfg,Block block,out IOperand index,out bool negated)
    {
        index=new Immediate(0);
        // (BDSP fork) B.LS to the failure gives the complement: (!C || Z) == !(C && !Z)
        negated=comparison is { OpCode: OpCode.Or };
        if(comparison is not { OpCode: OpCode.And or OpCode.Or, Operands: [_,var left,var right] })return false;
        var flip=negated;
        return Match(left,right,out index) || Match(right,left,out index);
        // (BDSP fork) the bound may also be a variable index: CMP length, idx; B.LS fail (the same idx local in both)
        bool Match(IOperand lowerOperand,IOperand unequalOperand,out IOperand constant)
        {
            constant=new Immediate(0);
            var lowerInvert=flip;var unequalInvert=flip;
            var lower=ResolveFlag(lowerOperand,defs,ref lowerInvert);
            var unequal=ResolveFlag(unequalOperand,defs,ref unequalInvert);
            if(lower is not { OpCode: OpCode.CheckLess,Operands: [_,var lowerLengthOperand,var bound] }
                || bound is not (Immediate { Value: >=0 and <=int.MaxValue } or LocalVariable { Type.FullName: "System.Int32" or "System.UInt32" })
                || ResolveSnapshot(cfg,block,lower,lowerLengthOperand,4) is not ArrayLength lowerLength
                || !lowerInvert || !ReferenceEquals(lowerLength.Array,array)
                || unequal is not { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual,
                    Operands: [_,LocalVariable difference,Immediate { Value: 0 }] }
                || (unequal.OpCode==OpCode.CheckNotEqual)==unequalInvert
                || !defs.TryGetValue(difference,out var subtraction)
                || subtraction is not { OpCode: OpCode.Subtract,
                    Operands: [_,var differenceLengthOperand,var differenceBound] }
                || ResolveSnapshot(cfg,block,subtraction,differenceLengthOperand,4) is not ArrayLength differenceLength
                || !ReferenceEquals(differenceLength.Array,array) || !SameIndex(differenceBound,bound))return false;
            constant=bound;return true;
        }
    }

    // (BDSP) the store's 64-bit index is the sign-extension (through copies) of the bounds-checked Int32: after the unsigned
    // bounds check it is non-negative, so both name the same element
    private static bool Widened(IOperand index, IOperand bounds, IReadOnlyDictionary<LocalVariable, Instruction> defs)
    {
        var current = index;
        for (var depth = 0; depth < 6 && current is LocalVariable local && defs.TryGetValue(local, out var d); depth++)
        {
            if (ReferenceEquals(current, bounds)) return true;
            if (d is { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] }) { current = copied; continue; }
            if (d is { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext { FullName: "System.Int64" }, TypeAnalysisContext { FullName: "System.Int32" }, var narrow] })
            { current = narrow; continue; }
            // INTEGER_EXTEND_NARROW: (int)(ulong)x of an Int32 x is x itself
            if (d is { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext { FullName: "System.Int32" }, TypeAnalysisContext { FullName: "System.UInt64" or "System.Int64" }, LocalVariable { Type.FullName: "System.Int32" } same] })
            { current = same; continue; }
            break;
        }
        return ReferenceEquals(current, bounds);
    }

    // (BDSP fork) zero-extensions keep the value: (uint)(ushort)i and (ulong)(ushort)i name the same element
    private static bool SameZeroExtended(IOperand a, IOperand b, IReadOnlyDictionary<LocalVariable, Instruction> defs)
    {
        IOperand Root(IOperand operand)
        {
            for (var depth = 0; depth < 6 && operand is LocalVariable local && defs.TryGetValue(local, out var d); depth++)
            {
                if (d is { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] }) { operand = copied; continue; }
                if (d is { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext to, TypeAnalysisContext from, LocalVariable inner] }
                    && from.FullName is "System.Byte" or "System.UInt16" or "System.UInt32"
                    && inner.Type?.FullName == from.FullName
                    && Width(to) >= Width(from) && Width(from) > 0)
                { operand = inner; continue; }
                break;
            }
            return operand;
        }
        static int Width(TypeAnalysisContext t) => t.FullName switch
        {
            "System.Byte" => 1, "System.UInt16" => 2, "System.UInt32" or "System.Int32" => 4, "System.UInt64" or "System.Int64" => 8, _ => 0,
        };
        var ra = Root(a); var rb = Root(b);
        return ra is LocalVariable && ReferenceEquals(ra, rb);
    }

    // (BDSP fork) two single-definition locals computing the same pure integer expression of the same unchanging
    // inputs (`i1 = pokeID & 255` for the bound check, `i2 = pokeID & 255` for the store): equal values
    private static bool SameExpression(ISILControlFlowGraph cfg,IOperand a,IOperand b,IReadOnlyDictionary<LocalVariable,Instruction> defs)
    {
        bool Stable(IOperand o) => o is Immediate || o is LocalVariable l
            && (Active(cfg) is { } index
                ? (defs.ContainsKey(l) || index.DefinitionsOf(l).Count==0) && !index.ImplicitlyDefined(l) && !index.Escapes(l)
                : (defs.ContainsKey(l) || !cfg.Instructions.Any(i=>ReferenceEquals(i.Destination,l)))
            && !cfg.Instructions.Any(i=>i.ImplicitDefinition is { } d && d.Number==l.Register.Number && d.Name==l.Register.Name)
            && !cfg.Instructions.Any(i=>i.Operands.Any(x=>AddressEscapes(x,l) || x is AddressOf { Target: LocalVariable t } && ReferenceEquals(t,l))));
        bool Same(IOperand x,IOperand y) => ReferenceEquals(x,y) || x is Immediate p && y is Immediate q && p.Value==q.Value
            || x is TypeAnalysisContext tx && y is TypeAnalysisContext ty && tx.FullName==ty.FullName;
        if(a is not LocalVariable la || b is not LocalVariable lb || !defs.TryGetValue(la,out var da) || !defs.TryGetValue(lb,out var db)
            || da.OpCode!=db.OpCode || da.OpCode is not (OpCode.And or OpCode.Add or OpCode.Subtract or OpCode.NumericConvert)
            || da.Operands.Count!=db.Operands.Count || da.NativeReadSize!=0 || db.NativeReadSize!=0
            // (`and w22, w1, #0xff` and `and x23, x1, #0xff` agree: a mask below 2^32 clears the high half either way)
            || da.NativeArithmeticSize!=db.NativeArithmeticSize && !(da.OpCode==OpCode.And
                && da.Operands[2] is Immediate { Value: >= 0 and <= 0xFFFFFFFFL } && db.Operands[2] is Immediate { Value: >= 0 and <= 0xFFFFFFFFL })
            || !TrivialConstructorRecovery.SameType(la.Type!,lb.Type!) && !(la.Type==null && lb.Type==null))return false;
        for(var n=1;n<da.Operands.Count;n++)
            if(!Same(da.Operands[n],db.Operands[n]) || da.Operands[n] is LocalVariable && !Stable(da.Operands[n]))return false;
        return true;
    }

    private static bool SameIndex(IOperand a,IOperand b) => ReferenceEquals(a,b)
        || a is Immediate left && b is Immediate right && left.Value==right.Value;

    private static bool SameReferenceValue(IOperand a,IOperand b) => ReferenceEquals(a,b) || (a,b) switch
    {
        (StringLiteral left,StringLiteral right) => left.Value==right.Value,
        (FieldReference left,FieldReference right) => ReferenceEquals(left.Field,right.Field)
            && ReferenceEquals(left.Local,right.Local) && left.Offset==right.Offset
            && (left.Parent==null && right.Parent==null || left.Parent!=null && right.Parent!=null
                && SameReferenceValue(left.Parent,right.Parent)),
        _ => false
    };

    private static Instruction? ResolveFlag(IOperand operand, IReadOnlyDictionary<LocalVariable, Instruction> defs, ref bool invert)
    {
        var seen = new HashSet<LocalVariable>();
        while (operand is LocalVariable local && seen.Add(local) && defs.TryGetValue(local, out var definition))
        {
            if (definition is { OpCode: OpCode.Not, Operands: [_, LocalVariable source] }
                && local.Type?.FullName == "System.Boolean" && source.Type?.FullName == "System.Boolean")
            { invert = !invert; operand = source; continue; }
            return definition;
        }
        return null;
    }

    private static bool Branch(ISILControlFlowGraph cfg, Block guard, IReadOnlyDictionary<LocalVariable, Instruction> defs,
        LocalVariable result, out Block success, out Block failure)
    {
        success = failure = cfg.ExitBlock;
        if (guard.Successors.Count != 2 || guard.Instructions.LastOrDefault() is not
            { OpCode: OpCode.ConditionalJump, Operands: [Block target, var condition] } || !guard.Successors.Contains(target)) return false;
        var invert = false;
        var comparison = ResolveFlag(condition, defs, ref invert);
        if (comparison?.Operands is not [_, var left, var right]
            || comparison.OpCode is not (OpCode.CheckEqual or OpCode.CheckNotEqual)
            || !((ReferenceEquals(left, result) && right is Immediate { Value: 0 })
                || (ReferenceEquals(right, result) && left is Immediate { Value: 0 }))) return false;
        var jumpsOnSuccess = (comparison.OpCode == OpCode.CheckNotEqual) != invert;
        success = jumpsOnSuccess ? target : guard.Successors.Single(b => !ReferenceEquals(b, target));
        var passing = success;
        failure = guard.Successors.Single(b => !ReferenceEquals(b, passing));
        return true;
    }

    private static bool Contains(IOperand operand, LocalVariable local) => ReferenceEquals(operand, local) || operand switch
    {
        MemoryOperand memory => (memory.Base != null && Contains(memory.Base, local)) || (memory.Index != null && Contains(memory.Index, local)),
        ArrayAccess access => ReferenceEquals(access.Array, local) || Contains(access.Index, local),
        ArrayLength length => ReferenceEquals(length.Array, local),
        FieldReference field => ReferenceEquals(field.Local, local),
        AddressOf address => Contains(address.Target, local),
        _ => false
    };

    private static bool PlainThrow(ISILControlFlowGraph cfg, Block block, string type)
    {
        // (BDSP fork) clang's shared throw block is often reached through a jump-only block
        for (var hops = 0; hops < 4 && block.Successors.Count == 1 && !ReferenceEquals(block.Successors[0], cfg.ExitBlock)
            && block.Instructions.All(i => i.OpCode is OpCode.Nop or OpCode.Jump); hops++)
            block = block.Successors[0];
        var instructions = block.Instructions.Where(i => i.OpCode != OpCode.Nop).ToArray();
        return block.Successors.Count == 1 && ReferenceEquals(block.Successors[0], cfg.ExitBlock)
            && instructions is [{ OpCode: OpCode.Newobj, Operands: [LocalVariable exception, TypeAnalysisContext owner] },
                { OpCode: OpCode.Throw, Operands: [var thrown] }]
            && owner.FullName == type && ReferenceEquals(exception, thrown);
    }
    [System.ThreadStatic] private static GraphIndex? _index;
    private static GraphIndex? Active(ISILControlFlowGraph cfg) => _index is { } index && ReferenceEquals(index.Graph, cfg) ? index : null;

    private static bool EscapesAnywhere(ISILControlFlowGraph cfg, LocalVariable local)
        => Active(cfg) is { } index ? index.Escapes(local) : cfg.Instructions.Any(i => i.Operands.Any(o => AddressEscapes(o, local)));

    // Every local Contains(o, local) finds in o.
    private static void Contained(IOperand? operand, List<LocalVariable> into)
    {
        switch (operand)
        {
            case LocalVariable local: into.Add(local); break;
            case MemoryOperand memory: Contained(memory.Base, into); Contained(memory.Index, into); break;
            case ArrayAccess access: into.Add(access.Array); Contained(access.Index, into); break;
            case ArrayLength length: into.Add(length.Array); break;
            case FieldReference field: into.Add(field.Local); break;
            case AddressOf address: Contained(address.Target, into); break;
        }
    }

    // Every local AddressEscapes(o, local) finds in o.
    private static void Escaping(IOperand? operand, List<LocalVariable> into)
    {
        switch (operand)
        {
            case AddressOf address: Contained(address.Target, into); break;
            case MemoryOperand memory: Escaping(memory.Base, into); Escaping(memory.Index, into); break;
            case ArrayAccess access: Escaping(access.Index, into); break;
            case FieldReference field: Escaping(field.Parent, into); break;
        }
    }

    /// <summary>
    /// The answers TryRecover's proofs took from whole-graph scans of cfg.Instructions (the blocks reachable from the entry):
    /// each local's definitions, its uses outside a destination position, the locals whose address escapes, the registers
    /// implicitly defined. A rewrite reports the instructions it changes (Forget before, Learn after); when it changes which
    /// blocks are reachable, everything is rebuilt.
    /// </summary>
    private sealed class GraphIndex
    {
        public readonly ISILControlFlowGraph Graph;
        private readonly Dictionary<LocalVariable, List<Instruction>> _definitions = new(ReferenceEqualityComparer.Instance);
        private readonly Dictionary<LocalVariable, List<Instruction>> _uses = new(ReferenceEqualityComparer.Instance);
        private readonly Dictionary<LocalVariable, int> _escapes = new(ReferenceEqualityComparer.Instance);
        private readonly Dictionary<(int, string?), int> _implicit = new();
        private HashSet<Block> _reachable = new();
        private readonly Dictionary<Instruction, int> _members = new(ReferenceEqualityComparer.Instance);
        public readonly SingleView Single;

        public GraphIndex(ISILControlFlowGraph graph)
        {
            Graph = graph;
            Single = new SingleView(this);
            Build();
        }

        private void Build()
        {
            _definitions.Clear(); _uses.Clear(); _escapes.Clear(); _implicit.Clear(); _members.Clear();
            _reachable = Reachable();
            foreach (var instruction in Graph.Instructions) Learn(instruction, 1);
        }

        private HashSet<Block> Reachable()
        {
            // the blocks cfg.Instructions walks
            var seen = new HashSet<Block>();
            var queue = new Queue<Block>();
            queue.Enqueue(Graph.EntryBlock);
            while (queue.Count > 0)
            {
                var block = queue.Dequeue();
                if (!seen.Add(block)) continue;
                foreach (var successor in block.Successors) if (!seen.Contains(successor)) queue.Enqueue(successor);
            }
            return seen;
        }

        private readonly Dictionary<Block, HashSet<Block>> _descendants = new();

        /// <summary>After the edge into <paramref name="target"/> was removed. Reachability only shrinks, and only below
        /// target: it is unchanged while target keeps a reachable predecessor that is not reachable from target itself (that
        /// predecessor's paths never used the removed edge). Otherwise recount, and rebuild everything if it changed.</summary>
        public void CheckReachability(Block target)
        {
            if (!_descendants.TryGetValue(target, out var below))
            {
                // blocks reachable from target (edges are only ever removed here, so this stays a superset)
                below = new HashSet<Block>();
                var queue = new Queue<Block>(target.Successors);
                while (queue.Count > 0)
                {
                    var block = queue.Dequeue();
                    if (!below.Add(block)) continue;
                    foreach (var successor in block.Successors) queue.Enqueue(successor);
                }
                _descendants[target] = below;
            }
            foreach (var predecessor in target.Predecessors)
                if (_reachable.Contains(predecessor) && !below.Contains(predecessor) && !ReferenceEquals(predecessor, target))
                    return;
            var now = Reachable();
            if (!now.SetEquals(_reachable)) { Build(); _descendants.Clear(); }
        }

        /// <summary>Adds the instruction's facts the given number of times (its occurrences in the reachable blocks).</summary>
        public void Learn(Instruction instruction, int times)
        {
            if (times <= 0) return;
            _members[instruction] = _members.GetValueOrDefault(instruction) + times;
            for (var n = 0; n < times; n++)
            {
                if (instruction.Destination is LocalVariable destination)
                {
                    if (!_definitions.TryGetValue(destination, out var list)) _definitions[destination] = list = [];
                    list.Add(instruction);
                }
                foreach (var local in UsedLocals(instruction))
                {
                    if (!_uses.TryGetValue(local, out var list)) _uses[local] = list = [];
                    list.Add(instruction);
                }
                foreach (var local in EscapingLocals(instruction))
                    _escapes[local] = _escapes.GetValueOrDefault(local) + 1;
                if (instruction.ImplicitDefinition is { } register)
                    _implicit[(register.Number, register.Name)] = _implicit.GetValueOrDefault((register.Number, register.Name)) + 1;
            }
        }

        /// <summary>Removes every occurrence's facts (before the instruction changes); returns how many there were.</summary>
        public int Forget(Instruction instruction)
        {
            if (!_members.Remove(instruction, out var times)) return 0;
            for (var n = 0; n < times; n++)
            {
                if (instruction.Destination is LocalVariable destination && _definitions.TryGetValue(destination, out var definitions))
                    definitions.Remove(instruction);
                foreach (var local in UsedLocals(instruction))
                    if (_uses.TryGetValue(local, out var uses)) uses.Remove(instruction);
                foreach (var local in EscapingLocals(instruction))
                    _escapes[local]--;
                if (instruction.ImplicitDefinition is { } register)
                    _implicit[(register.Number, register.Name)]--;
            }
            return times;
        }

        private static List<LocalVariable> UsedLocals(Instruction instruction)
        {
            var found = new List<LocalVariable>();
            foreach (var operand in instruction.Operands)
                if (!(operand is LocalVariable && ReferenceEquals(operand, instruction.Destination)))
                    Contained(operand, found);
            return found;
        }

        private static List<LocalVariable> EscapingLocals(Instruction instruction)
        {
            var found = new List<LocalVariable>();
            foreach (var operand in instruction.Operands) Escaping(operand, found);
            return found;
        }

        private static readonly List<Instruction> None = [];
        // CPP2IL_VERIFY_GRAPH_INDEX=1: every answer is also computed by the scan it replaces; a difference is printed
        private static readonly bool Verify = System.Environment.GetEnvironmentVariable("CPP2IL_VERIFY_GRAPH_INDEX") == "1";
        private void Check(bool indexed, bool scanned, string what)
        {
            if (indexed != scanned) System.Console.Error.WriteLine($"GRAPH INDEX MISMATCH {what}: index {indexed}, scan {scanned}");
        }

        public List<Instruction> DefinitionsOf(LocalVariable local)
        {
            var list = _definitions.TryGetValue(local, out var known) ? known : None;
            if (Verify)
            {
                var scanned = Graph.Instructions.Where(i => ReferenceEquals(i.Destination, local)).ToList();
                Check(scanned.Count == list.Count && scanned.All(i => list.Contains(i)), true, "definitions of " + local);
            }
            return list;
        }

        /// <summary>Some reachable instruction outside the block reads the local (not as its plain destination).</summary>
        public bool UsedOutside(LocalVariable local, Block block)
        {
            var indexed = _uses.TryGetValue(local, out var uses) && uses.Any(i => !block.Instructions.Contains(i));
            if (Verify)
                Check(indexed, Graph.Instructions.Where(i => !block.Instructions.Contains(i)).Any(i => i.Operands.Any(o =>
                    !(o is LocalVariable && ReferenceEquals(o, i.Destination)) && Contains(o, local))), "use of " + local);
            return indexed;
        }

        public bool Escapes(LocalVariable local)
        {
            var indexed = _escapes.GetValueOrDefault(local) > 0;
            if (Verify) Check(indexed, Graph.Instructions.Any(i => i.Operands.Any(o => AddressEscapes(o, local))), "escape of " + local);
            return indexed;
        }

        public bool ImplicitlyDefined(LocalVariable local)
        {
            var indexed = _implicit.GetValueOrDefault((local.Register.Number, local.Register.Name)) > 0;
            if (Verify) Check(indexed, Graph.Instructions.Any(i => i.ImplicitDefinition is { } d && d.Number == local.Register.Number
                && d.Name == local.Register.Name), "implicit definition of " + local);
            return indexed;
        }

        /// <summary>The single-definition map: a local with exactly one reachable definition.</summary>
        public sealed class SingleView(GraphIndex index) : IReadOnlyDictionary<LocalVariable, Instruction>
        {
            public bool TryGetValue(LocalVariable key, out Instruction value)
            {
                var list = index.DefinitionsOf(key);
                value = list.Count == 1 ? list[0] : null!;
                return list.Count == 1;
            }
            public bool ContainsKey(LocalVariable key) => index.DefinitionsOf(key).Count == 1;
            public Instruction this[LocalVariable key] => TryGetValue(key, out var value) ? value : throw new KeyNotFoundException();
            private IEnumerable<KeyValuePair<LocalVariable, Instruction>> Pairs()
                => index._definitions.Where(p => p.Value.Count == 1).Select(p => new KeyValuePair<LocalVariable, Instruction>(p.Key, p.Value[0]));
            public IEnumerable<LocalVariable> Keys => Pairs().Select(p => p.Key);
            public IEnumerable<Instruction> Values => Pairs().Select(p => p.Value);
            public int Count => Pairs().Count();
            public IEnumerator<KeyValuePair<LocalVariable, Instruction>> GetEnumerator() => Pairs().GetEnumerator();
            System.Collections.IEnumerator System.Collections.IEnumerable.GetEnumerator() => GetEnumerator();
        }
    }
}
