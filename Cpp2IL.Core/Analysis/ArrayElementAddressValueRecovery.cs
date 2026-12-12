using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) A value-type array element's ADDRESS kept as a value: `ref T Get(int i) => ref array[i]` (add x8, x8, w0, sxtw #3;
// add x0, x8, #0x20; ret), or passed on as a ref. After SSA that is `a = array + ((long)i << log2(size)); r = a + 32` with r
// typed `ref T` (a ref return, a ref argument). When r's only definition is that sum of exactly one T[] (once), one index
// scaled by exactly the element size (an integer local of at most 32 bits, widened, or a constant) and the elements offset,
// r becomes &array[i] (ldelema). The bounds check ldelema adds is the one the native code makes before the sum.
// Anything else (another element type, a partial offset, a 64-bit index, reference elements) keeps its arithmetic.
public static class ArrayElementAddressValueRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var idioms = ShiftedIndexIdiom(method, graph);
        var definitions = graph.Instructions.Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.Count() == 1 ? g.Single() : null);
        var changed = 0;
        var trace = System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_ELEMADDR") == method.UnderlyingPointer.ToString("X");
        foreach (var add in graph.Instructions.ToArray())
        {
            if (trace && add.OpCode == OpCode.Add && add.Operands[0] is LocalVariable { Type: { IsValueType: true } tv } tl)
                System.Console.Error.WriteLine($"ELEMADDR {add} single={definitions.GetValueOrDefault(tl) != null} receiver={OnlyReceiver(graph, tl, tv)}");
            // (gap-dispatch r7) a result typed as the element VALUE but used only as the receiver of that value type's instance
            // methods is its address (Byte.CompareTo(ref bytes[i], b), RaycastHit.get_transform on &hits[i]): ref T
            var receiverOnly = add is { OpCode: OpCode.Add, Operands: [LocalVariable { Type: { IsValueType: true } valueType } valueResult, _, _] }
                && valueType is not ByRefTypeAnalysisContext && definitions.GetValueOrDefault(valueResult) != null
                && OnlyReceiver(graph, valueResult, valueType);
            TypeAnalysisContext? wanted = receiverOnly ? ((LocalVariable)add.Operands[0]).Type
                : add is { OpCode: OpCode.Add, Operands: [LocalVariable { Type: ByRefTypeAnalysisContext { ElementType: { } byRefElement } }, _, _] } ? byRefElement : null;
            // (BDSP fork) or a sealed reference element (ref GRights g = ref arr[i]: ldelema cannot hit an array-covariance mismatch)
            // (gap-battleui r4) or T of an open body whose size every closed instantiation at its address agrees on (`Del(ref p[i])`
            // in Mem.DelAryIDisposable<T>: the source's own `ldelema !!0`)
            var closedT = wanted is GenericParameterTypeAnalysisContext ? ClosedGenericArgumentSize.Of(method, wanted) : 0;
            if (wanted == null || add.Operands[0] is not LocalVariable result
                || closedT == 0 && !wanted.IsValueType && !((wanted.IsSealed || !HasDerivedTypes(wanted)) && !wanted.IsInterface && !wanted.HasAnyGenericParameters()
                    && wanted is not GenericInstanceTypeAnalysisContext)) continue;
            // (gap-dispatch r5) the result may have other definitions (`return ref ok ? ref arr[i] : ref this.Dummy`: GetBallDeco):
            // this add alone becomes &arr[i], the other paths keep theirs
            var terms = new List<(IOperand Term, long Factor)>();
            long constant = 0;
            var flat = Flatten(add.Operands[1], 1, terms, ref constant, definitions, 0) && Flatten(add.Operands[2], 1, terms, ref constant, definitions, 0);
            if (trace) System.Console.Error.WriteLine($"ELEMADDR flat={flat} wanted={wanted} terms {string.Join(", ", terms.Select(t => t.Term + "*" + t.Factor))} +{constant}");
            if (!flat) continue;
            var arrays = terms.Where(t => t.Term is LocalVariable { Type: SzArrayTypeAnalysisContext }).ToList();
            if (arrays is not [{ Factor: 1, Term: LocalVariable { Type: SzArrayTypeAnalysisContext arrayType } array }]
                || !TrivialConstructorRecovery.SameType(arrayType.ElementType, wanted)) continue;
            var size = closedT > 0 ? closedT : !wanted.IsValueType ? 8 : wanted is GenericInstanceTypeAnalysisContext
                ? ClosedGenericValueLayout.TryGet(wanted, 8)?.Size ?? 0
                : TypeSizes.UnboxedSize(wanted, 8);
            if (size <= 0) continue;
            var rest = terms.Where(t => !ReferenceEquals(t.Term, array)).ToList();
            IOperand index;
            var delta = constant - 32;
            if (trace) System.Console.Error.WriteLine($"ELEMADDR terms {string.Join(", ", terms.Select(t => t.Term + "*" + t.Factor))} +{constant} size={size}");
            if (rest.Count == 0 && delta >= 0 && delta % size == 0 && delta / size <= int.MaxValue) index = new Immediate(delta / size);
            else if (rest is [{ Factor: var factor, Term: LocalVariable narrow }] && factor == size && delta == 0) index = narrow;
            else continue;
            add.OpCode = OpCode.Move;
            add.SetOperands(result, new AddressOf(new ArrayAccess(array, index)));
            add.NativeArithmeticSize = 0;
            changed++;
            if (receiverOnly) result.Type = new ByRefTypeAnalysisContext(wanted);
        }
        // (gen-mem) RunSelected leaves its definitions in a thread static: let them go with the method (a pool thread outlives the run)
        try { changed += RunSelected(method, graph); }
        finally { _definitions = null; }
        changed += RunMerged(method, graph);
        if (changed > 0) DeadCodeEliminator.Run(method);
        return changed + idioms;
    }

    // (gap-dispatch r6) clang's element offset of a 32-bit index plus a constant: ((x << 32) + (c << 32)) asr (32 - log2(size))
    // (mov x10, #-0x100000000; add x9, x10, x9, lsl #32; add x8, x8, x9, asr #29 - array[array.Length - 1]) is
    // (long)(int)(x + c) << log2(size): the 32-bit sum, sign-extended, scaled. Rewritten into those steps so the element
    // number is an int (Flatten's index), only for shifts of 32 - (1..4) and a constant a multiple of 2^32.
    private static int ShiftedIndexIdiom(MethodAnalysisContext method, Cpp2IL.Core.Graphs.ISILControlFlowGraph graph)
    {
        var single = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .Where(g => g.Count() == 1).ToDictionary(g => g.Key, g => g.Single());
        IOperand Through(IOperand o)
        {
            for (var d = 0; d < 4 && o is LocalVariable l && single.TryGetValue(l, out var def)
                 && def is { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext { FullName: "System.Int64" or "System.UInt64" },
                     TypeAnalysisContext { FullName: "System.Int64" or "System.UInt64" }, var inner] }; d++) o = inner;
            return o;
        }
        var system = method.AppContext.SystemTypes;
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        var count = 0;
        foreach (var block in graph.Blocks)
            foreach (var shift in block.Instructions.ToArray())
            {
                if (shift is not { OpCode: OpCode.ShiftRight, Operands: [LocalVariable result, var shifted, Immediate { Value: >= 28 and <= 31 } amount] }
                    || Through(shifted) is not LocalVariable sum || !single.TryGetValue(sum, out var add)
                    || add is not { OpCode: OpCode.Add, Operands: [_, var left, var right] }) continue;
                Immediate? constant = left as Immediate? ?? right as Immediate?;
                var other = left is Immediate ? right : left;
                if (constant == null || left is Immediate && right is Immediate || (constant.Value.Value & 0xFFFFFFFFL) != 0 || Through(other) is not LocalVariable placed
                    || !single.TryGetValue(placed, out var lsl)
                    || lsl is not { OpCode: OpCode.ShiftLeft, Operands: [_, var source, Immediate { Value: 32 }] }) continue;
                var at = block.Instructions.IndexOf(shift);
                LocalVariable Temp(TypeAnalysisContext type) { var n = "shifted_index_" + nextIndex; var l = new LocalVariable(n, new Register(null, n), type); method.Locals.Add(l); return l; }
                var low = Temp(system.SystemInt32Type);
                var sourceType = (source as LocalVariable)?.Type ?? system.SystemInt64Type;
                block.Instructions.Insert(at++, new Instruction(nextIndex++, OpCode.NumericConvert, low, system.SystemInt32Type, sourceType, source));
                var element = Temp(system.SystemInt32Type);
                block.Instructions.Insert(at++, new Instruction(nextIndex++, OpCode.Add, element, low, new Immediate(constant.Value.Value >> 32)) { NativeArithmeticSize = 4 });
                var wide = Temp(system.SystemInt64Type);
                block.Instructions.Insert(at++, new Instruction(nextIndex++, OpCode.NumericConvert, wide, system.SystemInt64Type, system.SystemInt32Type, element));
                shift.OpCode = OpCode.ShiftLeft;
                shift.SetOperands(result, wide, new Immediate(32 - amount.Value));
                count++;
            }
        return count;
    }

    // (BDSP fork) An element address SELECTED on several paths (an unrolled `for (i < 4) if (a[i] == 0) { a[i] = v; return; }`
    // keeps `p = a + 0x20 / a + 0x24 / ...` and stores through [p] once): a local whose every definition is `array + constant`
    // of one struct/scalar array (the same element type, a whole element each) and whose every use is a whole-element load
    // or store through it is `ref T`, each definition &array[k].
    private static int RunSelected(MethodAnalysisContext method, Cpp2IL.Core.Graphs.ISILControlFlowGraph graph)
    {
        var writes = graph.Instructions.Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.ToList());
        // element address candidates: `p = array + constant` of a value-type array defined once (or a parameter). (BDSP fork
        // 2026-12-02) Also the address of one scalar/reference FIELD inside a struct element (`p = colors + 0x20 + k*16 + 4`:
        // &colors[k].g), and elements of a sealed reference type (string[]: ldelema cannot hit an array-covariance mismatch)
        var candidates = new Dictionary<Instruction, (ArrayAccess Target, FieldAnalysisContext? Field, TypeAnalysisContext Type, LocalVariable Array, IOperand K)>();
        var definitions = writes.ToDictionary(p => p.Key, p => p.Value.Count == 1 ? p.Value[0] : null);
        _definitions = definitions;
        foreach (var def in graph.Instructions)
        {
            // (gap-dispatch r5) a variable element: `p = array + (i << log2(size)) + 0x20` (ldr w8, [x20, #0x20]! after
            // add x20, x25, x21, lsl #2 keeps the element address for a later store: ZukanWork.UpdatePersonalRnd) - one array of a
            // value/sealed element type, one 32-bit index scaled by exactly the element size, the elements offset; nothing else
            if (VariableElement(def, definitions, writes, method) is { } variable) { candidates[def] = variable; continue; }
            if (def is not { OpCode: OpCode.Add, NativeArithmeticSize: 8, Operands: [LocalVariable { Type: null }, LocalVariable { Type: SzArrayTypeAnalysisContext arrayType } array, Immediate { Value: >= 32 } offset] }
                || arrayType.ElementType.HasAnyGenericParameters() || arrayType.ElementType is GenericInstanceTypeAnalysisContext
                || !arrayType.ElementType.IsValueType && !(arrayType.ElementType.IsSealed && !arrayType.ElementType.IsInterface)
                || (writes.TryGetValue(array, out var arrayWrites) ? arrayWrites.Count != 1 : !method.ParameterLocals.Contains(array))) continue;
            var element = arrayType.ElementType;
            var size = element.IsValueType ? TypeSizes.UnboxedSize(element, 8) : 8;
            if (size <= 0 || (offset.Value - 32) / size > int.MaxValue) continue;
            var k = (offset.Value - 32) / size;
            var inner = (offset.Value - 32) % size;
            FieldAnalysisContext? field = null;
            var type = element;
            if (inner != 0)
            {
                if (!element.IsValueType || element.IsEnumType || TypeSizes.IsScalarValueType(element)) continue;
                var at = element.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0 && f.Offset == inner).ToList();
                if (at is not [var only]) continue;
                var storage = only.FieldType.IsEnumType ? only.FieldType.EnumUnderlyingType : only.FieldType;
                if (storage == null || storage.IsValueType && !TypeSizes.IsScalarValueType(storage)) continue;
                field = only; type = only.FieldType;
            }
            candidates[def] = (new ArrayAccess(array, new Immediate(k)), field, type, array, new Immediate(k));
        }
        if (candidates.Count == 0) return 0;
        static bool IsCopy(Instruction d) => d is { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0, Operands: [_, LocalVariable] };
        // members: untyped locals every definition of which is a candidate or a copy of a member; sets connected by copies
        var members = new HashSet<LocalVariable>(writes.Where(p => p.Key.Type == null && !method.ParameterLocals.Contains(p.Key)
            && p.Value.All(candidates.ContainsKey)).Select(p => p.Key));
        for (var grew = true; grew;)
        {
            grew = false;
            foreach (var (local, list) in writes)
                if (local.Type == null && !members.Contains(local) && !method.ParameterLocals.Contains(local)
                    && list.All(d => candidates.ContainsKey(d) || IsCopy(d) && members.Contains((LocalVariable)d.Operands[1])))
                { members.Add(local); grew = true; }
        }
        var parent = members.ToDictionary(m => m, m => m);
        LocalVariable Find(LocalVariable x) { while (!ReferenceEquals(parent[x], x)) x = parent[x] = parent[parent[x]]; return x; }
        foreach (var local in members)
            foreach (var d in writes[local].Where(IsCopy)) parent[Find(local)] = Find((LocalVariable)d.Operands[1]);
        var changed = 0;
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        foreach (var set in members.GroupBy(Find))
        {
            var setMembers = set.ToHashSet();
            var adds = candidates.Where(c => setMembers.Contains((LocalVariable)c.Key.Destination!)).ToList();
            if (adds.Count == 0) continue;
            var type = adds[0].Value.Type;
            if (adds.Any(a => !TrivialConstructorRecovery.SameType(a.Value.Type, type))) continue;
            var storage = type.IsEnumType ? type.EnumUnderlyingType! : type;
            var width = type.IsValueType ? TypeSizes.UnboxedSize(storage, 8) : 8;
            if (!graph.Instructions.All(i => UseAllowed(i, setMembers, width)))
            {
                // (gap-eh verify) a struct element's start read at its first field's width is that field's address
                // (`add x8, x11, #0x40` beside the .g/.b/.a lane addresses of Color[2], then `ldr s0, [x8]`: &colors[2].r)
                if (adds.Any(a => a.Value.Field != null) || !type.IsValueType || type.IsEnumType || TypeSizes.IsScalarValueType(type)
                    || type.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0 && f.Offset == 0).ToList() is not [var first])
                    continue;
                var firstStorage = first.FieldType.IsEnumType ? first.FieldType.EnumUnderlyingType : first.FieldType;
                if (firstStorage == null || firstStorage.IsValueType && !TypeSizes.IsScalarValueType(firstStorage)) continue;
                var firstWidth = firstStorage.IsValueType ? TypeSizes.UnboxedSize(firstStorage, 8) : 8;
                if (firstWidth >= width || !graph.Instructions.All(i => UseAllowed(i, setMembers, firstWidth))) continue;
                for (var n = 0; n < adds.Count; n++)
                    adds[n] = new(adds[n].Key, (adds[n].Value.Target, first, first.FieldType, adds[n].Value.Array, adds[n].Value.K));
                type = first.FieldType;
            }
            // ldelema checks the bounds where the native add does not: only where that element is accessed anyway before
            // anything observable happens - earlier in the block (the unrolled loop reads a[k] before it selects &a[k]), or on
            // every path from the add a dereference through the set / an access of a[k] comes before any other memory access,
            // call or store (the native code dereferences it there; the original indexing checked the bounds first)
            if (adds.Any(a => !AccessedEarlier(graph, a.Key, a.Value.Array, a.Value.K)
                    && !DereferencedFirst(graph, a.Key, setMembers, a.Value.Array, a.Value.K))) continue;
            foreach (var (add, (target, field, _, _, _)) in adds)
            {
                add.OpCode = OpCode.Move;
                add.NativeArithmeticSize = 0;
                if (field == null) { add.SetOperands(add.Destination!, new AddressOf(target)); continue; }
                var name = "selected_element_" + nextIndex;
                var elementRef = new LocalVariable(name, new Register(null, name), new ByRefTypeAnalysisContext(field.DeclaringType));
                method.Locals.Add(elementRef);
                var home = graph.Blocks.First(b => b.Instructions.Contains(add));
                home.Instructions.Insert(home.Instructions.IndexOf(add), new Instruction(nextIndex++, OpCode.Move, elementRef, new AddressOf(target)));
                add.SetOperands(add.Destination!, new AddressOf(new FieldReference(field, elementRef, field.Offset)));
            }
            var byref = new ByRefTypeAnalysisContext(type);
            foreach (var member in setMembers) member.Type = byref;
            changed++;
        }
        return changed;
    }

    // (gap-dispatch r5) an array local that one path sets to an array and another to an ELEMENT address of an array of the same
    // element type (`x8 = cond ? this.a : this.b + (i << 2)` then one `ldr w1, [x8, #0x20]` in the shared tail:
    // SeqComFunc_GetTargetCharaVPos), read only as elements: each definition also records its (array, element number) pair -
    // (L, 0) for an array, (b, i) for b + i*size - and every element access L[k] becomes A[I + k]. The element sum itself goes
    // (A = b; I = i). Refused when anything else reads the local on a path from an element sum, or the index is not a whole
    // element number of the same element type.
    private static int RunMerged(MethodAnalysisContext method, Cpp2IL.Core.Graphs.ISILControlFlowGraph graph)
    {
        var writes = graph.Instructions.Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.ToList());
        var definitions = writes.ToDictionary(p => p.Key, p => p.Value.Count == 1 ? p.Value[0] : null);
        var changed = 0;
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        foreach (var (local, defs) in writes)
        {
            // (gap-memory r22) an UNTYPED local every definition of which is an element sum b + i of arrays of one scalar element type,
            // read / written only as [L + 0x20 + k*size] of that width (ExPokePos.expandPos_single: `add x8, x9, w8, uxtb` on two paths,
            // then one `strb w9, [x8, #0x20]` in the shared tail - result.pos[i] = pos): typed as that array, its accesses as L[k], for
            // the merge below (each sum then sets A = b; I = i). Undone when the merge refuses.
            List<(Instruction Instruction, int Slot, IOperand Old, int Width)>? retyped = null;
            if (local.Type == null && !method.ParameterLocals.Contains(local) && defs.Count >= 2 && defs.All(d => d is { OpCode: OpCode.Add, Operands: [_, _, _] })
                && defs.Select(d => d.Operands.Skip(1).OfType<LocalVariable>().Select(o => o.Type).OfType<SzArrayTypeAnalysisContext>().FirstOrDefault()).ToList() is var sumArrays
                && sumArrays.All(a => a != null) && sumArrays[0]!.ElementType is var sumElement
                && sumArrays.All(a => TrivialConstructorRecovery.SameType(a!.ElementType, sumElement))
                && (sumElement.IsEnumType ? sumElement.EnumUnderlyingType : sumElement) is { } sumScalar && TypeSizes.IsScalarValueType(sumScalar)
                && TypeSizes.UnboxedSize(sumScalar, 8) is var elementSize and > 0)
            {
                var accesses = new List<(Instruction Instruction, int Slot, IOperand Old, int Width)>();
                var clean = true;
                foreach (var i in graph.Instructions)
                {
                    if (defs.Contains(i)) continue;
                    for (var slot = 0; slot < i.Operands.Count && clean; slot++)
                    {
                        var o = i.Operands[slot];
                        if (o is MemoryOperand { Base: LocalVariable mb, Index: null } m && ReferenceEquals(mb, local) && i.OpCode == OpCode.Move && slot < 2
                            && (slot == 0 ? i.NativeWriteSize : i.NativeReadSize) == elementSize && m.Addend >= 0x20 && (m.Addend - 0x20) % elementSize == 0)
                            accesses.Add((i, slot, o, (int)elementSize));
                        else if (o is LocalVariable l && ReferenceEquals(l, local) || o is MemoryOperand { Base: LocalVariable ob } && ReferenceEquals(ob, local)) clean = false;
                    }
                    if (!clean) break;
                }
                if (clean && accesses.Count > 0)
                {
                    local.Type = sumArrays[0];
                    foreach (var (i, slot, old, _) in accesses)
                    {
                        i.SetOperand(slot, new ArrayAccess(local, new Immediate((((MemoryOperand)old).Addend - 0x20) / elementSize)));
                        if (slot == 0) i.NativeWriteSize = 0; else i.NativeReadSize = 0;
                    }
                    retyped = accesses;
                }
            }
            void Undo()
            {
                if (retyped == null) return;
                local.Type = null;
                foreach (var (i, slot, old, width) in retyped)
                {
                    i.SetOperand(slot, old);
                    if (slot == 0) i.NativeWriteSize = width; else i.NativeReadSize = width;
                }
                retyped = null;
            }
            if (local.Type is not SzArrayTypeAnalysisContext arrayType || method.ParameterLocals.Contains(local) || defs.Count < 2) { Undo(); continue; }
            var element = arrayType.ElementType;
            // (element READS and writes only - ldelem / stelem, no ldelema - so any reference element type will do)
            if (element.HasAnyGenericParameters() || element is GenericInstanceTypeAnalysisContext) { Undo(); continue; }
            var size = element.IsValueType ? TypeSizes.UnboxedSize(element, 8) : 8;
            if (size <= 0) { Undo(); continue; }
            // element sums: L = b + i*size (b an array of the same element type, i a whole element number)
            var sums = new Dictionary<Instruction, (LocalVariable Array, LocalVariable Index)>();
            var ok = true;
            foreach (var def in defs)
            {
                if (def.OpCode != OpCode.Add) continue;
                var terms = new List<(IOperand Term, long Factor)>();
                long constant = 0;
                if (def is not { NativeArithmeticSize: 8, Operands: [_, var left, var right] }
                    || !Flatten(left, 1, terms, ref constant, definitions, 0) || !Flatten(right, 1, terms, ref constant, definitions, 0)
                    || constant != 0 || terms is not [_, _]
                    || terms.Where(t => t.Term is LocalVariable { Type: SzArrayTypeAnalysisContext }).ToList() is not
                        [{ Factor: 1, Term: LocalVariable { Type: SzArrayTypeAnalysisContext otherType } other }]
                    || !TrivialConstructorRecovery.SameType(otherType.ElementType, element)
                    || terms.Single(t => !ReferenceEquals(t.Term, other)) is not { Term: LocalVariable index, Factor: var factor }
                    // (the sum may step the local itself: x8 = x8 + (i << 3) after x8 = this.array - its old array value)
                    || factor != size || ReferenceEquals(index, local)) { ok = false; break; }
                sums[def] = (other, index);
            }
            if (!ok || sums.Count == 0) { Undo(); continue; }
            // the other definitions are plain array values (a load, a copy, a call result), never arithmetic
            if (defs.Any(d => !sums.ContainsKey(d) && (d.OpCode is not (OpCode.Move or OpCode.Call or OpCode.NewArr or OpCode.CastClass or OpCode.IsInst) || d.Operands.Count < 2))) { Undo(); continue; }
            // every instruction reading the local on a path from an element sum (before the local is written again) reads an
            // element through it with a constant element number
            static bool ElementRead(IOperand o, LocalVariable l) => o is ArrayAccess { Index: Immediate } a && ReferenceEquals(a.Array, l);
            static bool Mentions(IOperand o, LocalVariable l) => o switch
            {
                LocalVariable v => ReferenceEquals(v, l),
                ArrayAccess a => ReferenceEquals(a.Array, l) || Mentions(a.Index, l),
                MemoryOperand m => m.Base is { } mb && Mentions(mb, l) || m.Index is { } mi && Mentions(mi, l),
                FieldReference f => ReferenceEquals(f.Local, l) || f.Parent is { } fp && Mentions(fp, l),
                AddressOf ao => Mentions(ao.Target, l),
                PointerAccess pa => ReferenceEquals(pa.Base, l) || Mentions(pa.Index, l),
                _ => false,
            };
            bool Clean(Instruction i, bool destinationToo) => i.Operands.Select((o, n) => (o, n))
                .All(p => (p.n == 0 && i.Destination is LocalVariable && !destinationToo) || !Mentions(p.o, local) || ElementRead(p.o, local));
            foreach (var sum in sums.Keys)
            {
                var home = graph.Blocks.First(b => b.Instructions.Contains(sum));
                var seen = new HashSet<Cpp2IL.Core.Graphs.Block>();
                bool Walk(Cpp2IL.Core.Graphs.Block block, int from)
                {
                    for (var n = from; n < block.Instructions.Count; n++)
                    {
                        var i = block.Instructions[n];
                        if (!Clean(i, false)) return false;
                        if (ReferenceEquals(i.Destination, local)) return true;
                    }
                    foreach (var next in block.Successors)
                        if (seen.Add(next) && !Walk(next, 0)) return false;
                    return true;
                }
                if (!Walk(home, home.Instructions.IndexOf(sum) + 1)) { ok = false; break; }
            }
            if (!ok) { Undo(); continue; }
            var arrayLocal = new LocalVariable("merged_array_" + nextIndex, new Register(null, "merged_array_" + nextIndex), arrayType);
            var indexLocal = new LocalVariable("merged_index_" + nextIndex, new Register(null, "merged_index_" + nextIndex),
                method.AppContext.SystemTypes.SystemInt32Type);
            method.Locals.Add(arrayLocal); method.Locals.Add(indexLocal);
            foreach (var def in defs)
            {
                var home = graph.Blocks.First(b => b.Instructions.Contains(def));
                var at = home.Instructions.IndexOf(def);
                if (sums.TryGetValue(def, out var pair))
                {
                    def.OpCode = OpCode.Move;
                    def.NativeArithmeticSize = 0;
                    def.SetOperands(arrayLocal, pair.Array);
                    home.Instructions.Insert(at + 1, new Instruction(nextIndex++, OpCode.Move, indexLocal, pair.Index));
                    continue;
                }
                home.Instructions.Insert(at + 1, new Instruction(nextIndex++, OpCode.Move, arrayLocal, local));
                home.Instructions.Insert(at + 2, new Instruction(nextIndex++, OpCode.Move, indexLocal, new Immediate(0)));
            }
            foreach (var block in graph.Blocks)
                for (var n = 0; n < block.Instructions.Count; n++)
                {
                    var i = block.Instructions[n];
                    for (var slot = 0; slot < i.Operands.Count; slot++)
                    {
                        if (i.Operands[slot] is not ArrayAccess { Index: Immediate { Value: var k } } access || !ReferenceEquals(access.Array, local)) continue;
                        IOperand position = indexLocal;
                        if (k != 0)
                        {
                            var shifted = new LocalVariable("merged_index_" + nextIndex, new Register(null, "merged_index_" + nextIndex),
                                method.AppContext.SystemTypes.SystemInt32Type);
                            method.Locals.Add(shifted);
                            block.Instructions.Insert(n++, new Instruction(nextIndex++, OpCode.Add, shifted, indexLocal, new Immediate(k)) { NativeArithmeticSize = 4 });
                            position = shifted;
                        }
                        i.SetOperand(slot, new ArrayAccess(arrayLocal, position));
                    }
                }
            changed++;
        }
        return changed;
    }

    // every use of the local is the `this` of an instance method of that value type (a struct receiver is passed by reference)
    private static bool OnlyReceiver(Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, LocalVariable local, TypeAnalysisContext type)
    {
        var used = false;
        foreach (var instruction in graph.Instructions)
        {
            for (var slot = instruction.Destination != null ? 1 : 0; slot < instruction.Operands.Count; slot++)
            {
                if (!ReferenceEquals(instruction.Operands[slot], local)
                    && !(instruction.Operands[slot] is MemoryOperand m && ReferenceEquals(m.Base, local))
                    && !(instruction.Operands[slot] is FieldReference f && ReferenceEquals(f.Local, local))) continue;
                if (!instruction.IsCall || instruction.Operands[0] is not MethodAnalysisContext { IsStatic: false } callee
                    || !TrivialConstructorRecovery.SameType(callee.DeclaringType!, type)
                    || slot != (instruction.OpCode == OpCode.CallVoid ? 1 : 2)) return false;
                used = true;
            }
        }
        return used;
    }

    private static bool AccessedEarlier(Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, Instruction def, LocalVariable array, IOperand k)
    {
        var home = graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(def));
        if (home == null) return false;
        var before = home.Instructions.Take(home.Instructions.IndexOf(def)).ToList();
        // the latest access of that element, with neither the array nor a variable index written again between it and the sum
        for (var n = before.Count - 1; n >= 0; n--)
        {
            if (before[n].Destination is LocalVariable written && (ReferenceEquals(written, array) || ReferenceEquals(written, k))) return false;
            if (before[n].Operands.Any(o => SameElement(o, array, k))) return true;
        }
        return false;
    }

    private static bool SameElement(IOperand o, LocalVariable array, IOperand k)
        => (o is AddressOf { Target: ArrayAccess a } ? a : o as ArrayAccess) is { } access && ReferenceEquals(access.Array, array)
            && (access.Index is Immediate { Value: var seen } && k is Immediate { Value: var wanted } ? seen == wanted
                : access.Index is LocalVariable && (ReferenceEquals(access.Index, k) || ReferenceEquals(Root(access.Index), Root(k))));

    // (gap-dispatch r7) an index seen through its widenings (v52[(ulong)b] beside the sum's b << 2): the narrow value it widens
    [System.ThreadStatic] private static Dictionary<LocalVariable, Instruction?>? _definitions;
    private static IOperand Root(IOperand operand)
    {
        for (var depth = 0; depth < 6 && operand is LocalVariable local && _definitions?.GetValueOrDefault(local) is
                 { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext to, TypeAnalysisContext from, LocalVariable source] }
                 && to.FullName is "System.Int64" or "System.UInt64" or "System.Int32" or "System.UInt32"
                 && (TypeSizes.UnboxedSize(to, 8) > TypeSizes.UnboxedSize(from, 8) && (Narrow(from) || from.FullName == "System.Byte")
                     || TypeSizes.UnboxedSize(to, 8) == TypeSizes.UnboxedSize(from, 8) && TypeSizes.UnboxedSize(to, 8) == 8)
                 && TypeSizes.UnboxedSize(from, 8) <= TypeSizes.UnboxedSize(source.Type ?? from, 8); depth++)
            operand = source;
        return operand;
    }

    private static (ArrayAccess, FieldAnalysisContext?, TypeAnalysisContext, LocalVariable, IOperand)? VariableElement(Instruction def,
        Dictionary<LocalVariable, Instruction?> definitions, Dictionary<LocalVariable, List<Instruction>> writes, MethodAnalysisContext method)
    {
        if (def is not { OpCode: OpCode.Add, NativeArithmeticSize: 8, Operands: [LocalVariable { Type: null }, var left, var right] }
            || left is Immediate && right is Immediate) return null;
        var terms = new List<(IOperand Term, long Factor)>();
        long constant = 0;
        if (!Flatten(left, 1, terms, ref constant, definitions, 0) || !Flatten(right, 1, terms, ref constant, definitions, 0)) return null;
        if (constant != 32 || terms is not [_, _]
            || terms.Where(t => t.Term is LocalVariable { Type: SzArrayTypeAnalysisContext }).ToList() is not [{ Factor: 1, Term: LocalVariable { Type: SzArrayTypeAnalysisContext arrayType } array }]
            || terms.Single(t => !ReferenceEquals(t.Term, array)) is not { Term: LocalVariable index, Factor: var factor }
            || !Narrow(index.Type)) return null;
        var element = arrayType.ElementType;
        if (element.HasAnyGenericParameters() || element is GenericInstanceTypeAnalysisContext
            || !element.IsValueType && !(element.IsSealed && !element.IsInterface)
            || (writes.TryGetValue(array, out var arrayWrites) ? arrayWrites.Count != 1 : !method.ParameterLocals.Contains(array))) return null;
        var size = element.IsValueType ? TypeSizes.UnboxedSize(element, 8) : 8;
        if (size <= 0 || factor != size) return null;
        return (new ArrayAccess(array, index), null, element, array, index);
    }

    private static bool DereferencedFirst(Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, Instruction def, HashSet<LocalVariable> set, LocalVariable array, IOperand k)
    {
        var home = graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(def));
        if (home == null) return false;
        // per block: null while being walked (a loop back to it proves nothing), else its answer
        var memo = new Dictionary<Cpp2IL.Core.Graphs.Block, bool?>();
        bool Walk(Cpp2IL.Core.Graphs.Block block, int from)
        {
            for (var n = from; n < block.Instructions.Count; n++)
            {
                var instruction = block.Instructions[n];
                if (instruction.Operands.Any(o => o is MemoryOperand { Base: LocalVariable b } && set.Contains(b) || SameElement(o, array, k))) return true;
                // a variable index (or the array) written again: a later a[i] is another element
                if (instruction.Destination is LocalVariable rewritten && (ReferenceEquals(rewritten, array) || ReferenceEquals(rewritten, k))) return false;
                if (instruction.OpCode is OpCode.Jump or OpCode.ConditionalJump or OpCode.Nop) continue;
                if (instruction.OpCode is not (OpCode.Move or OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.And or OpCode.Or
                        or OpCode.Xor or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned or OpCode.Not or OpCode.Negate
                        or OpCode.CheckEqual or OpCode.CheckNotEqual or OpCode.CheckLess or OpCode.CheckGreater or OpCode.CheckLessOrEqual
                        or OpCode.CheckGreaterOrEqual)
                    || instruction.Operands.Any(o => o is not (LocalVariable or Immediate))) return false;
            }
            if (block.Successors.Count == 0) return false;
            foreach (var successor in block.Successors)
            {
                if (memo.TryGetValue(successor, out var known))
                {
                    if (known != true) return false;
                    continue;
                }
                memo[successor] = null;
                var result = Walk(successor, 0);
                memo[successor] = result;
                if (!result) return false;
            }
            return true;
        }
        return Walk(home, home.Instructions.IndexOf(def) + 1);
    }

    private static bool UseAllowed(Instruction instruction, HashSet<LocalVariable> set, long width)
    {
        for (var slot = 0; slot < instruction.Operands.Count; slot++)
        {
            var operand = instruction.Operands[slot];
            bool Mentions(IOperand? o) => o is LocalVariable l && set.Contains(l)
                || o is MemoryOperand m && (Mentions(m.Base) || Mentions(m.Index))
                || o is FieldReference f && (set.Contains(f.Local) || Mentions(f.Parent))
                || o is AddressOf a && Mentions(a.Target) || o is ArrayAccess aa && (set.Contains(aa.Array) || Mentions(aa.Index))
                || o is PointerAccess p && (set.Contains(p.Base) || Mentions(p.Index));
            if (!Mentions(operand)) continue;
            // a member's own definition (a candidate add or a copy of a member)
            if (slot == 0 && instruction.Destination is LocalVariable d && set.Contains(d)
                && instruction.OpCode is OpCode.Add or OpCode.Move && instruction.Operands.Count >= 2 && instruction.Operands[1] is not MemoryOperand) continue;
            if (instruction is { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0 } && slot == 1 && operand is LocalVariable
                && instruction.Operands[0] is LocalVariable copyTarget && set.Contains(copyTarget)) continue;
            // a whole-element load or store through it
            if (instruction.OpCode == OpCode.Move && operand is MemoryOperand { Base: LocalVariable, Index: null, Scale: 0, Addend: 0 }
                && (slot == 1 ? instruction.NativeReadSize : instruction.NativeWriteSize) == width) continue;
            return false;
        }
        return true;
    }

    // array + index*factor + constant through single-definition adds, shifts, constant multiplies and copies; an index is
    // an integer local of at most 32 bits reached through widening conversions (its value is the element number)
    private static bool Flatten(IOperand operand, long factor, List<(IOperand, long)> terms, ref long constant,
        Dictionary<LocalVariable, Instruction?> definitions, int depth)
    {
        if (depth > 12 || factor <= 0 || factor > int.MaxValue) return false;
        if (operand is Immediate immediate) { constant += factor * immediate.Value; return true; }
        if (operand is not LocalVariable local) return false;
        if (local.Type is SzArrayTypeAnalysisContext) { terms.Add((local, factor)); return true; }
        var definition = definitions.GetValueOrDefault(local);
        switch (definition)
        {
            case { OpCode: OpCode.Add, Operands: [_, var left, var right] }:
                return Flatten(left, factor, terms, ref constant, definitions, depth + 1)
                    && Flatten(right, factor, terms, ref constant, definitions, depth + 1);
            case { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, LocalVariable copied] }:
                return Flatten(copied, factor, terms, ref constant, definitions, depth + 1);
            // (BDSP fork) a 64-bit reinterpretation (UInt64 <- UInt64 around a shift) is the same bits
            case { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext { FullName: "System.Int64" or "System.UInt64" },
                    TypeAnalysisContext { FullName: "System.Int64" or "System.UInt64" }, LocalVariable same] }:
                return Flatten(same, factor, terms, ref constant, definitions, depth + 1);
            case { OpCode: OpCode.ShiftLeft, Operands: [_, LocalVariable shifted, Immediate { Value: >= 0 and < 16 } shift] }:
                return Index(shifted, factor << (int)shift.Value, terms, definitions);
            case { OpCode: OpCode.Multiply, Operands: [_, LocalVariable multiplied, Immediate { Value: > 0 and < 65536 } multiplier] }:
                return Index(multiplied, factor * multiplier.Value, terms, definitions);
        }
        return Index(local, factor, terms, definitions);
    }

    private static bool Index(LocalVariable local, long factor, List<(IOperand, long)> terms, Dictionary<LocalVariable, Instruction?> definitions)
    {
        for (var depth = 0; depth < 8; depth++)
        {
            if (Narrow(local.Type)) { terms.Add((local, factor)); return true; }
            // (BDSP fork) a 64-bit integer index (a UInt64 loop counter, and x10, x1, #0xff) is the element number itself: ldelema
            // takes native ints, its value at the sum is the register's (the bounds check before it is the native one)
            if (local.Type?.FullName is "System.Int64" or "System.UInt64"
                && definitions.GetValueOrDefault(local) is not { OpCode: OpCode.NumericConvert or OpCode.ShiftLeft or OpCode.Multiply or OpCode.Add })
            { terms.Add((local, factor)); return true; }
            if (definitions.GetValueOrDefault(local) is { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext { FullName: "System.Int64" or "System.UInt64" },
                    TypeAnalysisContext { FullName: "System.Int64" or "System.UInt64" }, LocalVariable reinterpreted] })
            { local = reinterpreted; continue; }
            // (long)i, (ulong)b: a widening of a narrower integer is the same element number
            if (definitions.GetValueOrDefault(local) is { OpCode: OpCode.NumericConvert,
                    Operands: [_, TypeAnalysisContext { FullName: "System.Int64" or "System.UInt64" or "System.IntPtr" },
                        TypeAnalysisContext from, LocalVariable source] }
                && Narrow(from) && Narrow(source.Type) && TrivialConstructorRecovery.SameType(from, source.Type))
            { local = source; continue; }
            return false;
        }
        return false;
    }

    // (BDSP fork) a class nothing in the application derives from: an array of it is exactly T[] (no covariant array to trip ldelema)
    private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<ApplicationAnalysisContext, HashSet<TypeAnalysisContext>> Bases = new();

    private static bool HasDerivedTypes(TypeAnalysisContext type)
    {
        var bases = Bases.GetValue(type.AppContext, app =>
        {
            var set = new HashSet<TypeAnalysisContext>();
            foreach (var t in app.AllTypes)
                if (t.BaseType is { } b) set.Add(b is GenericInstanceTypeAnalysisContext g ? g.GenericType : b);
            return set;
        });
        return bases.Contains(type);
    }

    private static bool Narrow(TypeAnalysisContext? type) => type?.FullName is "System.Int32" or "System.UInt32" or "System.Int16"
        or "System.UInt16" or "System.Byte" or "System.SByte";
}
