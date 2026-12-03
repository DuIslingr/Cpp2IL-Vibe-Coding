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
        var definitions = graph.Instructions.Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.Count() == 1 ? g.Single() : null);
        var changed = 0;
        foreach (var add in graph.Instructions.ToArray())
        {
            // (BDSP fork) or a sealed reference element (ref GRights g = ref arr[i]: ldelema cannot hit an array-covariance mismatch)
            if (add is not { OpCode: OpCode.Add, Operands: [LocalVariable { Type: ByRefTypeAnalysisContext { ElementType: { } wanted } } result, _, _] }
                || !wanted.IsValueType && !((wanted.IsSealed || !HasDerivedTypes(wanted)) && !wanted.IsInterface && !wanted.HasAnyGenericParameters()
                    && wanted is not GenericInstanceTypeAnalysisContext)
                || definitions.GetValueOrDefault(result) == null) continue;
            var terms = new List<(IOperand Term, long Factor)>();
            long constant = 0;
            if (!Flatten(add.Operands[1], 1, terms, ref constant, definitions, 0)
                || !Flatten(add.Operands[2], 1, terms, ref constant, definitions, 0)) continue;
            var arrays = terms.Where(t => t.Term is LocalVariable { Type: SzArrayTypeAnalysisContext }).ToList();
            if (arrays is not [{ Factor: 1, Term: LocalVariable { Type: SzArrayTypeAnalysisContext arrayType } array }]
                || !TrivialConstructorRecovery.SameType(arrayType.ElementType, wanted)) continue;
            var size = !wanted.IsValueType ? 8 : wanted is GenericInstanceTypeAnalysisContext
                ? ClosedGenericValueLayout.TryGet(wanted, 8)?.Size ?? 0
                : TypeSizes.UnboxedSize(wanted, 8);
            if (size <= 0) continue;
            var rest = terms.Where(t => !ReferenceEquals(t.Term, array)).ToList();
            IOperand index;
            var delta = constant - 32;
            if (rest.Count == 0 && delta >= 0 && delta % size == 0 && delta / size <= int.MaxValue) index = new Immediate(delta / size);
            else if (rest is [{ Factor: var factor, Term: LocalVariable narrow }] && factor == size && delta == 0) index = narrow;
            else continue;
            add.OpCode = OpCode.Move;
            add.SetOperands(result, new AddressOf(new ArrayAccess(array, index)));
            add.NativeArithmeticSize = 0;
            changed++;
        }
        changed += RunSelected(method, graph);
        if (changed > 0) DeadCodeEliminator.Run(method);
        return changed;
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
        var candidates = new Dictionary<Instruction, (ArrayAccess Target, FieldAnalysisContext? Field, TypeAnalysisContext Type, LocalVariable Array, long K)>();
        foreach (var def in graph.Instructions)
        {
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
            candidates[def] = (new ArrayAccess(array, new Immediate(k)), field, type, array, k);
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

    private static bool AccessedEarlier(Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, Instruction def, LocalVariable array, long k)
    {
        var home = graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(def));
        return home != null && home.Instructions.Take(home.Instructions.IndexOf(def)).Any(i => i.Operands.Any(o => SameElement(o, array, k)));
    }

    private static bool SameElement(IOperand o, LocalVariable array, long k)
        => (o is AddressOf { Target: ArrayAccess a } ? a : o as ArrayAccess) is { Index: Immediate { Value: var seen } } access
            && ReferenceEquals(access.Array, array) && seen == k;

    private static bool DereferencedFirst(Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, Instruction def, HashSet<LocalVariable> set, LocalVariable array, long k)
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
