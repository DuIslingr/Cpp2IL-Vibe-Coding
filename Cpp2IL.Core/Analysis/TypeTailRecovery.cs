using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-typetail) Memory accesses whose base had a type but the offset matched no field because the base's VALUE is not what
// its type says it points at.
public static class TypeTailRecovery
{
    // A struct whose first 8 bytes are a reference field travels in a register as that reference: a call returning
    // RECORD_ARRAY { RECORD[] records } leaves the array in x0, and `ldr w8, [x0, #0x18]` is records.Length; a struct loaded
    // from a stack slot by its first word (ldp x21, x22, [sp, #8] of ZUKAN_PERSONAL_RND_DATA) is its first field. An access at
    // or beyond the struct's own size cannot be one of its fields whatever the local is (a pointer to the struct or the struct
    // itself), so the local holds the first field's reference: read the field and access through it.
    //     [s + off]  ->  f = s.first; [f + off]        (off >= max(8, sizeof(S)), S not `this`)
    // Runs inside the type fixpoint, so the new base's accesses then resolve as fields / array lengths / elements.
    public static bool DerefWrappedReferences(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return false;
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        var changed = false;
        foreach (var block in graph.Blocks)
        foreach (var instruction in block.Instructions.ToArray())
        {
            if (instruction.OpCode is OpCode.Phi) continue;
            // the first word of a struct copied into a register by itself (ldp x21, x22, [sp, #8] of a 24-byte struct: an
            // 8-byte read of the slot that holds it): that word is the field at offset 0 when one field is exactly those bytes
            if (instruction is { OpCode: OpCode.Move, NativeReadSize: > 0 and var readSize,
                    Operands: [LocalVariable { Type: null } copy, LocalVariable { Type: { } wholeType } whole] }
                && !whole.IsThis && FirstField(wholeType) is { } firstField
                && readSize < TypeSizes.UnboxedSize(wholeType, 8) && FieldSize(firstField) == readSize)
            {
                instruction.SetOperand(1, new FieldReference(firstField, whole, firstField.Offset));
                instruction.NativeReadSize = 0;
                changed = true;
                continue;
            }
            // pointer arithmetic on such a struct (add x8, x0, x9, lsl #3 over RECORD_ARRAY in x0): on its first field
            if (instruction is { OpCode: OpCode.Add, Operands: [_, var left, var right] })
                for (var slot = 1; slot <= 2; slot++)
                {
                    if (instruction.Operands[slot] is not LocalVariable { Type: { } addType } added || added.IsThis
                        || FirstReferenceField(addType) is not { } addField) continue;
                    var other = slot == 1 ? right : left;
                    var addSize = TypeSizes.UnboxedSize(addType, 8);
                    if (!(other is Immediate { Value: var k } && k >= Math.Max(8, addSize)
                          || other is LocalVariable { Type: null }
                          || other is LocalVariable { Type: { } otherType } && otherType.FullName is "System.Int32" or "System.Int64"
                              or "System.UInt32" or "System.UInt64")) continue;
                    var addName = "wrappedReference" + nextIndex;
                    var addReference = new LocalVariable(addName, new Register(null, addName), addField.FieldType);
                    method.Locals.Add(addReference);
                    var addRead = new Instruction(nextIndex++, OpCode.Move, addReference, new FieldReference(addField, added, addField.Offset));
                    block.Instructions.Insert(block.Instructions.IndexOf(instruction), addRead);
                    foreach (var branch in graph.Instructions)
                    for (var s = 0; s < branch.Operands.Count; s++)
                        if (ReferenceEquals(branch.Operands[s], instruction)) branch.SetOperand(s, addRead);
                    instruction.SetOperand(slot, addReference);
                    changed = true;
                    break;
                }
            for (var slot = 0; slot < instruction.Operands.Count; slot++)
            {
                if (instruction.Operands[slot] is not MemoryOperand { Base: LocalVariable { Type: { } type } root } memory
                    || root.IsThis || FirstReferenceField(type) is not { } field) continue;
                var size = TypeSizes.UnboxedSize(type, 8);
                if (size <= 0 || memory.Addend < Math.Max(8, size)) continue;
                var name = "wrappedReference" + nextIndex;
                var reference = new LocalVariable(name, new Register(null, name), field.FieldType);
                method.Locals.Add(reference);
                var read = new Instruction(nextIndex++, OpCode.Move, reference, new FieldReference(field, root, field.Offset));
                block.Instructions.Insert(block.Instructions.IndexOf(instruction), read);
                foreach (var branch in graph.Instructions)
                for (var s = 0; s < branch.Operands.Count; s++)
                    if (ReferenceEquals(branch.Operands[s], instruction)) branch.SetOperand(s, read);
                memory.Base = reference;
                instruction.SetOperand(slot, memory);
                changed = true;
            }
        }
        return changed;
    }

    private static long FieldSize(FieldAnalysisContext field) => !field.FieldType.IsValueType ? 8
        : TypeSizes.UnboxedSize(field.FieldType.IsEnumType ? field.FieldType.EnumUnderlyingType ?? field.FieldType : field.FieldType, 8);

    // the one instance field at offset 0 of a non-generic struct: a reference or a scalar (not a nested struct)
    private static FieldAnalysisContext? FirstField(TypeAnalysisContext type)
    {
        if (FirstReferenceField(type) is { } reference) return reference;
        if (!type.IsValueType || type.IsEnumType || TypeSizes.IsScalarValueType(type) || type.HasAnyGenericParameters()
            || type is GenericInstanceTypeAnalysisContext or ByRefTypeAnalysisContext or PointerTypeAnalysisContext
                or RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext) return null;
        var first = type.Fields.Where(f => !f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0 && f.Offset == 0).ToList();
        return first is [var only] && only.FieldType.IsValueType && TypeSizes.IsScalarValueType(only.FieldType)
            && only.FieldType.FullName is not ("System.Single" or "System.Double") ? only : null;
    }

    // the instance field at offset 0 of a non-generic struct when it is a reference (class, array or string)
    private static FieldAnalysisContext? FirstReferenceField(TypeAnalysisContext type)
    {
        if (!type.IsValueType || type.IsEnumType || TypeSizes.IsScalarValueType(type) || type.HasAnyGenericParameters()
            || type is GenericInstanceTypeAnalysisContext or ByRefTypeAnalysisContext or PointerTypeAnalysisContext
                or RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext) return null;
        var fields = type.Fields.Where(f => !f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0 && f.Offset >= 0).ToList();
        var first = fields.Where(f => f.Offset == 0).ToList();
        if (first is not [var only] || only.FieldType.IsValueType || only.FieldType is PointerTypeAnalysisContext or ByRefTypeAnalysisContext
            || only.FieldType.HasAnyGenericParameters()) return null;
        return only;
    }

    // A zero-extending load narrower than a scalar array element, inside it (little-endian bytes): ldrb w8, [x8, #0x20] of a
    // ushort[] element is (byte)arr[i], ldrb [x8, #0x21] is (byte)(arr[i] >> 8). Returns the instructions computing the narrow
    // part into a new local (to be converted into the load's destination), or null.
    public static List<Instruction>? NarrowElementLoad(MethodAnalysisContext method, Instruction load, LocalVariable array,
        TypeAnalysisContext element, IOperand index, long inner, int width, ref int nextIndex, out LocalVariable? part,
        out TypeAnalysisContext? narrowType)
    {
        part = null; narrowType = null;
        var system = method.AppContext.SystemTypes;
        var storage = element.IsEnumType ? element.EnumUnderlyingType : element;
        TypeAnalysisContext? unsignedType = storage?.FullName switch
        {
            "System.Int16" or "System.UInt16" or "System.Char" => system.SystemUInt16Type,
            "System.Int32" or "System.UInt32" => system.SystemUInt32Type,
            "System.Int64" or "System.UInt64" => system.SystemUInt64Type,
            _ => null,
        };
        if (storage == null || unsignedType == null || width is not (1 or 2 or 4) || inner < 0
            || inner + width > TypeSizes.UnboxedSize(unsignedType, 8) || width >= TypeSizes.UnboxedSize(unsignedType, 8)
            || !UnsignedLoad(method.AppContext, load.NativeAddress)) return null;
        if (load.Operands[0] is not LocalVariable destination
            || destination.Type != null && destination.Type.FullName is not ("System.Byte" or "System.UInt16" or "System.UInt32"
                or "System.Int32" or "System.Int64" or "System.UInt64" or "System.SByte" or "System.Int16" or "System.Boolean")) return null;
        var counter = nextIndex;
        LocalVariable Temp(string stem, TypeAnalysisContext type)
        {
            var name = stem + counter;
            var local = new LocalVariable(name, new Register(null, name), type);
            method.Locals.Add(local);
            return local;
        }
        var prefix = new List<Instruction>();
        var whole = Temp("narrowElementWhole", storage);
        prefix.Add(new Instruction(counter++, OpCode.Move, whole, new ArrayAccess(array, index)));
        var bits = Temp("narrowElementBits", unsignedType);
        prefix.Add(new Instruction(counter++, OpCode.NumericConvert, bits, unsignedType, storage, whole));
        IOperand shifted = bits;
        if (inner > 0)
        {
            var s = Temp("narrowElementShifted", unsignedType);
            prefix.Add(new Instruction(counter++, OpCode.ShiftRightUnsigned, s, bits, new Immediate(inner * 8)));
            shifted = s;
        }
        narrowType = width switch { 1 => system.SystemByteType, 2 => system.SystemUInt16Type, _ => system.SystemUInt32Type };
        part = Temp("narrowElementPart", narrowType);
        prefix.Add(new Instruction(counter++, OpCode.NumericConvert, part, narrowType, unsignedType, shifted));
        nextIndex = counter;
        return prefix;
    }

    // A zero-extending load of `width` bytes at byte `inner` of an integral field (little-endian): the field's value shifted and
    // narrowed - the prefix computing it into a new local. The load is then ConvertLoad'ed (or its source replaced when the
    // load feeds a store directly).
    public static List<Instruction>? NarrowFieldLoad(MethodAnalysisContext method, Instruction load, FieldReference field,
        long inner, int width, ref int nextIndex, out LocalVariable? part, out TypeAnalysisContext? narrowType)
    {
        part = null; narrowType = null;
        var system = method.AppContext.SystemTypes;
        var storage = field.Field.FieldType.IsEnumType ? field.Field.FieldType.EnumUnderlyingType : field.Field.FieldType;
        TypeAnalysisContext? unsignedType = storage?.FullName switch
        {
            "System.Int16" or "System.UInt16" or "System.Char" => system.SystemUInt16Type,
            "System.Int32" or "System.UInt32" => system.SystemUInt32Type,
            "System.Int64" or "System.UInt64" => system.SystemUInt64Type,
            _ => null,
        };
        if (storage == null || unsignedType == null || width is not (1 or 2 or 4) || inner < 0
            || inner + width > TypeSizes.UnboxedSize(unsignedType, 8) || !UnsignedLoad(method.AppContext, load.NativeAddress)) return null;
        if (load.Operands[0] is LocalVariable destination && destination.Type != null && destination.Type.FullName is not ("System.Byte"
                or "System.UInt16" or "System.UInt32" or "System.Int32" or "System.Int64" or "System.UInt64" or "System.SByte"
                or "System.Int16" or "System.Boolean")) return null;
        var counter = nextIndex;
        LocalVariable Temp(string stem, TypeAnalysisContext type)
        {
            var name = stem + counter;
            var local = new LocalVariable(name, new Register(null, name), type);
            method.Locals.Add(local);
            return local;
        }
        var prefix = new List<Instruction>();
        var whole = Temp("narrowFieldWhole", storage);
        prefix.Add(new Instruction(counter++, OpCode.Move, whole, field));
        var bits = Temp("narrowFieldBits", unsignedType);
        prefix.Add(new Instruction(counter++, OpCode.NumericConvert, bits, unsignedType, storage, whole));
        IOperand shifted = bits;
        if (inner > 0)
        {
            var s = Temp("narrowFieldShifted", unsignedType);
            prefix.Add(new Instruction(counter++, OpCode.ShiftRightUnsigned, s, bits, new Immediate(inner * 8)));
            shifted = s;
        }
        narrowType = width switch { 1 => system.SystemByteType, 2 => system.SystemUInt16Type, _ => system.SystemUInt32Type };
        part = Temp("narrowFieldPart", narrowType);
        prefix.Add(new Instruction(counter++, OpCode.NumericConvert, part, narrowType, unsignedType, shifted));
        nextIndex = counter;
        return prefix;
    }

    // the load becomes destination = (T)part (zero extension, as ldrb/ldrh/ldr w do)
    public static void ConvertLoad(MethodAnalysisContext method, Instruction load, LocalVariable part, TypeAnalysisContext narrowType)
    {
        if (load.Operands[0] is not LocalVariable destination)
        {
            load.SetOperand(1, part);
            load.NativeReadSize = 0;
            return;
        }
        var target = destination.Type ?? method.AppContext.SystemTypes.SystemUInt32Type;
        destination.Type ??= target;
        load.OpCode = OpCode.NumericConvert;
        load.SetOperands(destination, target, narrowType, part);
        load.NativeReadSize = 0;
    }

    // (gap-typetail r5) A W-byte access whose other side is a typed scalar narrower than W, at a leaf of exactly that type whose
    // following bytes up to W are padding (no leaf there): the leaf (a struct copy's 8-byte piece over a 4-byte enum and its
    // padding, this.npadState.attributes = p.attributes in StatueVibration.UpdateState). The padding bytes are no value.
    public static FieldReference? PaddedLeaf(TypeAnalysisContext owner, LocalVariable root, long offset, int width, IOperand other,
        MethodAnalysisContext method)
    {
        if (other is not LocalVariable { Type: { } valueType } || valueType is PointerTypeAnalysisContext or ByRefTypeAnalysisContext) return null;
        var storage = valueType.IsEnumType ? valueType.EnumUnderlyingType : valueType;
        if (storage == null || !TypeSizes.IsScalarValueType(storage)) return null;
        var size = TypeSizes.UnboxedSize(storage, 8);
        if (size <= 0 || size >= width) return null;
        if (NestedFieldAccess.Find(owner, root, offset, (int)size, method) is not { } leaf
            || !TrivialConstructorRecovery.SameType(leaf.Field.FieldType, valueType)) return null;
        if (ConstantStoreLaneRecovery.LeafRanges(owner) is not { } ranges
            || ranges.Any(r => r.Offset < offset + width && offset + size < r.Offset + r.Size && !(r.Offset == offset && r.Size == size))) return null;
        return leaf;
    }

    // (gap-typetail r5) A pointer chosen between frame structs of one type (`p = cond ? &a : &b`, then [p + 8], [p + 0x10] ...
    // copied out: StatueVibration.UpdateState reads the NpadState it just filled in one of two locals) is a `ref T`: every
    // definition of the local (through phis and copies of such locals) is the address of a local of struct type T, and every
    // use is a memory operand based on it (or a phi / copy into another such local). Typed T&, its accesses resolve as fields.
    public static bool StructAddressLocals(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return false;
        var defs = new Dictionary<LocalVariable, List<Instruction>>();
        foreach (var i in graph.Instructions)
            if (i.Destination is LocalVariable d) { if (!defs.TryGetValue(d, out var l)) defs[d] = l = []; l.Add(i); }
        static bool Aggregate(TypeAnalysisContext? t) => t is { IsValueType: true, IsEnumType: false } && !TypeSizes.IsScalarValueType(t)
            && !t.HasAnyGenericParameters() && t is not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext);
        // T per candidate: from address-of definitions, then through copies / phis of candidates
        var kind = new Dictionary<LocalVariable, TypeAnalysisContext>();
        foreach (var (local, list) in defs)
        {
            if (local.Type != null || method.ParameterLocals.Contains(local)) continue;
            if (list.Any(d => d is { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: LocalVariable { Type: var t } }] } && Aggregate(t)))
                kind[local] = ((LocalVariable)((AddressOf)list.First(d => d.Operands[1] is AddressOf).Operands[1]).Target).Type!;
        }
        if (kind.Count == 0) return false;
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var (local, list) in defs)
            {
                if (kind.ContainsKey(local) || local.Type != null || method.ParameterLocals.Contains(local)) continue;
                var sources = list.SelectMany(d => d.OpCode is OpCode.Phi or OpCode.Move ? d.Operands.Skip(1) : []).OfType<LocalVariable>().ToList();
                if (sources.FirstOrDefault(kind.ContainsKey) is { } seed) { kind[local] = kind[seed]; changed = true; }
            }
        }
        // prune to a consistent set: every definition an address of a T local or a copy / phi of members of the set with T,
        // every use a memory base of a Move or a copy / phi into a member
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var local in kind.Keys.ToList())
            {
                var t = kind[local];
                bool DefOk(Instruction d) => d switch
                {
                    { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: LocalVariable { Type: { } at } }] } => TrivialConstructorRecovery.SameType(at, t),
                    { OpCode: OpCode.Move, Operands: [_, LocalVariable from] } => kind.TryGetValue(from, out var ft) && TrivialConstructorRecovery.SameType(ft, t),
                    { OpCode: OpCode.Phi } => d.Operands.Skip(1).All(o => o is LocalVariable from && kind.TryGetValue(from, out var pt) && TrivialConstructorRecovery.SameType(pt, t)),
                    _ => false,
                };
                bool UseOk(Instruction u)
                {
                    if (defs[local].Contains(u)) return true;
                    if (u.OpCode is OpCode.Phi or OpCode.Move && u.Destination is LocalVariable to && kind.ContainsKey(to)
                        && u.Operands.Skip(1).All(o => o is LocalVariable)) return true;
                    if (u.OpCode != OpCode.Move || u.Operands.Count != 2) return false;
                    var based = false;
                    for (var k = 0; k < 2; k++)
                    {
                        if (u.Operands[k] is MemoryOperand { Base: LocalVariable b, Index: null } && ReferenceEquals(b, local)) { based = true; continue; }
                        if (Mentions(u.Operands[k], local)) return false;
                    }
                    return based;
                }
                if (!defs[local].All(DefOk) || !graph.Instructions.Where(i => i.Operands.Any(o => Mentions(o, local))).All(UseOk))
                { kind.Remove(local); changed = true; }
            }
        }
        // only a pointer that really CHOOSES between frame structs: a web (copies / phis) reaching two or more distinct locals. One
        // address alone (p = &a; p->f) is left to the passes that fold it back into a.f
        var parent = kind.Keys.ToDictionary(k => k, k => k);
        LocalVariable Find(LocalVariable x) { while (!ReferenceEquals(parent[x], x)) x = parent[x] = parent[parent[x]]; return x; }
        var targets = new Dictionary<LocalVariable, HashSet<LocalVariable>>();
        foreach (var local in kind.Keys)
            foreach (var d in defs[local])
            {
                if (d.Operands.Count > 1 && d.Operands[1] is AddressOf { Target: LocalVariable addressed })
                { if (!targets.TryGetValue(local, out var set)) targets[local] = set = []; set.Add(addressed); }
                foreach (var from in d.Operands.Skip(1).OfType<LocalVariable>().Where(kind.ContainsKey))
                    parent[Find(from)] = Find(local);
            }
        var perWeb = new Dictionary<LocalVariable, HashSet<LocalVariable>>();
        foreach (var (local, set) in targets)
        {
            var root = Find(local);
            if (!perWeb.TryGetValue(root, out var all)) perWeb[root] = all = [];
            all.UnionWith(set);
        }
        var typed = 0;
        foreach (var (local, t) in kind)
        {
            if (!perWeb.TryGetValue(Find(local), out var web) || web.Count < 2) continue;
            local.Type = new ByRefTypeAnalysisContext(t);
            typed++;
        }
        return typed > 0;

        static bool Mentions(IOperand operand, LocalVariable local) => operand switch
        {
            LocalVariable l => ReferenceEquals(l, local),
            MemoryOperand m => m.Base is { } b && Mentions(b, local) || m.Index is { } x && Mentions(x, local),
            FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Mentions(f.Parent, local),
            AddressOf a => Mentions(a.Target, local),
            ArrayAccess a => ReferenceEquals(a.Array, local) || Mentions(a.Index, local),
            ArrayLength a => ReferenceEquals(a.Array, local),
            _ => false,
        };
    }

    // (gap-typetail r5) A struct copied between an array element and another struct of the same type in raw W-byte pieces that
    // cross field boundaries (FieldObjWork.Get: `return arr[i]` of a 68-byte struct as ldr/ldp x from [elem + 0x20 ...] and
    // str/stp x into the hidden return buffer; Set: arr[i] = data from [x19 ...] pieces): one piece is a load into a register
    // whose only use is one store of the same width at the same offset inside the other struct - or one memory-to-memory move.
    // When every leaf field the piece touches lies wholly inside it (padding bytes are not values), the piece is that many leaf
    // copies: the reads stay where the load is (the fields' values then), the writes where the store is. `access` is the
    // element-side instruction (slot 1: it reads the element, slot 0: it writes it); the other side is a base local typed S, S&
    // or S* (the return buffer, a struct parameter, `this` of a struct) at the same offset. Anything else: false, untouched.
    public static bool ElementPieceCopy(MethodAnalysisContext method, Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, Instruction access,
        int slot, LocalVariable array, IOperand index, TypeAnalysisContext element, long component, int width,
        Func<Instruction, Cpp2IL.Core.Graphs.Block?> home, ref int nextIndex, List<Instruction> prefixes)
    {
        if (access.OpCode != OpCode.Move || access.Operands.Count != 2 || width is < 1 or > 16) return false;
        if (ConstantStoreLaneRecovery.LeafRanges(element) is not { } ranges) return false;
        var inside = new List<(long Offset, long Size)>();
        foreach (var (o, sz) in ranges.OrderBy(r => r.Offset))
        {
            if (o + sz <= component || o >= component + width) continue;
            if (o < component || o + sz > component + width) return false;
            inside.Add((o, sz));
        }
        if (inside.Count == 0) return false;
        // the other side: [X + component] of exactly `width` bytes, X a struct of the element's type (by value, ref or pointer)
        bool OtherSide(IOperand operand, int nativeWidth, out LocalVariable? root, out TypeAnalysisContext? owner)
        {
            root = null; owner = null;
            if (operand is not MemoryOperand { Index: null, Base: LocalVariable x } memory || memory.Addend != component || nativeWidth != width) return false;
            owner = x.Type switch
            {
                ByRefTypeAnalysisContext r => r.ElementType,
                PointerTypeAnalysisContext p => p.ElementType,
                { IsValueType: true, IsEnumType: false } v => v,
                _ => null,
            };
            if (owner == null || !TrivialConstructorRecovery.SameType(owner, element)) return false;
            root = x;
            return true;
        }
        static bool Mentions(IOperand operand, LocalVariable local) => operand switch
        {
            LocalVariable l => ReferenceEquals(l, local),
            MemoryOperand m => m.Base is { } b && Mentions(b, local) || m.Index is { } x && Mentions(x, local),
            FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Mentions(f.Parent, local),
            AddressOf a => Mentions(a.Target, local),
            ArrayAccess a => ReferenceEquals(a.Array, local) || Mentions(a.Index, local),
            ArrayLength a => ReferenceEquals(a.Array, local),
            _ => false,
        };
        // the carrying register: defined only by `definition`, read only by `use` (as its value operand)
        bool OnlyCarrier(LocalVariable value, Instruction definition, Instruction use)
        {
            foreach (var i in graph.Instructions)
            {
                if (ReferenceEquals(i, definition))
                {
                    if (i.Operands.Skip(1).Any(o => Mentions(o, value))) return false;
                    continue;
                }
                if (ReferenceEquals(i, use))
                {
                    if (!ReferenceEquals(i.Operands[1], value) || Mentions(i.Operands[0], value)) return false;
                    continue;
                }
                if (i.Operands.Any(o => Mentions(o, value))) return false;
            }
            return true;
        }
        Instruction? partner = null;
        LocalVariable? otherRoot; TypeAnalysisContext? otherOwner;
        if (slot == 1)
        {
            if (access.Operands[0] is MemoryOperand)
            {
                if (!OtherSide(access.Operands[0], access.NativeWriteSize, out otherRoot, out otherOwner)) return false;
            }
            else
            {
                if (access.Operands[0] is not LocalVariable carried) return false;
                var uses = graph.Instructions.Where(i => !ReferenceEquals(i, access) && i.Operands.Any(o => Mentions(o, carried))).ToList();
                if (uses is not [{ OpCode: OpCode.Move, Operands.Count: 2 } use] || !OnlyCarrier(carried, access, use)
                    || !OtherSide(use.Operands[0], use.NativeWriteSize, out otherRoot, out otherOwner)) return false;
                partner = use;
            }
        }
        else
        {
            if (access.Operands[1] is MemoryOperand)
            {
                if (!OtherSide(access.Operands[1], access.NativeReadSize, out otherRoot, out otherOwner)) return false;
            }
            else
            {
                if (access.Operands[1] is not LocalVariable carried) return false;
                var defs = graph.Instructions.Where(i => ReferenceEquals(i.Destination, carried) || i.Operands.Count > 0 && ReferenceEquals(i.Operands[0], carried)).ToList();
                if (defs is not [{ OpCode: OpCode.Move, Operands.Count: 2 } definition] || !OnlyCarrier(carried, definition, access)
                    || !OtherSide(definition.Operands[1], definition.NativeReadSize, out otherRoot, out otherOwner)) return false;
                partner = definition;
            }
        }
        if (partner != null && home(partner) is null) return false;
        var counter = nextIndex;
        var elementName = "arrayElementAddress" + counter;
        var elementAddress = new LocalVariable(elementName, new Register(null, elementName), new ByRefTypeAnalysisContext(element));
        var leaves = new List<(FieldReference Element, FieldReference Other)>();
        foreach (var (o, sz) in inside)
        {
            if (NestedFieldAccess.FindInMemory(element, elementAddress, o, (int)sz, method) is not { } elementLeaf
                || NestedFieldAccess.FindInMemory(otherOwner!, otherRoot!, o, (int)sz, method) is not { } otherLeaf
                || !TrivialConstructorRecovery.SameType(elementLeaf.Field.FieldType, otherLeaf.Field.FieldType)) return false;
            leaves.Add((elementLeaf, otherLeaf));
        }
        method.Locals.Add(elementAddress);
        var reads = new List<Instruction>(); var writes = new List<Instruction>();
        foreach (var (elementLeaf, otherLeaf) in leaves)
        {
            var name = "pieceCopy" + counter;
            var t = new LocalVariable(name, new Register(null, name), elementLeaf.Field.FieldType);
            method.Locals.Add(t);
            var (from, to) = slot == 1 ? (elementLeaf, otherLeaf) : (otherLeaf, elementLeaf);
            reads.Add(new Instruction(counter++, OpCode.Move, t, from));
            writes.Add(new Instruction(counter++, OpCode.Move, to, t));
        }
        var addressOf = new Instruction(counter++, OpCode.Move, elementAddress, new AddressOf(new ArrayAccess(array, index)));
        static void Drop(Instruction i) { i.OpCode = OpCode.Nop; i.SetOperands(); i.NativeReadSize = i.NativeWriteSize = 0; }
        prefixes.Add(addressOf);
        if (partner == null)
        {
            prefixes.AddRange(reads);
            prefixes.AddRange(writes);
        }
        else if (slot == 1)
        {
            prefixes.AddRange(reads);
            var block = home(partner)!;
            block.Instructions.InsertRange(block.Instructions.IndexOf(partner), writes);
            Drop(partner);
        }
        else
        {
            var block = home(partner)!;
            block.Instructions.InsertRange(block.Instructions.IndexOf(partner) + 1, reads);
            Drop(partner);
            prefixes.AddRange(writes);
        }
        Drop(access);
        nextIndex = counter;
        return true;
    }

    // LDR (unsigned immediate / register / unscaled) integer with opc = 01: a zero-extending load
    public static bool UnsignedLoad(ApplicationAnalysisContext app, ulong address)
    {
        if (address == 0 || address % 4 != 0) return false;
        byte[]? word;
        if (app.Binary is LibCpp2IL.NintendoSwitch.NsoFile nso) word = nso.ReadOnlyMappedData(address, 4);
        else if (app.Binary.TryMapVirtualAddressToRaw(address, out var raw) && raw >= 0 && raw <= app.Binary.RawLength - 4)
            word = app.Binary.GetRawBinaryContent().Slice((int)raw, 4).ToArray();
        else word = null;
        if (word == null) return false;
        var w = BitConverter.ToUInt32(word, 0);
        return ((w >> 27) & 7) == 7 && ((w >> 26) & 1) == 0 && ((w >> 22) & 3) == 1;
    }
}
