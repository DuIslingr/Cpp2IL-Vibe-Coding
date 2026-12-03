using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// (BDSP gap-classmeta 2026-12-03) IL2CPP inlines framework property getters (List&lt;T&gt;.Count, String.Length, Rect.x ...) as
/// plain reads of the owner's non-public field (`ldr w8, [list, #0x18]`), and the recovered body named that field (List`1._size).
/// Another assembly's non-public field is no contract: CoreCLR throws FieldAccessException (the uDPR-free player at boot,
/// Sequencer.LogReceiver) and names differ between Mono's class libraries, .NET's and IL2CPP's (m_stringLength). A READ of such a
/// field is the public getter whose native code PROVES it is exactly that read: an instance, non-virtual (or never overridable),
/// parameterless public property getter of the field's own type, two instructions `ldr{b,h,sb,sh,sw} Rt0, [x0, #offset]; ret` with
/// the field's offset, width and signedness, the getter returning the field's type. A generic owner's getter must prove it in every
/// instantiation the binary has. Writes and address-of uses stay as they are (an inlined Add / Clear is a sequence, not a member).
/// </summary>
public static class ForeignFieldReadRecovery
{
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, Lazy<Dictionary<FieldAnalysisContext, MethodAnalysisContext>>> Catalogs = new();
    // (gap-classmeta) proven setters: `str Rt, [x0, #offset]; ret` storing the value parameter (w1/x1, or s0/d0 for a float)
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, Lazy<Dictionary<FieldAnalysisContext, MethodAnalysisContext>>> SetterCatalogs = new();

    // CPP2IL_FOREIGN_FIELD_DUMP=<file>: the proven field -> getter pairs, once per run
    private static readonly string? DumpPath = Environment.GetEnvironmentVariable("CPP2IL_FOREIGN_FIELD_DUMP");
    private static readonly string? DebugOwner = Environment.GetEnvironmentVariable("CPP2IL_FOREIGN_FIELD_DEBUG_OWNER");

    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.InstructionSet is not Cpp2IL.Core.InstructionSets.NewArmV8InstructionSet) return 0;
        var catalog = Catalogs.GetValue(method.AppContext, app => new(() => Build(app, false))).Value;
        if (catalog.Count == 0) return 0;
        var count = 0;
        foreach (var instruction in graph.Instructions)
        {
            if (instruction is not { OpCode: OpCode.Move, NativeWriteSize: 0, Operands: [LocalVariable destination, FieldReference { Parent: null } read] }) continue;
            var declared = read.Field is ConcreteGenericFieldAnalysisContext concrete ? concrete.BaseFieldContext : read.Field;
            if (declared.IsStatic || !catalog.TryGetValue(declared, out var getter)
                || declared.DeclaringType?.GenericParameters.Count == 0 && read.Offset != declared.Offset
                || declared.DeclaringType is not { } owner || ReferenceEquals(owner.DeclaringAssembly, method.DeclaringType?.DeclaringAssembly)) continue;
            // the receiver: the owner itself (a generic owner: an instantiation of it), its address (a struct by ref), or the struct
            var receiverType = read.Local.Type;
            var byRef = receiverType is ByRefTypeAnalysisContext { ElementType: { } element } ? element : null;
            var holder = byRef ?? receiverType;
            if (holder == null) continue;
            MethodAnalysisContext target = getter;
            if (owner.GenericParameters.Count > 0)
            {
                if (holder is not GenericInstanceTypeAnalysisContext instance || !TrivialConstructorRecovery.SameType(instance.GenericType, owner)) continue;
                target = new ConcreteGenericMethodAnalysisContext(getter, instance.GenericArguments, []);
            }
            else if (!TrivialConstructorRecovery.SameType(holder, owner)) continue;
            IOperand receiver = read.Local;
            if (owner.IsValueType && byRef == null) receiver = new AddressOf(read.Local);
            else if (!owner.IsValueType && byRef != null) continue;
            instruction.OpCode = OpCode.Call;
            instruction.SetOperands(target, destination, receiver);
            instruction.NativeReadSize = 0;
            count++;
        }
        return count;
    }

    // (gap-classmeta) List<T>'s backing array read inline: `items = list._items; x = items[i]` (get_Item, Enumerator.MoveNext,
    // Find/Contains loops inlined). Every List<T> member that loads an element of _items does so for an index below _size - the
    // only way game code reaches those elements - and List<T>.get_Item(i) is that element for exactly those indexes (its own
    // check throws only for i >= Count), so each element load is list[i]. Only when the array local has that one definition, every
    // use of it is an element LOAD in the same block after it, and the list local is not redefined in between; else unchanged.
    private static int ListElementReads(MethodAnalysisContext method, Cpp2IL.Core.Graphs.ISILControlFlowGraph graph)
    {
        var count = 0;
        foreach (var block in graph.Blocks)
        for (var index = 0; index < block.Instructions.Count; index++)
        {
            var read = block.Instructions[index];
            if (read is not { OpCode: OpCode.Move, Operands: [LocalVariable array, FieldReference { Parent: null } field] }) continue;
            var declared = field.Field is ConcreteGenericFieldAnalysisContext concrete ? concrete.BaseFieldContext : field.Field;
            if (declared.Name != "_items" || declared.DeclaringType is not { FullName: "System.Collections.Generic.List`1" } owner
                || ReferenceEquals(owner.DeclaringAssembly, method.DeclaringType?.DeclaringAssembly)
                || field.Local.Type is not GenericInstanceTypeAnalysisContext instance || !TrivialConstructorRecovery.SameType(instance.GenericType, owner)) continue;
            var getItem = owner.Methods.FirstOrDefault(m => m.Name == "get_Item" && !m.IsStatic && m.Parameters.Count == 1
                && m.Parameters[0].ParameterType.FullName == "System.Int32" && m.Visibility == MethodAttributes.Public);
            if (getItem == null) continue;
            var list = field.Local;
            // every other mention of the array local: element loads later in this block, the list local untouched before them
            var loads = new List<Instruction>();
            var ok = true; var listRedefined = false;
            foreach (var other in graph.Instructions)
            {
                if (ReferenceEquals(other, read)) continue;
                if (other.Destination is LocalVariable written && ReferenceEquals(written, array)) { ok = false; break; }
                if (!Mentions(other, array)) continue;
                if (other is not { OpCode: OpCode.Move, Operands: [LocalVariable, ArrayAccess access] } || !ReferenceEquals(access.Array, array)
                    || Mentions(access.Index, array) || !block.Instructions.Contains(other) || block.Instructions.IndexOf(other) < index) { ok = false; break; }
                loads.Add(other);
            }
            if (!ok || loads.Count == 0) continue;
            var last = loads.Max(l => block.Instructions.IndexOf(l));
            for (var k = index + 1; k < last; k++)
                if (block.Instructions[k].Destination is LocalVariable redefined && ReferenceEquals(redefined, list)) listRedefined = true;
            if (listRedefined) continue;
            var target = new ConcreteGenericMethodAnalysisContext(getItem, instance.GenericArguments, []);
            foreach (var load in loads)
            {
                var access = (ArrayAccess)load.Operands[1];
                load.OpCode = OpCode.Call;
                load.SetOperands(target, load.Operands[0], list, access.Index);
                load.NativeReadSize = 0;
            }
            block.Instructions.RemoveAt(index);
            index--;
            count += loads.Count;
        }
        return count;
    }

    // (gap-classmeta) a primitive's own value field (Int32.m_value: its only instance field, at offset 0, of its own type) is its
    // whole storage, never a member the source names, and private in every class library: a store through `ref int` that typing read
    // as `p.m_value = v` (DailyEventWork.UpdateDateCheck's diffdays) is `*p = v` (stind), a read is `*p`; on the value itself it is
    // the value. Runs late (RunLate), after every pass that may still produce it; independent of the native access width.
    public static int RunLate(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        // List<T> element loads run here too: by now every access through the element is field-resolved with the element's type
        // (run early, the element local lost its array-element type to a later re-typing: NotesLane.DeactiveNotesBg)
        var count = ListElementReads(method, graph) + SetterWrites(method, graph);
        foreach (var instruction in graph.Instructions)
        {
            if (instruction.OpCode != OpCode.Move || instruction.Operands.Count != 2) continue;
            for (var slot = 0; slot < 2; slot++)
            {
                if (instruction.Operands[slot] is not FieldReference { Parent: null, Offset: 0 } field || !IsPrimitiveStorage(field.Field)) continue;
                var primitive = field.Field.DeclaringType!;
                if (field.Local.Type is ByRefTypeAnalysisContext { ElementType: { } referent } && TrivialConstructorRecovery.SameType(referent, primitive))
                    instruction.SetOperand(slot, new MemoryOperand(field.Local));
                else if (field.Local.Type != null && TrivialConstructorRecovery.SameType(field.Local.Type, primitive))
                    instruction.SetOperand(slot, field.Local);
                else continue;
                count++;
            }
        }
        return count;
    }

    // (gap-classmeta) a WRITE of another assembly's non-public field that a proven setter is exactly (`str Rt, [x0, #off]; ret` of
    // the value parameter): Rect.m_XMin = v -> rect.x = v, PointerEventData's backing fields -> their setters. The value must be a
    // local or a constant of the setter's kind; anything else stays as it is.
    private static int SetterWrites(MethodAnalysisContext method, Cpp2IL.Core.Graphs.ISILControlFlowGraph graph)
    {
        var catalog = SetterCatalogs.GetValue(method.AppContext, app => new(() => Build(app, true))).Value;
        if (catalog.Count == 0) return 0;
        var count = 0;
        foreach (var instruction in graph.Instructions)
        {
            if (instruction is not { OpCode: OpCode.Move, Operands: [FieldReference { Parent: null } write, var value] }) continue;
            var declared = write.Field is ConcreteGenericFieldAnalysisContext concrete ? concrete.BaseFieldContext : write.Field;
            if (declared.IsStatic || !catalog.TryGetValue(declared, out var setter)
                || declared.DeclaringType?.GenericParameters.Count == 0 && write.Offset != declared.Offset
                || declared.DeclaringType is not { } owner || ReferenceEquals(owner.DeclaringAssembly, method.DeclaringType?.DeclaringAssembly)) continue;
            var floating = Expected(declared.FieldType).Kind == 'f';
            if (value is not (LocalVariable or FloatLiteral or DoubleLiteral) && !(value is Immediate && !floating)
                || value is FloatLiteral or DoubleLiteral && !floating) continue;
            var receiverType = write.Local.Type;
            var byRef = receiverType is ByRefTypeAnalysisContext { ElementType: { } element } ? element : null;
            var holder = byRef ?? receiverType;
            if (holder == null) continue;
            MethodAnalysisContext target = setter;
            if (owner.GenericParameters.Count > 0)
            {
                if (holder is not GenericInstanceTypeAnalysisContext instance || !TrivialConstructorRecovery.SameType(instance.GenericType, owner)) continue;
                target = new ConcreteGenericMethodAnalysisContext(setter, instance.GenericArguments, []);
            }
            else if (!TrivialConstructorRecovery.SameType(holder, owner)) continue;
            IOperand receiver = write.Local;
            if (owner.IsValueType && byRef == null) receiver = new AddressOf(write.Local);
            else if (!owner.IsValueType && byRef != null) continue;
            instruction.OpCode = OpCode.CallVoid;
            instruction.SetOperands(target, receiver, value);
            instruction.NativeWriteSize = 0;
            count++;
        }
        return count;
    }

    private static bool IsPrimitiveStorage(FieldAnalysisContext field)
    {
        var owner = field.DeclaringType;
        if (owner == null || field.IsStatic || field.Offset != 0 || !TrivialConstructorRecovery.SameType(field.FieldType, owner)
            || owner.FullName is not ("System.Boolean" or "System.Byte" or "System.SByte" or "System.Char" or "System.Int16" or "System.UInt16"
                or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.Single" or "System.Double"
                or "System.IntPtr" or "System.UIntPtr")) return false;
        return owner.Fields.Where(f => !f.IsStatic).ToArray() is [var only] && ReferenceEquals(only, field);
    }

    private static bool Mentions(IOperand? operand, LocalVariable local) => operand switch
    {
        null => false,
        LocalVariable l => ReferenceEquals(l, local),
        ArrayAccess a => ReferenceEquals(a.Array, local) || Mentions(a.Index, local),
        FieldReference f => ReferenceEquals(f.Local, local),
        AddressOf a => Mentions(a.Target, local),
        PointerAccess p => ReferenceEquals(p.Base, local) || Mentions(p.Index, local),
        ArrayLength l => Mentions(l.Array, local),
        _ => false
    };

    private static bool Mentions(Instruction instruction, LocalVariable local) => instruction.Operands.Any(o => Mentions(o, local));

    private static Dictionary<FieldAnalysisContext, MethodAnalysisContext> Build(ApplicationAnalysisContext app, bool setters)
    {
        var result = new Dictionary<FieldAnalysisContext, MethodAnalysisContext>();
        try
        {
            var binary = app.Binary;
            // per base getter: the field each native body proves (null: one body does not prove it)
            var proofs = new Dictionary<MethodAnalysisContext, FieldAnalysisContext?>();
            foreach (var (address, methods) in app.MethodsByAddress)
            foreach (var method in methods.Distinct())
            {
                var getter = method is ConcreteGenericMethodAnalysisContext c ? c.BaseMethodContext : method;
                if (getter.IsStatic || getter.Parameters.Count != (setters ? 1 : 0) || getter.GenericParameters.Count != 0
                    || getter.Visibility != MethodAttributes.Public || getter.DeclaringType is not { } owner
                    || owner.Properties.Count(p => ReferenceEquals(setters ? p.Setter : p.Getter, getter)) != 1
                    || getter.IsVirtual && !((getter.Attributes & MethodAttributes.Final) != 0 || owner.IsSealed || owner.IsValueType)) continue;
                // a generic owner: offsets only per instantiation (the definition's are all 0) - a body whose owner layout is unknown
                // is no evidence either way; any other body that is not the one-field load disproves the getter
                TypeAnalysisContext? layoutOwner = owner;
                if (owner.GenericParameters.Count > 0)
                    layoutOwner = method is ConcreteGenericMethodAnalysisContext && !owner.IsValueType ? method.DeclaringType : null;
                if (layoutOwner == null) continue;
                FieldAnalysisContext? proven = null; var evidence = true;
                if (address != 0 && app.GetAddressOfNextFunctionStart(address) >= address + 8   // the ret ends it; padding may follow
                    && binary.TryMapVirtualAddressToRaw(address, out var raw) && raw >= 0 && raw <= binary.RawLength - 8)
                    proven = Prove(owner, layoutOwner, getter, binary.GetRawBinaryContent().Slice((int)raw, 8), setters, out evidence);
                if (!evidence) continue;
                if (DebugOwner != null && getter.DeclaringType?.FullName == DebugOwner)
                    lock (Catalogs) System.IO.File.AppendAllText(DumpPath + ".debug", $"{address:X}\t{method.GetType().Name}\t{getter.Name}\t{proven?.Name}\t{string.Join(",", owner.Fields.Select(f => f.Name + "@" + f.Offset))}\n");
                if (!proofs.TryGetValue(getter, out var known)) proofs[getter] = proven;
                else if (!ReferenceEquals(known, proven)) proofs[getter] = null;
            }
            foreach (var group in proofs.Where(p => p.Value != null).GroupBy(p => p.Value!))
                result[group.Key] = group.Select(p => p.Key).OrderBy(g => g.Name, StringComparer.Ordinal).First();
            if (!string.IsNullOrEmpty(DumpPath))
                System.IO.File.WriteAllLines(DumpPath + (setters ? ".setters" : ""), result.Select(p => $"{p.Key.DeclaringType?.FullName}\t{p.Key.Name}\t{p.Key.Offset}\t{p.Value.Name}\t{p.Key.DeclaringType?.DeclaringAssembly.Definition.AssemblyName.Name}")
                    .OrderBy(l => l, StringComparer.Ordinal));
        }
        catch (Exception)
        {
            result.Clear();
        }
        return result;
    }

    // the one instance field `ldr Rt0, [x0, #imm]; ret` reads, with its exact width and signedness, or null
    private static FieldAnalysisContext? Prove(TypeAnalysisContext owner, TypeAnalysisContext layoutOwner, MethodAnalysisContext getter, ReadOnlySpan<byte> bytes, bool setter, out bool evidence)
    {
        evidence = true;
        if (BitConverter.ToUInt32(bytes[4..]) != 0xD65F03C0u) return null;
        var word = BitConverter.ToUInt32(bytes[..4]);
        if (((word >> 5) & 31) != 0) return null;   // Rn = x0
        (int Size, char Kind) shape;
        if (setter)
        {
            // the value parameter: X1 (after this) for an integer / reference, V0 for a float
            shape = (word & 0xFFC00000u) switch
            {
                0x39000000u => (1, 'u'), 0x79000000u => (2, 'u'), 0xB9000000u => (4, 'i'), 0xF9000000u => (8, 'i'),
                0xBD000000u => (4, 'f'), 0xFD000000u => (8, 'f'),
                _ => (0, '?')
            };
            if (shape.Size == 0 || (word & 31) != (shape.Kind == 'f' ? 0u : 1u)) return null;
            if (getter.Parameters[0].ParameterType is not { } valueType) return null;
            var stored = ProveField(owner, layoutOwner, shape, word, out evidence, out var instanceType);
            if (stored == null) return null;
            var declared = instanceType ?? stored.FieldType;
            // a narrow store of a signed field writes the same bits
            var width = Expected(declared);
            if (width.Size != shape.Size || width.Kind == 'f' != (shape.Kind == 'f') || !TrivialConstructorRecovery.SameType(valueType, stored.FieldType)
                || !TrivialConstructorRecovery.SameType(getter.ReturnType, getter.AppContext.SystemTypes.SystemVoidType)) return null;
            return stored;
        }
        if ((word & 31) != 0) return null;   // Rt = 0
        shape = (word & 0xFFC00000u) switch
        {
            0x39400000u => (1, 'u'), 0x39C00000u or 0x39800000u => (1, 's'),
            0x79400000u => (2, 'u'), 0x79C00000u or 0x79800000u => (2, 's'),
            0xB9400000u => (4, 'i'), 0xB9800000u => (4, 's'),
            0xF9400000u => (8, 'i'),
            0xBD400000u => (4, 'f'), 0xFD400000u => (8, 'f'),
            _ => (0, '?')
        };
        if (shape.Size == 0) return null;
        var field = ProveField(owner, layoutOwner, shape, word, out evidence, out var loadedType);
        if (field == null) return null;
        var expected = Expected(loadedType ?? field.FieldType);
        // ldrsw / signed narrow loads of a signed field are the same value; 32-bit ldr of Int32/UInt32 either way
        var same = expected == shape || expected.Kind == 's' && shape.Kind == 's' && expected.Size == shape.Size;
        if (!same || !TrivialConstructorRecovery.SameType(getter.ReturnType, field.FieldType)) return null;
        return field;
    }

    // the one instance field at the access's offset (a generic owner: in this instantiation's layout), with this instantiation's type
    private static FieldAnalysisContext? ProveField(TypeAnalysisContext owner, TypeAnalysisContext layoutOwner, (int Size, char Kind) shape, uint word,
        out bool evidence, out TypeAnalysisContext? instanceType)
    {
        evidence = true; instanceType = null;
        var offset = (long)((word >> 10) & 0xFFF) * shape.Size;
        // a class's field offsets include the object header; a struct method's `this` is the unboxed value
        FieldAnalysisContext field;
        if (!ReferenceEquals(layoutOwner, owner))
        {
            if (GenericInstanceFieldLayout.InheritedFields(layoutOwner) is not { } storage) { evidence = false; return null; }
            var hits = storage.Where(f => f.Offset == offset).ToArray();
            if (hits is not [var hit] || hit.Size != shape.Size) return null;
            field = hit.Field is ConcreteGenericFieldAnalysisContext concrete ? concrete.BaseFieldContext : hit.Field;
            instanceType = hit.Field.FieldType;   // T as this instantiation has it (the width)
            if (!ReferenceEquals(field.DeclaringType, owner)) return null;
        }
        else
        {
            var matches = owner.Fields.Where(f => !f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0 && f.Offset == offset).ToArray();
            if (matches is not [var only]) return null;
            field = only;
        }
        if ((instanceType ?? field.FieldType) is GenericParameterTypeAnalysisContext) return null;
        return field;
    }

    private static (int Size, char Kind) Expected(TypeAnalysisContext declaredType)
    {
        var type = declaredType.IsEnumType ? declaredType.EnumUnderlyingType! : declaredType;
        return type.FullName switch
        {
            "System.Boolean" or "System.Byte" => (1, 'u'), "System.SByte" => (1, 's'),
            "System.Char" or "System.UInt16" => (2, 'u'), "System.Int16" => (2, 's'),
            "System.Int32" or "System.UInt32" => (4, 'i'),
            "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr" => (8, 'i'),
            "System.Single" => (4, 'f'), "System.Double" => (8, 'f'),
            _ => type.IsValueType ? (0, '?') : (8, 'i')
        };
    }
}
