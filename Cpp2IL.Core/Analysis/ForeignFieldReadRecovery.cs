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

    // CPP2IL_FOREIGN_FIELD_DUMP=<file>: the proven field -> getter pairs, once per run
    private static readonly string? DumpPath = Environment.GetEnvironmentVariable("CPP2IL_FOREIGN_FIELD_DUMP");
    private static readonly string? DebugOwner = Environment.GetEnvironmentVariable("CPP2IL_FOREIGN_FIELD_DEBUG_OWNER");

    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.InstructionSet is not Cpp2IL.Core.InstructionSets.NewArmV8InstructionSet) return 0;
        var catalog = Catalogs.GetValue(method.AppContext, app => new(() => Build(app))).Value;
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

    private static Dictionary<FieldAnalysisContext, MethodAnalysisContext> Build(ApplicationAnalysisContext app)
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
                if (getter.IsStatic || getter.Parameters.Count != 0 || getter.GenericParameters.Count != 0
                    || getter.Visibility != MethodAttributes.Public || getter.DeclaringType is not { } owner
                    || owner.Properties.Count(p => ReferenceEquals(p.Getter, getter)) != 1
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
                    proven = Prove(owner, layoutOwner, getter, binary.GetRawBinaryContent().Slice((int)raw, 8), out evidence);
                if (!evidence) continue;
                if (DebugOwner != null && getter.DeclaringType?.FullName == DebugOwner)
                    lock (Catalogs) System.IO.File.AppendAllText(DumpPath + ".debug", $"{address:X}\t{method.GetType().Name}\t{getter.Name}\t{proven?.Name}\t{string.Join(",", owner.Fields.Select(f => f.Name + "@" + f.Offset))}\n");
                if (!proofs.TryGetValue(getter, out var known)) proofs[getter] = proven;
                else if (!ReferenceEquals(known, proven)) proofs[getter] = null;
            }
            foreach (var group in proofs.Where(p => p.Value != null).GroupBy(p => p.Value!))
                result[group.Key] = group.Select(p => p.Key).OrderBy(g => g.Name, StringComparer.Ordinal).First();
            if (!string.IsNullOrEmpty(DumpPath))
                System.IO.File.WriteAllLines(DumpPath, result.Select(p => $"{p.Key.DeclaringType?.FullName}\t{p.Key.Name}\t{p.Key.Offset}\t{p.Value.Name}\t{p.Key.DeclaringType?.DeclaringAssembly.Definition.AssemblyName.Name}")
                    .OrderBy(l => l, StringComparer.Ordinal));
        }
        catch (Exception)
        {
            result.Clear();
        }
        return result;
    }

    // the one instance field `ldr Rt0, [x0, #imm]; ret` reads, with its exact width and signedness, or null
    private static FieldAnalysisContext? Prove(TypeAnalysisContext owner, TypeAnalysisContext layoutOwner, MethodAnalysisContext getter, ReadOnlySpan<byte> bytes, out bool evidence)
    {
        evidence = true;
        if (BitConverter.ToUInt32(bytes[4..]) != 0xD65F03C0u) return null;
        var word = BitConverter.ToUInt32(bytes[..4]);
        if ((word & 0x3FF) != 0) return null;   // Rn = x0, Rt = 0
        (int Size, char Kind) shape = (word & 0xFFC00000u) switch
        {
            0x39400000u => (1, 'u'), 0x39C00000u or 0x39800000u => (1, 's'),
            0x79400000u => (2, 'u'), 0x79C00000u or 0x79800000u => (2, 's'),
            0xB9400000u => (4, 'i'), 0xB9800000u => (4, 's'),
            0xF9400000u => (8, 'i'),
            0xBD400000u => (4, 'f'), 0xFD400000u => (8, 'f'),
            _ => (0, '?')
        };
        if (shape.Size == 0) return null;
        var offset = (long)((word >> 10) & 0xFFF) * shape.Size;
        // a class's field offsets include the object header; a struct method's `this` is the unboxed value
        FieldAnalysisContext field;
        TypeAnalysisContext? instanceType = null;
        if (!ReferenceEquals(layoutOwner, owner))
        {
            // the instantiation's own layout; the field is reported as the definition's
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
        var declaredType = instanceType ?? field.FieldType;
        if (declaredType is GenericParameterTypeAnalysisContext) return null;
        var type = declaredType.IsEnumType ? declaredType.EnumUnderlyingType! : declaredType;
        var expected = type.FullName switch
        {
            "System.Boolean" or "System.Byte" => (1, 'u'), "System.SByte" => (1, 's'),
            "System.Char" or "System.UInt16" => (2, 'u'), "System.Int16" => (2, 's'),
            "System.Int32" or "System.UInt32" => (4, 'i'),
            "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr" => (8, 'i'),
            "System.Single" => (4, 'f'), "System.Double" => (8, 'f'),
            _ => type.IsValueType ? (0, '?') : (8, 'i')
        };
        // ldrsw / signed narrow loads of a signed field are the same value; 32-bit ldr of Int32/UInt32 either way
        var same = expected == shape || expected.Item2 == 's' && shape.Kind == 's' && expected.Item1 == shape.Size;
        if (!same || !TrivialConstructorRecovery.SameType(getter.ReturnType, field.FieldType)) return null;
        return field;
    }
}
