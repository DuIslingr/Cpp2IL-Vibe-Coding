using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// (BDSP gap-classmeta) IL2CPP inlines Nullable&lt;T&gt;.HasValue / GetValueOrDefault() as plain reads of the struct's private
/// fields (`ldrb w8, [storage, #8]` of a static DateTime?): the recovered body named Mono's `has_value` / `value`, which the player's
/// .NET Nullable does not have (graft diffscan "bclfield"). A READ of exactly one of those fields of a Nullable&lt;T&gt; held in a
/// field or a local is the public member with the same meaning: has_value -> get_HasValue(), value -> GetValueOrDefault() (both pure,
/// never throwing), called on the struct's address. Writes stay as they are (the constructor's).
/// </summary>
public static class NullableFieldReadRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var count = 0;
        foreach (var instruction in graph.Instructions)
        {
            if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable destination, FieldReference read] }) continue;
            var declared = read.Field is ConcreteGenericFieldAnalysisContext concrete ? concrete.BaseFieldContext : read.Field;
            if (ClassGetter(method, declared, read, destination) is { } getter)
            {
                instruction.OpCode = OpCode.Call;
                instruction.SetOperands(getter, destination, read.Local);
                instruction.NativeReadSize = 0;
                count++;
                continue;
            }
            // (gap-dispatch r5) KeyValuePair<K, V>'s private key / value as well (a pair returned packed in X0, its lanes read)
            // (gap-battleui r4) and List<T> / HashSet<T>'s struct Enumerator's current element, read inline by a foreach's Current
            // (BattleSequenceSystem.BTL_SEQ_FUNC_DEF_ParticleMovePosition: HashSet<BtlvEffectInstance>.Enumerator._current) - the
            // getter returns that field as it is in both corlibs
            var enumerator = declared.DeclaringType?.FullName is "System.Collections.Generic.List`1+Enumerator" or "System.Collections.Generic.HashSet`1+Enumerator";
            if (declared.DeclaringType?.FullName is not ("System.Nullable`1" or "System.Collections.Generic.KeyValuePair`2") && !enumerator || declared.IsStatic) continue;
            // the Nullable<T> instance: the parent field (a field of that type) or the local itself (a T? value local)
            TypeAnalysisContext? holder;
            IOperand receiver;
            if (read.Parent is { } parent) { holder = parent.Field.FieldType; receiver = new AddressOf(parent); }
            else if (read.Local.Type is GenericInstanceTypeAnalysisContext { IsValueType: true } valueLocal)
            { holder = valueLocal; receiver = new AddressOf(read.Local); }
            else if (read.Local.Type is ByRefTypeAnalysisContext { ElementType: GenericInstanceTypeAnalysisContext byref }) { holder = byref; receiver = read.Local; }
            else continue;
            if (holder is not GenericInstanceTypeAnalysisContext owner || owner.GenericType.FullName != declared.DeclaringType!.FullName
                || owner.HasAnyGenericParameters()) continue;
            var pair = owner.GenericType.FullName == "System.Collections.Generic.KeyValuePair`2";
            if (owner.GenericArguments.Count != (pair ? 2 : 1)) continue;
            if (enumerator)
            {
                if (declared.Name is not ("current" or "_current")) continue;
                var getCurrent = owner.GenericType.Methods.FirstOrDefault(m => m.Name == "get_Current" && m.Parameters.Count == 0 && !m.IsStatic);
                if (getCurrent == null || destination.Type != null && !TrivialConstructorRecovery.SameType(destination.Type, owner.GenericArguments[0])
                    && destination.Type.IsValueType != owner.GenericArguments[0].IsValueType) continue;
                instruction.OpCode = OpCode.Call;
                instruction.SetOperands(new ConcreteGenericMethodAnalysisContext(getCurrent, owner.GenericArguments, []), destination, receiver);
                instruction.NativeReadSize = 0;
                count++;
                continue;
            }
            // (a pair inside another BCL struct's private field - Dictionary.Enumerator.current - is left to the passes that read it
            // through that struct's own getter: only a pair in a local or a field the generated code may name)
            if (pair && read.Parent is { } holderField
                && ((holderField.Field is ConcreteGenericFieldAnalysisContext hc ? hc.BaseFieldContext : holderField.Field).Attributes
                    & System.Reflection.FieldAttributes.FieldAccessMask) != System.Reflection.FieldAttributes.Public
                && !ReferenceEquals(holderField.Field.DeclaringType?.DeclaringAssembly, method.DeclaringType?.DeclaringAssembly)) continue;
            var wanted = (pair, declared.Name) switch
            {
                (false, "has_value") => "get_HasValue", (false, "value") => "GetValueOrDefault",
                (true, "key") => "get_Key", (true, "value") => "get_Value", _ => null,
            };
            if (wanted == null) continue;
            var definition = owner.GenericType.Methods.FirstOrDefault(m => m.Name == wanted && m.Parameters.Count == 0 && !m.IsStatic);
            if (definition == null) continue;
            var target = new ConcreteGenericMethodAnalysisContext(definition, owner.GenericArguments, []);
            var returned = wanted switch
            {
                "get_HasValue" => method.AppContext.SystemTypes.SystemBooleanType,
                "get_Value" => owner.GenericArguments[1],
                _ => owner.GenericArguments[0],
            };
            if (destination.Type != null && !TrivialConstructorRecovery.SameType(destination.Type, returned)) continue;
            instruction.OpCode = OpCode.Call;
            instruction.SetOperands(target, destination, receiver);
            instruction.NativeReadSize = 0;
            count++;
        }
        return count;
    }

    // (round 4) private fields of framework classes whose .NET namesake differs (graft diffscan "bclfield"), read inline by IL2CPP
    // from a public property: Mono's HashSet<T>._count is Count (.NET's _count also counts freed slots), IPEndPoint.m_Address /
    // m_Port are Address / Port (.NET: _address / _port). Only a direct read of the field of the object local itself.
    private static readonly Dictionary<(string Owner, string Field), string> Getters = new()
    {
        [("System.Collections.Generic.HashSet`1", "_count")] = "get_Count",
        [("System.Net.IPEndPoint", "m_Address")] = "get_Address",
        [("System.Net.IPEndPoint", "m_Port")] = "get_Port",
    };

    private static MethodAnalysisContext? ClassGetter(MethodAnalysisContext method, FieldAnalysisContext declared, FieldReference read, LocalVariable destination)
    {
        if (declared.IsStatic || read.Parent != null || declared.DeclaringType is not { IsValueType: false } definition
            || !Getters.TryGetValue((definition.FullName, declared.Name), out var name)) return null;
        var getter = definition.Methods.FirstOrDefault(m => m.Name == name && m.Parameters.Count == 0 && !m.IsStatic);
        if (getter == null || !TrivialConstructorRecovery.SameType(getter.ReturnType.IsEnumType ? getter.ReturnType : getter.ReturnType, declared.FieldType)
                && !(getter.ReturnType.FullName == declared.FieldType.FullName)) return null;
        MethodAnalysisContext target = getter;
        if (definition.GenericParameters.Count > 0)
        {
            if (read.Local.Type is not GenericInstanceTypeAnalysisContext owner || !TrivialConstructorRecovery.SameType(owner.GenericType, definition)) return null;
            target = new ConcreteGenericMethodAnalysisContext(getter, owner.GenericArguments, []);
        }
        if (destination.Type != null && destination.Type.IsValueType != getter.ReturnType.IsValueType) return null;
        return target;
    }
}
