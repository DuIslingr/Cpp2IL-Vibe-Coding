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
            if (declared.DeclaringType?.FullName != "System.Nullable`1" || declared.IsStatic) continue;
            // the Nullable<T> instance: the parent field (a field of that type) or the local itself (a T? value local)
            TypeAnalysisContext? holder;
            IOperand receiver;
            if (read.Parent is { } parent) { holder = parent.Field.FieldType; receiver = new AddressOf(parent); }
            else if (read.Local.Type is GenericInstanceTypeAnalysisContext { IsValueType: true } valueLocal)
            { holder = valueLocal; receiver = new AddressOf(read.Local); }
            else if (read.Local.Type is ByRefTypeAnalysisContext { ElementType: GenericInstanceTypeAnalysisContext byref }) { holder = byref; receiver = read.Local; }
            else continue;
            if (holder is not GenericInstanceTypeAnalysisContext owner || owner.GenericType.FullName != "System.Nullable`1"
                || owner.GenericArguments.Count != 1 || owner.HasAnyGenericParameters()) continue;
            var argument = owner.GenericArguments[0];
            var wanted = declared.Name switch { "has_value" => "get_HasValue", "value" => "GetValueOrDefault", _ => null };
            if (wanted == null) continue;
            var definition = owner.GenericType.Methods.FirstOrDefault(m => m.Name == wanted && m.Parameters.Count == 0 && !m.IsStatic);
            if (definition == null) continue;
            var target = new ConcreteGenericMethodAnalysisContext(definition, owner.GenericArguments, []);
            var returned = wanted == "get_HasValue" ? method.AppContext.SystemTypes.SystemBooleanType : argument;
            if (destination.Type != null && !TrivialConstructorRecovery.SameType(destination.Type, returned)) continue;
            instruction.OpCode = OpCode.Call;
            instruction.SetOperands(target, destination, receiver);
            instruction.NativeReadSize = 0;
            count++;
        }
        return count;
    }
}
