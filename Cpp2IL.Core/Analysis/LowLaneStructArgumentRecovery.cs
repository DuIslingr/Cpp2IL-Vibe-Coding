using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-rejects r9) A small struct travels in general registers: its first 8 bytes in one register (SessionEventData { int
// stationIndex; SessionEventType eventType } in x1, ValueTuple<PokemonTraGroup, Transform> in x1:x2). A callee taking a scalar
// or a reference reads its register's low bytes - the struct's field at offset 0 when that field fills exactly the width the
// callee reads (LeaveOtherPlayer(eventData.stationIndex) passes x1 as is; (x.Item1 == traGroup) passes x1). The lifted call
// then has the struct-typed local where the scalar/reference is wanted: invalid IL. Pass that field instead - only for a
// struct of general-register fields (no HFA, no float), at most 16 bytes, whose offset-0 field is of the parameter's kind and
// width (a reference assignable to the parameter type).
public static class LowLaneStructArgumentRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        var count = 0;
        foreach (var block in graph.Blocks)
        foreach (var call in block.Instructions.ToArray())
        {
            if (!call.IsCall || call.Operands.FirstOrDefault() is not MethodAnalysisContext callee) continue;
            var first = call.OpCode == OpCode.CallVoid ? 1 : 2;
            var wanted = new List<(int Slot, TypeAnalysisContext Type)>();
            if (!callee.IsStatic && callee.DeclaringType is { IsValueType: false } owner) wanted.Add((first, owner));
            var parametersAt = first + (callee.IsStatic ? 0 : 1);
            for (var p = 0; p < callee.Parameters.Count; p++) wanted.Add((parametersAt + p, callee.Parameters[p].ParameterType));
            foreach (var (slot, parameterType) in wanted)
            {
                if (slot >= call.Operands.Count || call.Operands[slot] is not LocalVariable { Type: { IsValueType: true, IsEnumType: false } structType } value
                    || TypeSizes.IsScalarValueType(structType) || parameterType is GenericParameterTypeAnalysisContext
                    || parameterType is ByRefTypeAnalysisContext or PointerTypeAnalysisContext
                    || parameterType.IsValueType && !TypeSizes.IsScalarValueType(parameterType)) continue;
                if (FirstGeneralField(structType) is not { } field) continue;
                var fieldType = field.FieldType;
                if (!Matches(fieldType, parameterType)) continue;
                var name = "low_lane_" + nextIndex;
                var read = new LocalVariable(name, new Register(null, name), fieldType);
                method.Locals.Add(read);
                block.Instructions.Insert(block.Instructions.IndexOf(call), new Instruction(nextIndex++, OpCode.Move, read, new FieldReference(field, value, 0)));
                call.SetOperand(slot, read);
                count++;
            }
        }
        return count;
    }

    private static List<FieldAnalysisContext> InstanceFields(TypeAnalysisContext type)
        => (type is GenericInstanceTypeAnalysisContext g ? g.GenericType : type).Fields
            .Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0).ToList();

    // the offset-0 field of a struct of at most 16 bytes made only of references and integers (each 8-aligned slot one
    // general register), or null; a generic instance only with reference type arguments (the shared layout: one slot each)
    private static FieldAnalysisContext? FirstGeneralField(TypeAnalysisContext type)
    {
        if (type.HasAnyGenericParameters() || Arm64HfaLayout.Fields(type) != null) return null;
        var fields = InstanceFields(type);
        if (fields.Count == 0) return null;
        if (type is GenericInstanceTypeAnalysisContext instance)
        {
            if (instance.GenericArguments.Any(a => a.IsValueType || a is GenericParameterTypeAnalysisContext) || fields.Count > 2) return null;
            var concrete = fields.Select(f => (FieldAnalysisContext)new ConcreteGenericFieldAnalysisContext(f, instance)).ToList();
            if (concrete.Any(f => f.FieldType.IsValueType || f.FieldType is GenericParameterTypeAnalysisContext)) return null;
            // the first declared field of an all-reference instance sits at offset 0 (fields in declaration order, 8 bytes each)
            return concrete[0];
        }
        if (type.IsGenericInstance || TypeSizes.UnboxedSize(type, 8) is <= 0 or > 16) return null;
        foreach (var f in fields)
        {
            var storage = f.FieldType.IsEnumType ? f.FieldType.EnumUnderlyingType : f.FieldType;
            if (storage == null || storage.IsValueType && (!TypeSizes.IsScalarValueType(storage)
                    || storage.FullName is "System.Single" or "System.Double")) return null;
        }
        return fields.Where(f => f.Offset == 0).ToList() is [var only] ? only : null;
    }

    private static bool Matches(TypeAnalysisContext fieldType, TypeAnalysisContext parameterType)
    {
        if (!parameterType.IsValueType)
        {
            if (fieldType.IsValueType) return false;
            var seen = new HashSet<TypeAnalysisContext>();
            for (var current = fieldType; current != null && seen.Add(current) && seen.Count <= 32; current = current.BaseType)
                if (TrivialConstructorRecovery.SameType(current, parameterType)) return true;
            return parameterType.FullName == "System.Object";
        }
        static TypeAnalysisContext? Storage(TypeAnalysisContext t) => t.IsEnumType ? t.EnumUnderlyingType : t;
        if (Storage(fieldType) is not { IsValueType: true } fieldStorage || Storage(parameterType) is not { } parameterStorage
            || fieldStorage.FullName is "System.Single" or "System.Double" || parameterStorage.FullName is "System.Single" or "System.Double"
            || fieldStorage.FullName is "System.Boolean" != parameterStorage.FullName is "System.Boolean") return false;
        var fieldWidth = TypeSizes.UnboxedSize(fieldStorage, 8);
        var parameterWidth = TypeSizes.UnboxedSize(parameterStorage, 8);
        // the callee reads exactly the field's bytes (w for 4, x for 8); narrower reads are sign/zero views we do not prove
        return fieldWidth == parameterWidth && fieldWidth is 4 or 8;
    }
}
