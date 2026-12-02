using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Analysis;

// ADD object, exact field offset is an address, not a field value or a local
// temporary. Recover only known ref/out parameters and unambiguous complete
// metadata fields. Keep the native address computation and original call order.
public static class ByRefFieldArgumentRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not {} graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var instructions = graph.Instructions.ToArray();
        if (!instructions.Any(i => i.OpCode == OpCode.Add && i.NativeArithmeticSize == 8)) return 0;
        var writes = instructions.Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.ToArray());
        var dominance = new DominatorInfo(graph);
        var singles = writes.Where(p => p.Value.Length == 1).ToDictionary(p => p.Key, p => p.Value[0]);
        bool Before(Instruction definition, Instruction use)
        {
            var a = graph.Blocks.Single(b => b.Instructions.Contains(definition));
            var b = graph.Blocks.Single(b => b.Instructions.Contains(use));
            return ReferenceEquals(a, b) ? a.Instructions.IndexOf(definition) < a.Instructions.IndexOf(use) : dominance.Dominates(a, b);
        }
        var changes = 0;
        foreach (var call in instructions)
        {
            if (call.OpCode is not (OpCode.Call or OpCode.CallVoid)
                || call.Operands.FirstOrDefault() is not MethodAnalysisContext callee) continue;
            var first = (call.OpCode == OpCode.CallVoid ? 1 : 2) + (callee.IsStatic ? 0 : 1);
            // (BDSP fork) parameter -1: a struct method's receiver is a reference to the struct as well (StatueItemData.ToSaveData:
            // this+0xC passed to Vector2Int.get_x is &this.pos, not a Vector2Int local holding an address)
            for (var parameter = callee.IsStatic || callee.DeclaringType is not { IsValueType: true } ? 0 : -1;
                 parameter < callee.Parameters.Count && first + parameter < call.Operands.Count; parameter++)
            {
                var parameterType = parameter < 0 ? new ByRefTypeAnalysisContext(callee.DeclaringType!)
                    : callee.Parameters[parameter].ParameterType;
                if (parameterType is not ByRefTypeAnalysisContext {ElementType: {} element}
                    || element.HasAnyGenericParameters()
                    || call.Operands[first + parameter] is not LocalVariable pointer
                    || !writes.TryGetValue(pointer, out var addressWrites) || addressWrites.Length != 1
                    || SsaFieldAddressRecovery.Flatten(addressWrites[0], singles) is not {OpCode: OpCode.Add, NativeArithmeticSize: 8,
                        Operands: [_, LocalVariable {Type: {} rootType} root, Immediate {Value: >= 0} offset] }
                    || !Before(addressWrites[0], call)) continue;
                var address = addressWrites[0];
                var owner = rootType is ByRefTypeAnalysisContext {ElementType: {IsValueType: true} value} ? value : rootType;
                // (BDSP fork) a struct method's own `this` is a reference to the struct, typed as the struct itself
                var structThis = root.IsThis && ReferenceEquals(owner, rootType) && owner.IsValueType && !owner.IsEnumType;
                if (owner.HasAnyGenericParameters()
                    || (ReferenceEquals(owner, rootType) && !structThis && (owner.IsValueType || owner.Type is not
                        (Il2CppTypeEnum.IL2CPP_TYPE_CLASS or Il2CppTypeEnum.IL2CPP_TYPE_GENERICINST or Il2CppTypeEnum.IL2CPP_TYPE_STRING)))) continue;
                if (instructions.Any(i => i.ImplicitDefinition != null
                    && (Equals(i.ImplicitDefinition, root.Register) || Equals(i.ImplicitDefinition, pointer.Register)))) continue;
                if (writes.TryGetValue(root, out var rootWrites))
                {
                    if (rootWrites.Length != 1 || method.ParameterLocals.Contains(root) || !Before(rootWrites[0], address)) continue;
                }
                else if (!method.ParameterLocals.Contains(root)) continue;
                var referenceSlot = !element.IsValueType && element.Type is
                    Il2CppTypeEnum.IL2CPP_TYPE_CLASS or Il2CppTypeEnum.IL2CPP_TYPE_STRING or Il2CppTypeEnum.IL2CPP_TYPE_OBJECT
                    or Il2CppTypeEnum.IL2CPP_TYPE_SZARRAY or Il2CppTypeEnum.IL2CPP_TYPE_ARRAY or Il2CppTypeEnum.IL2CPP_TYPE_GENERICINST;
                // (BDSP fork) a pointer slot (ref SEND_DATA_BUFFER* p: SEND_DATA_BUFFER.GetSerialNumber(in m_buffer)) is 8 bytes too
                var size = element.IsValueType ? TypeSizes.UnboxedSize(element, 8) : referenceSlot || element is PointerTypeAnalysisContext ? 8 : 0;
                if (size <= 0 || size > int.MaxValue) continue;
                var field = NestedFieldAccess.FindAddress(owner, root, offset.Value, (int)size, method);
                if (field == null || !SameSlotType(field.Field.FieldType, element)) continue;
                // (BDSP fork) an `in` parameter only reads through the reference: C# passes a readonly field's own address
                // (BattleEnv.CopyFrom(in m_pSrcBattleEnv)), as the native code does
                var readOnlyParameter = parameter >= 0
                    && (callee.Parameters[parameter].Attributes & (ParameterAttributes.In | ParameterAttributes.Out)) == ParameterAttributes.In;
                var writable = true;
                for (var part = field; part != null; part = part.Parent)
                    writable &= (part.Field.Attributes & FieldAttributes.InitOnly) == 0;
                if (!writable && !readOnlyParameter) continue;
                call.SetOperand(first + parameter, new AddressOf(field));
                changes++;
            }
        }
        return changes;
    }

    // the field's declared type is the parameter's referent: the same context, an equal generic instance (an inherited field
    // of a generic base is a fresh concrete context), or pointers to the same type
    private static bool SameSlotType(TypeAnalysisContext fieldType, TypeAnalysisContext element)
        => TrivialConstructorRecovery.SameType(fieldType, element)
           || fieldType is PointerTypeAnalysisContext { ElementType: { } a } && element is PointerTypeAnalysisContext { ElementType: { } b }
              && SameSlotType(a, b);
}
