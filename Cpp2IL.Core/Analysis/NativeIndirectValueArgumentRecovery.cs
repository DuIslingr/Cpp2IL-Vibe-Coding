using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// AAPCS64 B.4 passes a non-homogeneous composite larger than sixteen bytes
// through the address of a caller-owned copy. CIL still takes its VALUE.
// Complete Android primary3061 and actual CFG3062 exhibit this distinction.
// This pass never assigns a type to unknown storage or rewrites a memcpy.
public static class NativeIndirectValueArgumentRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph
            || !graph.Instructions.Any(i => i.IsCall && i.Operands[0] is MethodAnalysisContext
                && i.Operands.Any(o => o is AddressOf { Target: LocalVariable { Type: not null } }
                    || o is LocalVariable { Type: { IsValueType: true } } p && method.ParameterLocals.Contains(p)))
            || !CheckedUnboxRecovery.SupportsBinaryAgnostic(method.AppContext)) return 0;
        return graph.Instructions.Sum(call => Rewrite(method, call, true));
    }

    internal static int Rewrite(MethodAnalysisContext method, Instruction call, bool reviewedImage)
    {
        if (!reviewedImage || method.ControlFlowGraph is not { } graph
            || call.OpCode is not (OpCode.Call or OpCode.CallVoid)
            || call.Operands.Count == 0 || call.Operands[0] is not MethodAnalysisContext target
            || !ReferenceEquals(target.AppContext, method.AppContext)
            || graph.Blocks.Sum(b => b.Instructions.Count(i => ReferenceEquals(i, call))) != 1)
            return 0;
        var first = (call.OpCode == OpCode.Call ? 2 : 1) + (target.IsStatic ? 0 : 1);
        if (call.Operands.Count < first + target.Parameters.Count) return 0;
        var changed = 0;
        for (var ordinal = 0; ordinal < target.Parameters.Count; ordinal++)
        {
            // (BDSP fork) the reverse: this method's own by-value struct parameter (> 16 bytes, so its native register is the
            // address of the caller's copy) handed on to a `ref`/`in` parameter of that type passes that address: ldarga
            // (BattleViewSystem.PlaySequenceWaza: GetWazaSequencePath(ref param, ..) received the value)
            if (call.Operands[first + ordinal] is LocalVariable { Type: { } passedType } parameterLocal
                && method.ParameterLocals.Contains(parameterLocal) && !parameterLocal.IsThis && !parameterLocal.IsMethodInfo
                && target.Parameters[ordinal].ParameterType is ByRefTypeAnalysisContext { ElementType: var referent }
                && TrivialConstructorRecovery.SameType(passedType, referent) && IsIndirectAggregate(passedType))
            {
                call.SetOperand(first + ordinal, new AddressOf(parameterLocal));
                changed++;
                continue;
            }
            if (call.Operands[first + ordinal] is not AddressOf { Target: LocalVariable local }
                || local.Type is not { } type || !method.Locals.Contains(local)
                || local.IsThis || local.IsMethodInfo || local.IsReturnBuffer
                || !TrivialConstructorRecovery.SameType(type, target.Parameters[ordinal].ParameterType)
                || !IsIndirectAggregate(type)) continue;
            call.SetOperand(first + ordinal, local);
            changed++;
        }
        return changed;
    }

    internal static bool IsIndirectAggregate(TypeAnalysisContext type)
    {
        // (gap-calls r11) a closed generic struct (ValueTuple`5<SearchType, string, ...>): its proven per-instantiation layout,
        // more than 16 bytes, with a non-floating leaf (so no HFA)
        if (type is GenericInstanceTypeAnalysisContext && type.IsValueType && !type.IsEnumType && !type.HasAnyGenericParameters())
            return ClosedGenericValueLayout.LayoutFields(type, 8) is { Size: > 16 and <= 4096 } closed
                && closed.Fields.Any(f => !f.Field.FieldType.IsValueType || TypeSizes.IsScalarValueType(f.Field.FieldType)
                    && !BaseCallingConventionResolver.IsFloatingPoint(f.Field.FieldType));
        if (!type.IsValueType || TypeSizes.IsScalarValueType(type)
            || type.HasAnyGenericParameters() || Arm64HfaLayout.Fields(type) != null
            || TypeSizes.UnboxedSize(type, 8) is <= 16 or > 4096) return false;
        // Positively establish a non-floating scalar leaf. A failed HFA test
        // alone is insufficient: an unknown layout or HVA must not qualify.
        // Native vector intrinsics are outside this reviewed IL2CPP contract.
        var seen = new HashSet<TypeAnalysisContext>();
        var nonFloating = false;
        var leaves = 0;
        bool Inspect(TypeAnalysisContext current, int depth)
        {
            if (depth > 12 || current.FullName.StartsWith("System.Runtime.Intrinsics.")
                || current.FullName.StartsWith("System.Numerics.Vector")
                || current.FullName.StartsWith("Unity.Burst.Intrinsics.")) return false;
            if (TypeSizes.IsScalarValueType(current))
            {
                leaves++;
                nonFloating |= !BaseCallingConventionResolver.IsFloatingPoint(current);
                return true;
            }
            // (BDSP fork) an object reference field (depth > 0) is a pointer-sized integer leaf: such a struct is no HFA either
            // (ShadowCastObject { Transform, Renderer[] ... }, MsgOpenParam) - it is passed through the caller's copy as well
            if (depth > 0 && !current.IsValueType && !current.HasAnyGenericParameters() && current is not (PointerTypeAnalysisContext
                    or ByRefTypeAnalysisContext or GenericParameterTypeAnalysisContext)
                && current.Type is LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_CLASS or LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_STRING
                    or LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_OBJECT or LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_SZARRAY
                    or LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_ARRAY or LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_GENERICINST)
            {
                nonFloating = true;
                return true;
            }
            if (!current.IsValueType || current.HasAnyGenericParameters() || !seen.Add(current))
                return false;
            var fields = current.Fields.Where(f => !f.IsStatic).ToArray();
            var valid = fields.Length > 0 && fields.All(f => Inspect(f.FieldType, depth + 1));
            seen.Remove(current);
            return valid;
        }
        // (gap-calls r8) or only floating leaves, more than four of them: no HFA has more than four members (AAPCS64 4.3.5),
        // so a known layout of five or more float/double leaves is not one either (Matrix4x4: sixteen floats, DrawMesh's copy)
        return Inspect(type, 0) && (nonFloating || leaves > 4);
    }
}
