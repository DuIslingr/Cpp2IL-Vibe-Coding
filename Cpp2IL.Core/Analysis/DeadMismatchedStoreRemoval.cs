using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-verify r3) A plain copy into a local of a value of another kind (an address into an interface local, an object into an
// IntPtr local, a float into a struct local), where the local is DEAD after the copy (no path reads it before writing it
// again): out of SSA the copy coalescer merged a register that briefly held something else (FieldPlayerEntity.
// UpdateInputOperation: x1 = &hitNormal for one CheckGriCollisionMoveEntity call, later the ICheckGridFunc argument of the
// next one, joined in one local - "stores M into a O local"). The copy carries nothing anyone reads, and as CIL it is an
// invalid store: dropped. Only pure sources (locals, addresses of locals, constants), never in a method with native try
// regions (a handler could read the local), never parameters / this / the return buffer.
public static class DeadMismatchedStoreRemoval
{
    private enum Kind { Unknown, Reference, Integer, Float, Pointer, Struct }

    private static (Kind Kind, TypeAnalysisContext? Type) KindOf(TypeAnalysisContext? type) => type switch
    {
        null => (Kind.Unknown, null),
        PointerTypeAnalysisContext or ByRefTypeAnalysisContext => (Kind.Pointer, null),
        GenericParameterTypeAnalysisContext => (Kind.Unknown, null),
        _ when type.FullName is "System.IntPtr" or "System.UIntPtr" => (Kind.Pointer, null),
        _ when type.FullName is "System.Single" or "System.Double" => (Kind.Float, null),
        _ when type.IsEnumType || TypeSizes.IsScalarValueType(type) => (Kind.Integer, null),
        _ when type.IsValueType => (Kind.Struct, type),
        _ => (Kind.Reference, null),
    };

    private static bool Mismatched((Kind Kind, TypeAnalysisContext? Type) value, (Kind Kind, TypeAnalysisContext? Type) slot)
    {
        if (value.Kind == Kind.Unknown || slot.Kind == Kind.Unknown) return false;
        if (value.Kind == Kind.Struct && slot.Kind == Kind.Struct)
            return !TrivialConstructorRecovery.SameType(value.Type!, slot.Type!) && value.Type!.FullName != slot.Type!.FullName;
        // native ints and integers mix freely in CIL
        if (value.Kind is Kind.Integer or Kind.Pointer && slot.Kind is Kind.Integer or Kind.Pointer) return false;
        return value.Kind != slot.Kind;
    }

    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.NativeTryRegions is { Count: > 0 }) return 0;
        var removed = 0;
        foreach (var block in graph.Blocks)
            for (var index = 0; index < block.Instructions.Count; index++)
            {
                var instruction = block.Instructions[index];
                if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable { Type: { } slotType } destination, var source] }
                    || destination.IsThis || destination.IsMethodInfo || destination.IsReturnBuffer || destination.IsReturn
                    || destination.ParameterIndex >= 0 || method.ParameterLocals.Contains(destination))
                    continue;
                (Kind Kind, TypeAnalysisContext? Type) value = source switch
                {
                    AddressOf { Target: LocalVariable } => (Kind.Pointer, null),
                    LocalVariable { Type: var sourceType } => KindOf(sourceType),
                    FloatLiteral or DoubleLiteral => (Kind.Float, null),
                    Immediate { Value: not 0 } => (Kind.Integer, null),
                    _ => (Kind.Unknown, null),
                };
                if (!Mismatched(value, KindOf(slotType)) || !HiddenBufferReturnRecovery.DeadAfter(block, index, destination)) continue;
                instruction.OpCode = OpCode.Nop;
                instruction.SetOperands();
                removed++;
            }
        return removed;
    }
}
