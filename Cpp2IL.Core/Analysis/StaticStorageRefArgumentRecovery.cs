using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (gap-e2e) Il2CppClass::static_fields passed straight to a `ref T` / `out T` parameter: the address of the static field at
// offset 0 (`ldr x0, [klass, #0xb8]; bl Account.GetUserId` for GetUserId(out UserAccount.UserId, UserHandle) - UserId is the
// class's first static field, so its address is the storage pointer itself, with no add). Field resolution types the load as
// the storage and leaves it a raw [klass + 0xB8] read because that use is no field access. When the callee's parameter at that
// position is a by-ref of exactly the type of the one static field at offset 0, the argument is &Owner.Field (ldsflda);
// anything else (another type, no field at 0, a by-value or pointer parameter) stays as it was.
public static class StaticStorageRefArgumentRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var count = 0;
        foreach (var call in graph.Instructions)
        {
            if (call.OpCode is not (OpCode.Call or OpCode.CallVoid) || call.Operands.Count == 0 || call.Operands[0] is not MethodAnalysisContext callee) continue;
            var first = call.OpCode == OpCode.Call ? 2 : 1;
            for (var slot = first; slot < call.Operands.Count; slot++)
            {
                if (call.Operands[slot] is not LocalVariable { Type: StaticFieldStorageTypeAnalysisContext storage } storageLocal) continue;
                var ordinal = slot - first - (callee.IsStatic ? 0 : 1);
                if (ordinal < 0 || ordinal >= callee.Parameters.Count
                    || callee.Parameters[ordinal].ParameterType is not ByRefTypeAnalysisContext { ElementType: { } wanted }
                    || StaticFieldStorageRecovery.FieldAt(storage.OwnerType, storageLocal, 0) is not { } field
                    || !TrivialConstructorRecovery.SameType(field.Field.FieldType, wanted)) continue;
                call.SetOperand(slot, new AddressOf(field));
                count++;
            }
        }
        if (count > 0) DeadCodeEliminator.Run(graph);
        return count;
    }
}
