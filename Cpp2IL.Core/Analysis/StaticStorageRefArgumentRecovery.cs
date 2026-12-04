using System.Collections.Generic;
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
    // (gap-memory r21) the same storage pointer as one input of a pointer phi whose other inputs are addresses of static fields of
    // one type T (MainModule.BtlPosToViewPos: `vposTable = multiMode == PA_A ? rule_double_vpos_PA_A : rule_double_vpos`, the
    // native code selecting &field: `ldr x8, [klass, #0xb8]; add x8, x8, #8` on one way, the bare storage pointer on the other,
    // then `ldr x20, [x8]` after the join): when the storage's static field at offset 0 is a T, that input is &Owner.Field0 and
    // the phi a `ref T`. Runs in SSA after typing. Anything else (another type at 0, no address input to agree with) stays.
    public static int RunPhis(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var count = 0;
        var definitions = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.ToList());
        foreach (var phi in graph.Instructions.Where(i => i.OpCode == OpCode.Phi && i.Operands.Count >= 3).ToList())
        {
            if (phi.Operands[0] is not LocalVariable merged) continue;
            TypeAnalysisContext? element = null; var storageInputs = new List<int>(); var ok = true;
            for (var n = 1; n < phi.Operands.Count && ok; n++)
            {
                if (phi.Operands[n] is not LocalVariable input || !definitions.TryGetValue(input, out var defs) || defs is not [var def]) { ok = false; break; }
                if (input.Type is StaticFieldStorageTypeAnalysisContext && def is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Addend: 0xB8, Index: null }] })
                    storageInputs.Add(n);
                else if (def is { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: FieldReference { Field: { IsStatic: true } field } }] }
                    && input.Type is ByRefTypeAnalysisContext { ElementType: { } t } && TrivialConstructorRecovery.SameType(t, field.FieldType)
                    && (element == null || TrivialConstructorRecovery.SameType(element, t)))
                    element = t;
                else ok = false;
            }
            if (!ok || element == null || storageInputs.Count == 0) continue;
            var plan = new List<(int Slot, Instruction Def, IOperand Address)>();
            foreach (var n in storageInputs)
            {
                var storageLocal = (LocalVariable)phi.Operands[n];
                if (StaticFieldStorageRecovery.FieldAt(((StaticFieldStorageTypeAnalysisContext)storageLocal.Type!).OwnerType, storageLocal, 0) is not { } field
                    || !TrivialConstructorRecovery.SameType(field.Field.FieldType, element)) { ok = false; break; }
                plan.Add((n, definitions[storageLocal][0], new AddressOf(field)));
            }
            if (!ok) continue;
            foreach (var (slot, def, address) in plan)
            {
                var block = graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(def));
                if (block == null) { ok = false; break; }
                var name = "static_ref_" + def.Index + "_" + slot;
                var reference = new LocalVariable(name, new Register(null, name), new ByRefTypeAnalysisContext(element));
                method.Locals.Add(reference);
                block.Instructions.Insert(block.Instructions.IndexOf(def) + 1, new Instruction(def.Index, OpCode.Move, reference, address));
                phi.SetOperand(slot, reference);
            }
            merged.Type = new ByRefTypeAnalysisContext(element);
            count++;
        }
        return count;
    }
}
