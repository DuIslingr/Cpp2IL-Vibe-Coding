using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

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
    // (gap-memory r21, battle: MainModule.checkWinner) an untyped 8-byte read through a phi of field addresses `obj_i + k`, every
    // obj_i's class holding at k the same reference-type field F (m_setupParam of `this` or of the MainModule a call handed back):
    // the value read is an F, so later accesses through it resolve as its fields ([v + 0xE4] of BATTLE_SETUP_PARAM)
    public static int TypeFieldAddressPhiLoads(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var definitions = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.ToList());
        var count = 0;
        foreach (var load in graph.Instructions)
        {
            if (load is not { OpCode: OpCode.Move, NativeReadSize: 8, Operands: [LocalVariable { Type: null } loaded, MemoryOperand { Base: LocalVariable pointer, Index: null, Addend: 0 }] }
                || definitions.GetValueOrDefault(pointer) is not [{ OpCode: OpCode.Phi } phi] || phi.Operands.Count < 3) continue;
            TypeAnalysisContext? fieldType = null; var ok = true;
            foreach (var input in phi.Operands.Skip(1))
            {
                if (input is not LocalVariable l || definitions.GetValueOrDefault(l) is not [{ OpCode: OpCode.Add,
                        Operands: [_, LocalVariable { Type: { IsValueType: false } owner }, Immediate { Value: > 0 and < 0x10000 } offset] }]
                    || owner is SzArrayTypeAnalysisContext or PointerTypeAnalysisContext or ByRefTypeAnalysisContext or RuntimeClassTypeAnalysisContext
                        or StaticFieldStorageTypeAnalysisContext || owner.HasAnyGenericParameters()) { ok = false; break; }
                FieldAnalysisContext? field = null;
                for (var t = owner; t != null && field == null; t = t.BaseType)
                    field = t.Fields.FirstOrDefault(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0 && f.Offset == offset.Value);
                if (field is not { FieldType: { IsValueType: false } ft } || ft is PointerTypeAnalysisContext || ft.HasAnyGenericParameters()
                    || fieldType != null && !TrivialConstructorRecovery.SameType(fieldType, ft)) { ok = false; break; }
                fieldType = ft;
            }
            if (!ok || fieldType == null) continue;
            loaded.Type = fieldType;
            count++;
        }
        return count;
    }
}
