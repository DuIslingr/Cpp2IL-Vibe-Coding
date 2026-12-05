using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-verify r5) A field address kept in a register, typed only after SSA: `ldr x26, [x22, #0x20]!` (a pre-indexed load whose
// write-back leaves x22 = displayClass + 0x20) then `str x26, [x22]` - the cached-delegate store `dc.<>9__1 = action` of
// BattleSequenceSystem.BTL_SEQ_FUNC_DEF_DprParticleCreateSeal. The display class's type is known only at the end (it was Object
// through SSA), so SsaFieldAddressRecovery never saw it: the store stayed [p] with p = dc + 32 untyped (lowered as the local p
// itself before the IlGenerator guard, now an "Unmanaged memory store"). Out of SSA, late: [p + a] with p defined ONCE as
// obj + k, obj a class reference defined at most once (or a parameter never reassigned), is obj's field at k + a when exactly one
// leaf of that width starts there. The address add is left for dead-code removal.
public static class LateFieldAddressFold
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var defs = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.ToList());
        var count = 0;
        foreach (var instruction in graph.Instructions)
        {
            if (instruction.OpCode != OpCode.Move || instruction.Operands.Count != 2) continue;
            for (var slot = 0; slot < 2; slot++)
            {
                var width = slot == 0 ? instruction.NativeWriteSize : instruction.NativeReadSize;
                if (width is not (1 or 2 or 4 or 8) || instruction.Operands[slot] is not MemoryOperand { Base: LocalVariable p, Index: null } memory
                    || p.Type is { IsValueType: false } and not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext)
                    || !defs.TryGetValue(p, out var pDefs) || pDefs is not [{ OpCode: OpCode.Add, Operands: [_, LocalVariable obj, Immediate { Value: >= 0 and < 1 << 16 } k] }]
                    || obj.Type is not { IsValueType: false } objType || objType is ByRefTypeAnalysisContext or PointerTypeAnalysisContext
                        or SzArrayTypeAnalysisContext || objType.FullName == "System.Object"
                    || defs.TryGetValue(obj, out var objDefs) && objDefs.Count > 1) continue;
                var offset = k.Value + memory.Addend;
                // (a reference field of the class itself: its whole slot, as an address consumer takes it)
                if ((NestedFieldAccess.FindInMemory(objType, obj, offset, width, method)
                        ?? (width == 8 ? NestedFieldAccess.FindAddress(objType, obj, offset, width, method) : null)) is not { } field
                    || Chain(field) != offset) continue;
                var leaf = field.Field.FieldType;
                if (leaf.IsValueType ? !(TypeSizes.IsScalarValueType(leaf) || leaf.IsEnumType) || TypeSizes.UnboxedSize(leaf.IsEnumType ? leaf.EnumUnderlyingType ?? leaf : leaf, 8) != width
                        : width != 8) continue;
                instruction.SetOperand(slot, field);
                count++;
            }
        }
        if (count > 0) DeadCodeEliminator.Run(method);
        return count;
    }

    private static long Chain(FieldReference access)
    {
        long total = 0;
        for (var link = access; link != null; link = link.Parent) total += link.Offset;
        return total;
    }
}

// (gap-verify r5) One frame slot boxed as different value types at different times (il2cpp_value_box(klass, &slot)):
// EvDataManager.<RequestAssetSetUp>d MoveNext boxes a bool (isEnd) and, later, the int `graphic / 100 % 100` out of the same
// sp + 0x18, so the slot's local is typed by one of them and the other box reads it as the wrong type ("arithmetic on I8 and I4"
// into a Boolean web). A box of T whose slot was written just before (the previous instruction of its block, a store as wide as
// T) by a value of an integer computation reads that value: it gets its own temp of T. Late, out of SSA.
public static class BoxedSlotSplit
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var count = 0;
        foreach (var block in graph.Blocks)
        for (var k = 1; k < block.Instructions.Count; k++)
        {
            if (block.Instructions[k] is not { OpCode: OpCode.Box, Operands: [_, TypeAnalysisContext boxed, AddressOf { Target: LocalVariable { Type: { } slotType } slot }] } box
                || !boxed.IsValueType || TrivialConstructorRecovery.SameType(slotType, boxed) || !TypeSizes.IsScalarValueType(boxed) && !boxed.IsEnumType) continue;
            // (an integer / enum slot of the box's own width already holds the value exactly: nothing to split)
            static TypeAnalysisContext Under(TypeAnalysisContext t) => t.IsEnumType ? t.EnumUnderlyingType ?? t : t;
            static bool Integer(TypeAnalysisContext t) => Under(t).FullName is "System.SByte" or "System.Byte" or "System.Int16" or "System.UInt16"
                or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64";
            if (Integer(slotType) && Integer(boxed) && TypeSizes.UnboxedSize(Under(slotType), 8) == TypeSizes.UnboxedSize(Under(boxed), 8)) continue;
            var p = k - 1;
            while (p >= 0 && block.Instructions[p].OpCode == OpCode.Nop) p--;
            if (p < 0 || block.Instructions[p] is not { OpCode: OpCode.Move, Operands: [LocalVariable written, LocalVariable value] } store
                || !ReferenceEquals(written, slot)
                || store.NativeWriteSize != TypeSizes.UnboxedSize(boxed.IsEnumType ? boxed.EnumUnderlyingType ?? boxed : boxed, 8)) continue;
            // the value an integer computation (every definition arithmetic on integers or an integer move)
            var defs = graph.Instructions.Where(i => ReferenceEquals(i.Destination, value)).ToList();
            if (defs.Count == 0 || !defs.All(d => d.OpCode is OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide or OpCode.Modulo
                    or OpCode.And or OpCode.Or or OpCode.Xor or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned
                    || d is { OpCode: OpCode.Move, Operands: [_, Immediate] })) continue;
            var name = "boxed_slot_" + method.Locals.Count;
            var temp = new LocalVariable(name, new Register(null, name), boxed);
            method.Locals.Add(temp);
            if (value.Type is { FullName: "System.Boolean" }) value.Type = boxed.IsEnumType ? boxed.EnumUnderlyingType : boxed;
            store.SetOperand(0, temp);
            box.SetOperand(2, new AddressOf(temp));
            count++;
        }
        return count;
    }
}
