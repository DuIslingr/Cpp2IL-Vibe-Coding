using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-rejects r9) `str xzr, [x20]` with x20 = &this._yesnoResult: one zero store of exactly a struct field's size is that
// field set to default (`_yesnoResult = null` of a Nullable<BtlYesNo>). Field resolution typed the destination as the whole
// struct field and kept the integer 0 (verify: stores I4 into a V:Nullable`1 field). Only when the native store writes the
// struct's whole size (closed generic instances by their proven per-instantiation layout).
public static class WholeZeroStructStoreRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var count = 0;
        foreach (var store in graph.Instructions)
        {
            if (store is not { OpCode: OpCode.Move, Operands: [var target, Immediate { Value: 0 }] } || store.NativeWriteSize <= 0) continue;
            var type = target switch
            {
                FieldReference field => field.Field.FieldType,
                LocalVariable local => local.Type is null or { FullName: "System.Object" } ? ZeroedStructSlotType(method, graph, local) ?? local.Type : local.Type,
                _ => null
            };
            if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_ZEROSLOT") == method.UnderlyingPointer.ToString("X"))
                System.Console.Error.WriteLine($"ZEROSLOT {store} width={store.NativeWriteSize} type={type?.FullName} generic={type?.HasAnyGenericParameters()}");
            if (type is not { IsValueType: true, IsEnumType: false } || TypeSizes.IsScalarValueType(type) || type.HasAnyGenericParameters()) continue;
            long size = type is GenericInstanceTypeAnalysisContext
                ? ClosedGenericValueLayout.TryGet(type, 8) is { } layout ? layout.Size : -1
                : TypeSizes.UnboxedSize(type, 8);
            if (size <= 0 || store.NativeWriteSize != size && PairZeroWidth(method, store, target) != size) continue;
            store.SetOperand(1, new DefaultStructValue(type));
            if (target is LocalVariable { Type: null or { FullName: "System.Object" } } untyped) untyped.Type = type;
            count++;
        }
        return count;
    }

    // (gap-dispatch) an UNTYPED (or merely Object-typed) frame slot zeroed whole (`stp xzr, xzr, [sp]` before `new ValueTuple<bool, string>(ok, msg)` built in
    // place: EvCmdBirthMonthInput's lambda) whose every other use is as the `this` address of instance methods of one struct T,
    // or the method's return when it returns T, and whose every definition is such a zero store: the slot is a T and the
    // store default(T)
    private static TypeAnalysisContext? ZeroedStructSlotType(MethodAnalysisContext method, Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, LocalVariable local)
    {
        TypeAnalysisContext? type = null;
        foreach (var instruction in graph.Instructions)
        {
            if (ReferenceEquals(instruction.Destination, local))
            {
                if (instruction is not { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 }] }) return null;
                continue;
            }
            for (var slot = 0; slot < instruction.Operands.Count; slot++)
            {
                var operand = instruction.Operands[slot];
                var mentions = ReferenceEquals(operand, local) || operand is AddressOf { Target: LocalVariable addressed } && ReferenceEquals(addressed, local)
                    || operand is MemoryOperand { Base: LocalVariable b } && ReferenceEquals(b, local) || operand is FieldReference { Local: var fl } && ReferenceEquals(fl, local);
                if (!mentions) continue;
                TypeAnalysisContext? here = null;
                if (instruction.IsCall && operand is AddressOf && instruction.Operands[0] is MethodAnalysisContext { IsStatic: false } callee
                    && slot == (instruction.OpCode == OpCode.CallVoid ? 1 : 2) && callee.DeclaringType is { IsValueType: true } declaring)
                    // a generic struct's method seen on its definition: the closed instance the method returns, when it is that one
                    here = declaring.HasAnyGenericParameters() && method.ReturnType is GenericInstanceTypeAnalysisContext closed
                        && TrivialConstructorRecovery.SameType(closed.GenericType, declaring) ? closed : declaring;
                else if (instruction is { OpCode: OpCode.Return } && slot == 0 && ReferenceEquals(operand, local) && method.ReturnType.IsValueType)
                    here = method.ReturnType;
                if (here == null || type != null && !TrivialConstructorRecovery.SameType(type, here)) return null;
                type = here;
            }
        }
        return type;
    }

    // (gap-dispatch) `stp xzr, xzr, [sp]` lifts as two zero stores into two adjacent frame slots, the second removed as dead
    // later: a zero store into a frame slot at an STP of the zero register as BOTH sources, the first of the two lifted stores, wrote the whole pair - 16 bytes (X) or 8 (W). 0 otherwise.
    private static long PairZeroWidth(MethodAnalysisContext method, Instruction store, IOperand target)
    {
        if (target is not LocalVariable { Register.Name: { } slot } || !slot.StartsWith("stack_") || store.NativeAddress == 0
            || method.AppContext.Binary is not LibCpp2IL.NintendoSwitch.NsoFile nso || nso.ReadOnlyMappedData(store.NativeAddress, 4) is not { Length: 4 } bytes)
            return 0;
        var word = System.BitConverter.ToUInt32(bytes, 0);
        if ((word & 0x1F) != 31 || ((word >> 10) & 0x1F) != 31) return 0;   // Rt = Rt2 = zero register
        var top = word & 0xFFC00000;
        long width = top is 0xA9000000 or 0xA9800000 or 0xA8800000 ? 16 : top is 0x29000000 or 0x29800000 or 0x28800000 ? 8 : 0;
        if (width == 0) return 0;
        // the first of the pair in the lifted order (ConvertedIsil keeps every lifted instruction, the nopped second store too):
        // the next lifted instruction carries the same native address and the previous one does not
        if (method.ConvertedIsil is not { } lifted) return 0;
        var at = lifted.IndexOf(store);
        if (at < 0 || at + 1 >= lifted.Count || lifted[at + 1].NativeAddress != store.NativeAddress
            || at > 0 && lifted[at - 1].NativeAddress == store.NativeAddress) return 0;
        return width;
    }
}
