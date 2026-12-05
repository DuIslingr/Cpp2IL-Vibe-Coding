using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-verify r8) A struct of at most 8 bytes travels in one X register; a consumer of a NARROWER integer sees only the register's
// low bytes. When those bytes are exactly the struct's offset-0 field (an integral / enum field as wide as the consumer), that use
// is a read of the field: InterviewWork.ProgramToType returns FirstOrDefault<KeyValuePair<int, int>>(..)'s x0 as its enum (the
// Key), StatueEffectWindow.Show passes a KeyValuePair<int, int> where SetWazaTypeWord wants the int, FieldPoketch.IsGetHidenWaza a
// ValueTuple<SYSFLAG_INDEX, ItemNo> where GetSysFlag wants the index. Uses: a plain register copy into a local / field of that
// integer type, a return from a method of that type, a call argument of that type. Closed generics by their per-instantiation
// layout; a non-public framework field becomes its public accessor later (EngineFieldAccessorRecovery). Any other width or a
// float field is left alone (packed lanes are PackedStructLaneRecovery's).
public static class HeadLaneScalarRead
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var count = 0;
        // a call's struct result written straight into a narrower integer local (InterviewWork.ProgramToType: the enum result is
        // FirstOrDefault<KeyValuePair<int, int>>(..)'s w0): the result into a temporary of its type, then its offset-0 field
        foreach (var block in graph.Blocks)
            for (var n = 0; n < block.Instructions.Count; n++)
            {
                var call = block.Instructions[n];
                if (call is not { OpCode: OpCode.Call, Operands: [MethodAnalysisContext callee, LocalVariable { Type: { } wanted } result, ..] }
                    || callee.ReturnType is not { IsValueType: true, IsEnumType: false } returned || TypeSizes.IsScalarValueType(returned)) continue;
                var temp = new LocalVariable("head_lane_" + n + "_" + count, new Register(null, "head_lane_" + n + "_" + count), returned);
                if (Head(method, temp, wanted) is not { } head) continue;
                method.Locals.Add(temp);
                call.SetOperand(1, temp);
                block.Instructions.Insert(n + 1, new Instruction(call.Index, OpCode.Move, result, new FieldReference(head, temp, 0)) { NativeAddress = call.NativeAddress });
                count++;
            }
        foreach (var instruction in graph.Instructions.ToList())
        {
            switch (instruction)
            {
                case { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [var target, LocalVariable source] } when !ReferenceEquals(target, source):
                    var wantedType = target switch { LocalVariable { Type: { } lt } => lt, FieldReference { Field.FieldType: { } ft } => ft, _ => null };
                    // (gap-verify r9) or a native store exactly the target's width (`str w22, [x21, #0x38]` of a ValueTuple<int, int>
                    // register into an int field: its low four bytes - PoketchAppPokeHistory.OnOpen)
                    if (instruction.NativeWriteSize != 0 && (wantedType is null || (wantedType.IsEnumType ? wantedType.EnumUnderlyingType : wantedType) is not { } ws
                            || TypeSizes.UnboxedSize(ws, 8) != instruction.NativeWriteSize)) break;
                    if (wantedType != null && Head(method, source, wantedType) is { } h1) { Set(instruction, 1, h1, source); count++; }
                    break;
                case { OpCode: OpCode.Return, Operands: [LocalVariable returned] } when method.ReturnType is { } r && Head(method, returned, r) is { } h3:
                    Set(instruction, 0, h3, returned);
                    count++;
                    break;
                case { OpCode: OpCode.Call or OpCode.CallVoid, Operands: [MethodAnalysisContext callee, ..] }:
                    var first = (instruction.OpCode == OpCode.CallVoid ? 1 : 2) + (callee.IsStatic ? 0 : 1);
                    for (var p = 0; p < callee.Parameters.Count && first + p < instruction.Operands.Count; p++)
                        if (instruction.Operands[first + p] is LocalVariable argument && Head(method, argument, callee.Parameters[p].ParameterType) is { } h4)
                        { Set(instruction, first + p, h4, argument); count++; }
                    break;
            }
        }
        return count;
    }

    private static void Set(Instruction instruction, int slot, FieldAnalysisContext head, LocalVariable owner)
        => instruction.SetOperand(slot, new FieldReference(head, owner, 0));

    // the offset-0 field of the struct the local holds, when it is an integral / enum field at least as wide as `wanted` (a narrower
    // consumer sees its low bytes: (PokeType)effect.Key) and `wanted` narrower
    // than the struct (which is at most 8 bytes)
    private static FieldAnalysisContext? Head(MethodAnalysisContext method, LocalVariable holder, TypeAnalysisContext wanted)
    {
        if (holder.Type is not { IsValueType: true, IsEnumType: false } type || TypeSizes.IsScalarValueType(type) || type.HasAnyGenericParameters()
            || holder.IsReturnBuffer) return null;
        var wantedStorage = wanted.IsEnumType ? wanted.EnumUnderlyingType : wanted;
        if (wantedStorage == null || !Integral(wantedStorage)) return null;
        var width = TypeSizes.UnboxedSize(wantedStorage, 8);
        FieldAnalysisContext? head = null; long headSize = 0, size;
        if (type is GenericInstanceTypeAnalysisContext)
        {
            if (ClosedGenericValueLayout.LayoutFields(type, 8) is not { } layout) return null;
            size = layout.Size;
            var at0 = layout.Fields.Where(f => f.Offset == 0).ToList();
            if (at0.Count != 1) return null;
            head = at0[0].Field; headSize = at0[0].Size;
        }
        else
        {
            size = TypeSizes.UnboxedSize(type, 8);
            var at0 = type.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0 && f.Offset == 0).ToList();
            if (at0.Count != 1) return null;
            head = at0[0];
            var hs = head.FieldType.IsEnumType ? head.FieldType.EnumUnderlyingType : head.FieldType;
            if (hs == null || !TypeSizes.IsScalarValueType(hs)) return null;
            headSize = TypeSizes.UnboxedSize(hs, 8);
        }
        var headStorage = head.FieldType.IsEnumType ? head.FieldType.EnumUnderlyingType : head.FieldType;
        if (headStorage == null || !Integral(headStorage) || size is <= 0 or > 8 || headSize < width || width >= size
            // (a bool consumer of a wider field would not see what the native low-byte test sees)
            || wantedStorage.FullName == "System.Boolean" && headStorage.FullName != "System.Boolean") return null;
        // a field the player names the same: public, or one with a public getter the accessor pass substitutes
        var definition = type is GenericInstanceTypeAnalysisContext g ? g.GenericType : type;
        if ((head.Attributes & System.Reflection.FieldAttributes.FieldAccessMask) != System.Reflection.FieldAttributes.Public
            && AddressedStackFieldStoreRecovery.PrivateFrameworkLayout(definition) && !EngineFieldAccessorRecovery.HasGetter(method.AppContext, head)) return null;
        return head;
    }

    private static bool Integral(TypeAnalysisContext type) => type.FullName is "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16"
        or "System.Char" or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.Boolean";
}
