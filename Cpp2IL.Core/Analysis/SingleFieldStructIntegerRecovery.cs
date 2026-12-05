using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-dispatch r5) A struct whose only instance field is one integer filling all of it (BTL_ACTION_PARAM { long raw }) travels in
// one X register; IL2CPP's inlined setters build it there with integer work (orr x0, x8, #3; str x0, [x1]; ret) and the lifted
// result local, typed as the struct, receives integers (verify "stores I4 into a V:BTL_ACTION_PARAM local": BTL_CLIENT.
// buildActionParamFromAiResult). Such an integer definition of a struct-typed local writes the struct's field (the integer in a
// temporary of the field's type, then local.field = it); an integer READ of such a local reads the field. Whole-struct moves,
// loads, stores, arguments and returns of the local stay as they are. Nothing else: a struct of two fields, padding, a float.
public static class SingleFieldStructIntegerRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var changed = 0;
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        foreach (var block in graph.Blocks)
            for (var n = 0; n < block.Instructions.Count; n++)
            {
                var instruction = block.Instructions[n];
                // (gap-dispatch r11) a float operation reading a struct local whole (`ldp s11, s0, [sp, #0x90]` of a Matrix4x4 in a
                // frame slot: the first register's read of the slot start kept the slot itself - EffectInstance._UpdateTransform,
                // MatrixMultiply4x3 inlined): the struct's field at offset 0 when it is a float of the operation's width
                if (instruction.NativeFloatingPointSize is 4 or 8 && instruction.OpCode is OpCode.Add or OpCode.Subtract or OpCode.Multiply
                        or OpCode.Divide)
                    for (var slot = instruction.Destination != null ? 1 : 0; slot < instruction.Operands.Count; slot++)
                        if (instruction.Operands[slot] is LocalVariable { Type: { IsValueType: true, IsEnumType: false } floatStruct } wholeRead
                            && !TypeSizes.IsScalarValueType(floatStruct) && LeadFloat(floatStruct, instruction.NativeFloatingPointSize) is { } leadFloat)
                        {
                            instruction.SetOperand(slot, new FieldReference(leadFloat, wholeRead, 0));
                            changed++;
                            // the result the typing could not see through the struct operand: the float, when nothing else defines it
                            if (instruction.Destination is LocalVariable { Type: null } floatResult
                                && graph.Instructions.Count(i => ReferenceEquals(i.Destination, floatResult)) == 1)
                                floatResult.Type = leadFloat.FieldType;
                        }
                // (gap-memory r14, F10) a field of a one-field struct type moved to/from a value of that ONE field's type (the native
                // store of TradePokeData data's 8 bytes is its byte[] pokeData: `v.data = param.m_coreData` lost the .pokeData):
                // the field's leaf. Same width by construction (the struct is exactly its field); whole-struct moves stay.
                if (instruction is { OpCode: OpCode.Move, Operands: [var to, var from] })
                    for (var side = 0; side < 2; side++)
                        if ((side == 0 ? to : from) is FieldReference { Field.FieldType: { } holderType } holder
                            && OperandType(side == 0 ? from : to) is { } valueType
                            && OnlyLeaf(holderType, valueType) is { } leaf)
                        {
                            instruction.SetOperand(side, new FieldReference(leaf, holder.Local, 0) { Parent = holder });
                            changed++;
                            break;
                        }
                // (gap-battlelogic) an element of a one-integer-field struct array moved whole into an integer field or local of the
                // field's width (`m_returnData_ActionSelect->actionParam[0] = m_actionParam[0]`, a fixed ulong buffer element written
                // from a BTL_ACTION_PARAM element: BTL_CLIENT.SubProc_AI_SelectPokemon / selectPokemonUI_Core): the element's field
                if (instruction is { OpCode: OpCode.Move, Operands: [var integerTarget, ArrayAccess { Array.Type: SzArrayTypeAnalysisContext { ElementType: { } elementType } } element] }
                    && Single(elementType) is { } elementField
                    && OperandType(integerTarget) is { } targetType && Integral(targetType) && !targetType.IsEnumType && targetType.FullName != "System.Boolean"
                    && TypeSizes.UnboxedSize(targetType, 8) == TypeSizes.UnboxedSize(elementField.FieldType, 8))
                {
                    var wholeElement = Temp(method, elementType, ref nextIndex);
                    block.Instructions.Insert(n++, new Instruction(nextIndex++, OpCode.Move, wholeElement, element));
                    instruction.SetOperand(1, new FieldReference(elementField, wholeElement, (int)elementField.Offset));
                    changed++;
                    continue;
                }
                // integer reads of the struct local: its field
                if (instruction.OpCode is OpCode.Add or OpCode.Subtract or OpCode.And or OpCode.Or or OpCode.Xor or OpCode.ShiftLeft
                        or OpCode.ShiftRight or OpCode.ShiftRightUnsigned or OpCode.CheckEqual or OpCode.CheckNotEqual)
                    for (var slot = instruction.Destination != null ? 1 : 0; slot < instruction.Operands.Count; slot++)
                        if (instruction.Operands[slot] is LocalVariable { Type: { } readType } read && Single(readType) is { } readField)
                        {
                            var temp = Temp(method, readField.FieldType, ref nextIndex);
                            block.Instructions.Insert(n++, new Instruction(nextIndex++, OpCode.Move, temp, new FieldReference(readField, read, (int)readField.Offset)));
                            instruction.SetOperand(slot, temp);
                            changed++;
                        }
                // (gap-dispatch r11) a small struct held in X registers copied into a 4- or 8-byte integer local (a register merged
                // with an integer: `mov x20, x0` of a returned ValueTuple<PeriodOfDay, float, float> and `mov w20, #1` on another
                // path, then w20 read - SceneConnector.OnUpdate): the integer is the register's low bytes, the struct's leading
                // integral field when it fills exactly those bytes
                if (instruction is { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0, NativeBitCast: 0,
                        Operands: [LocalVariable { Type: { } integerType } integer, LocalVariable { Type: { } structType } whole] }
                    && Integral(integerType) && LeadField(structType, TypeSizes.UnboxedSize(integerType.IsEnumType ? integerType.EnumUnderlyingType ?? integerType : integerType, 8)) is { } lead)
                {
                    instruction.SetOperand(1, new FieldReference(lead, whole, 0));
                    changed++;
                    continue;
                }
                // (2026-12-04 gap-boot) the same as a call argument (the copy folded into the call): a struct local passed for an
                // integral / enum parameter is its leading field when that field is exactly the parameter's width
                if (instruction is { OpCode: OpCode.Call or OpCode.CallVoid } && instruction.Operands.Count > 0 && instruction.Operands[0] is MethodAnalysisContext argumentTarget)
                {
                    var firstArgument = (instruction.OpCode == OpCode.Call ? 2 : 1) + (argumentTarget.IsStatic ? 0 : 1);
                    for (var p = 0; p < argumentTarget.Parameters.Count && firstArgument + p < instruction.Operands.Count; p++)
                        if (argumentTarget.Parameters[p].ParameterType is { } parameterType && Integral(parameterType)
                            && instruction.Operands[firstArgument + p] is LocalVariable { Type: { IsValueType: true, IsEnumType: false } argumentStruct } structArgument
                            && LeadingIntegral(argumentStruct, TypeSizes.UnboxedSize(parameterType.IsEnumType ? parameterType.EnumUnderlyingType ?? parameterType : parameterType, 8)) is { } argumentLead)
                        {
                            instruction.SetOperand(firstArgument + p, new FieldReference(argumentLead, structArgument, 0));
                            changed++;
                        }
                }
                // (2026-12-04 gap-boot) a narrower native read of a larger struct local into an integer local (`ldr w0, [sp, #8]` of
                // the LOCATION_WORK get_Value returned into the frame, passed as set_transitionZoneID's ZoneID - FieldConnector.
                // <PrepareOperation>d__17.MoveNext): the struct's integral field at offset 0 when it is exactly that wide
                if (instruction is { OpCode: OpCode.Move, NativeReadSize: 1 or 2 or 4 or 8, NativeBitCast: 0,
                        Operands: [LocalVariable { Type: { } narrowType }, LocalVariable { Type: { IsValueType: true, IsEnumType: false } wideType } wideLocal] }
                    && Integral(narrowType) && !TypeSizes.IsScalarValueType(wideType) && !wideType.HasAnyGenericParameters()
                    && wideType is not GenericInstanceTypeAnalysisContext && Arm64HfaLayout.Fields(wideType) == null
                    && TypeSizes.UnboxedSize(wideType, 8) > instruction.NativeReadSize
                    && wideType.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0 && f.Offset == 0).ToList() is [var leading]
                    && Integral(leading.FieldType)
                    && TypeSizes.UnboxedSize(leading.FieldType.IsEnumType ? leading.FieldType.EnumUnderlyingType ?? leading.FieldType : leading.FieldType, 8) == instruction.NativeReadSize)
                {
                    instruction.SetOperand(1, new FieldReference(leading, wideLocal, 0));
                    changed++;
                    continue;
                }
                if (instruction.Destination is not LocalVariable { Type: { } type } destination || Single(type) is not { } field) continue;
                var integerDefinition = instruction.OpCode is OpCode.Add or OpCode.Subtract or OpCode.And or OpCode.Or or OpCode.Xor
                        or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned or OpCode.Multiply or OpCode.Not
                    || instruction is { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, Immediate] }
                    || instruction is { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, LocalVariable { Type: { } source }] } && Integral(source);
                if (!integerDefinition) continue;
                var value = Temp(method, field.FieldType, ref nextIndex);
                instruction.SetOperand(0, value);
                block.Instructions.Insert(++n, new Instruction(nextIndex++, OpCode.Move, new FieldReference(field, destination, (int)field.Offset), value));
                changed++;
            }
        return changed;
    }

    private static TypeAnalysisContext? OperandType(IOperand operand) => operand switch
    {
        LocalVariable { Type: { } t } => t,
        FieldReference { Field.FieldType: { } t } => t,
        _ => null
    };

    // the one instance field filling the whole struct (offset 0, its storage = the struct's size), when the value moved is of that
    // field's kind and not the struct itself: the same type for a value field, any reference for a reference field
    private static FieldAnalysisContext? OnlyLeaf(TypeAnalysisContext holder, TypeAnalysisContext value)
    {
        if (holder is not { IsValueType: true, IsEnumType: false } || TypeSizes.IsScalarValueType(holder) || holder.HasAnyGenericParameters()
            || TrivialConstructorRecovery.SameType(holder, value) || holder.FullName == value.FullName) return null;
        FieldAnalysisContext only; long size;
        if (holder is GenericInstanceTypeAnalysisContext)
        {
            if (ClosedGenericValueLayout.LayoutFields(holder, 8) is not { Fields: [var stored] } layout || stored.Offset != 0
                || stored.Size != layout.Size) return null;
            only = stored.Field; size = layout.Size;
        }
        else
        {
            var fields = holder.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0).ToList();
            if (fields is not [var single] || single.Offset != 0) return null;
            only = single; size = TypeSizes.UnboxedSize(holder, 8);
            var leafSize = single.FieldType.IsValueType ? TypeSizes.UnboxedSize(single.FieldType, 8) : 8;
            if (size <= 0 || leafSize != size) return null;
        }
        var leafType = only.FieldType;
        // a BCL struct's private field (DateTime.dateData) differs between runtimes (CoreCLR: _dateData): never name it
        if (leafType.HasAnyGenericParameters()
            || (only.Attributes & System.Reflection.FieldAttributes.FieldAccessMask) != System.Reflection.FieldAttributes.Public
                && (holder is GenericInstanceTypeAnalysisContext g ? g.GenericType : holder).FullName.StartsWith("System.", System.StringComparison.Ordinal))
            return null;
        if (!leafType.IsValueType) return !value.IsValueType && value is not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext) ? only : null;
        if (TrivialConstructorRecovery.SameType(leafType, value) || leafType.FullName == value.FullName) return only;
        // (gap-battlelogic) an integer of the leaf's width and the other signedness (BTL_ACTION_PARAM { long raw } read into / written
        // from a UInt64 bitfield-insert value: `ldr x9, [x8, #0x10]; bfxil x9, x10, #0, #9; str x9, [x8, #0x10]` of
        // m_procActionUIRet.value - BTL_CLIENT.selact_root_sel_main): the same stack type, the leaf
        return Integral(leafType) && Integral(value) && !leafType.IsEnumType && !value.IsEnumType
            && leafType.FullName != "System.Boolean" && value.FullName != "System.Boolean"
            && TypeSizes.UnboxedSize(leafType, 8) is var leafWidth and (4 or 8) && TypeSizes.UnboxedSize(value, 8) == leafWidth ? only : null;
    }

    private static bool Integral(TypeAnalysisContext type)
        => (type.IsEnumType ? type.EnumUnderlyingType?.FullName : type.FullName) is "System.SByte" or "System.Byte" or "System.Int16"
            or "System.UInt16" or "System.Char" or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.Boolean";

    // the one instance field of an integral type that fills the whole (non-generic) struct
    private static FieldAnalysisContext? Single(TypeAnalysisContext type)
    {
        if (type is not { IsValueType: true, IsEnumType: false } || TypeSizes.IsScalarValueType(type) || type.HasAnyGenericParameters()
            || type is GenericInstanceTypeAnalysisContext) return null;
        var fields = type.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0).ToList();
        if (fields is not [var only] || only.Offset != 0 || !Integral(only.FieldType) || only.FieldType.IsEnumType) return null;
        var size = TypeSizes.UnboxedSize(type, 8);
        return size > 0 && size == TypeSizes.UnboxedSize(only.FieldType, 8) ? only : null;
    }

    // (2026-12-04 gap-boot) the integral field at offset 0 of a (non-generic, non-HFA) struct larger than width, exactly width wide
    private static FieldAnalysisContext? LeadingIntegral(TypeAnalysisContext type, long width)
    {
        if (TypeSizes.IsScalarValueType(type) || type.HasAnyGenericParameters() || type is GenericInstanceTypeAnalysisContext
            || Arm64HfaLayout.Fields(type) != null || width is not (1 or 2 or 4 or 8) || TypeSizes.UnboxedSize(type, 8) <= width) return null;
        var atZero = type.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0 && f.Offset == 0).ToList();
        if (atZero is not [var lead] || !Integral(lead.FieldType)) return null;
        var leadType = lead.FieldType.IsEnumType ? lead.FieldType.EnumUnderlyingType ?? lead.FieldType : lead.FieldType;
        return TypeSizes.UnboxedSize(leadType, 8) == width ? lead : null;
    }

    // the field at offset 0 of a register-sized struct (at most 16 bytes, not a floating aggregate), integral or an enum, exactly
    // width bytes wide; generic instances through their closed layout
    private static FieldAnalysisContext? LeadField(TypeAnalysisContext type, long width)
    {
        if (type is not { IsValueType: true, IsEnumType: false } || TypeSizes.IsScalarValueType(type) || width is not (4 or 8)
            || type.HasAnyGenericParameters() || Arm64HfaLayout.Fields(type) != null) return null;
        FieldAnalysisContext? lead = null;
        long leadSize;
        if (type is GenericInstanceTypeAnalysisContext)
        {
            if (ClosedGenericValueLayout.Fields(type, 8) is not { } storage || storage.Sum(f => f.Size) > 16
                || storage.FirstOrDefault(f => f.Offset == 0) is not { } first) return null;
            lead = first.Field;
            leadSize = first.Size;
        }
        else
        {
            var size = TypeSizes.UnboxedSize(type, 8);
            if (size is <= 0 or > 16) return null;
            var atZero = type.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0 && f.Offset == 0).ToList();
            if (atZero is not [var only]) return null;
            lead = only;
            leadSize = TypeSizes.UnboxedSize(only.FieldType.IsEnumType ? only.FieldType.EnumUnderlyingType ?? only.FieldType : only.FieldType, 8);
        }
        return lead != null && Integral(lead.FieldType) && leadSize == width ? lead : null;
    }

    // the non-generic struct's one instance field at offset 0, a float of exactly width bytes
    private static FieldAnalysisContext? LeadFloat(TypeAnalysisContext type, int width)
    {
        if (type.HasAnyGenericParameters() || type is GenericInstanceTypeAnalysisContext) return null;
        var atZero = type.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0 && f.Offset == 0).ToList();
        return atZero is [var only] && only.FieldType.FullName == (width == 4 ? "System.Single" : "System.Double") ? only : null;
    }

    private static LocalVariable Temp(MethodAnalysisContext method, TypeAnalysisContext type, ref int nextIndex)
    {
        var name = "single_field_" + nextIndex;
        var local = new LocalVariable(name, new Register(null, name), type);
        method.Locals.Add(local);
        return local;
    }
}
