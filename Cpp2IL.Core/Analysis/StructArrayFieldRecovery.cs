using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) A field of a struct ARRAY element at a constant element, or a scaled index: [arr + c] or [arr + i*size + c]
// with c - 0x20 = k*size + inner (BTL_SICKCONT[] sickCont: ldr w8, [x8, #0x28] = (uint)sickCont[1].raw). The access becomes
//     ref S e = ref arr[i + k];  e.F                       (exactly the field: load or store)
//     (narrow)((unsigned)e.F >> 8*(inner - F.offset))       (an unsigned load inside an integral field; loads only)
// IL's array access does the bounds check IL2CPP always emits before it.
public static class StructArrayFieldRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var system = method.AppContext.SystemTypes;
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        var count = 0;
        LocalVariable Temp(string stem, TypeAnalysisContext type)
        {
            var name = stem + nextIndex;
            var local = new LocalVariable(name, new Register(null, name), type);
            method.Locals.Add(local);
            return local;
        }
        foreach (var block in graph.Blocks)
        foreach (var access in block.Instructions.ToArray())
        {
            if (access.OpCode != OpCode.Move || access.Operands.Count != 2) continue;
            var slot = access.Operands[0] is MemoryOperand ? 0 : access.Operands[1] is MemoryOperand ? 1 : -1;
            if (slot < 0) continue;
            var width = slot == 0 ? access.NativeWriteSize : access.NativeReadSize;
            if (width is not (1 or 2 or 4 or 8)) continue;
            if (access.Operands[slot] is not MemoryOperand { Base: LocalVariable { Type: SzArrayTypeAnalysisContext arrayType } array } memory) continue;
            var element = arrayType.ElementType;
            if (!element.IsValueType || element.IsEnumType || TypeSizes.IsScalarValueType(element)
                || element.HasAnyGenericParameters() || element is GenericInstanceTypeAnalysisContext) continue;
            var size = TypeSizes.UnboxedSize(element, 8);
            if (size <= 0 || memory.Addend < 0x20) continue;
            LocalVariable? index = null;
            if (memory.Index != null)
            {
                if (memory.Index is not LocalVariable { Type.FullName: "System.Int32" or "System.Int64" or "System.UInt32" or "System.UInt64" } scaled
                    || memory.Scale != size) continue;
                index = scaled;
            }
            var rel = memory.Addend - 0x20;
            var k = rel / size; var inner = rel % size;
            // the one instance field containing [inner, inner + width)
            var containers = element.Fields.Where(f => !f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0 && f.Offset >= 0)
                .Select(f => (Field: f, Size: f.FieldType.IsValueType ? TypeSizes.UnboxedSize(f.FieldType.IsEnumType ? f.FieldType.EnumUnderlyingType! : f.FieldType, 8) : 8))
                .Where(f => f.Size > 0 && f.Field.Offset < inner + width && inner < f.Field.Offset + f.Size).ToList();
            if (containers is not [var (field, fieldSize)] || inner < field.Offset || inner + width > field.Offset + fieldSize) continue;
            var fieldType = field.FieldType.IsEnumType ? field.FieldType.EnumUnderlyingType! : field.FieldType;
            var exact = inner == field.Offset && width == fieldSize;
            if (!exact)
            {
                // a narrower unsigned LOAD of an integral field (little-endian bytes)
                if (slot != 1 || !TypeSizes.IsScalarValueType(fieldType) || fieldType.FullName is "System.Single" or "System.Double"
                    || !UnsignedLoad(method.AppContext, access.NativeAddress)
                    || access.Operands[0] is not LocalVariable { } narrowTarget
                    || narrowTarget.Type != null && narrowTarget.Type.FullName is not ("System.Byte" or "System.UInt16" or "System.UInt32"
                        or "System.Int32" or "System.Int64" or "System.UInt64" or "System.SByte" or "System.Int16" or "System.Boolean")) continue;
            }
            else if (!TypeSizes.IsScalarValueType(fieldType) && field.FieldType.IsValueType) continue;
            var prefix = new List<Instruction>();
            // the element index: i + k, as Int32
            IOperand final = new Immediate(k);
            if (index != null)
            {
                IOperand i32 = index;
                if (index.Type!.FullName != "System.Int32")
                {
                    var narrow = Temp("structArrayIndex", system.SystemInt32Type);
                    prefix.Add(new Instruction(nextIndex++, OpCode.NumericConvert, narrow, system.SystemInt32Type, index.Type, index));
                    i32 = narrow;
                }
                if (k != 0)
                {
                    var plus = Temp("structArrayIndex", system.SystemInt32Type);
                    prefix.Add(new Instruction(nextIndex++, OpCode.Add, plus, i32, new Immediate(k)));
                    i32 = plus;
                }
                final = i32;
            }
            var elementRef = Temp("structArrayElement", new ByRefTypeAnalysisContext(element));
            prefix.Add(new Instruction(nextIndex++, OpCode.Move, elementRef, new AddressOf(new ArrayAccess(array, final))));
            var fieldRef = new FieldReference(field, elementRef, field.Offset);
            if (exact)
            {
                access.SetOperand(slot, fieldRef);
                if (slot == 0) access.NativeWriteSize = 0; else access.NativeReadSize = 0;
            }
            else
            {
                TypeAnalysisContext? unsignedType = fieldSize switch { 2 => system.SystemUInt16Type, 4 => system.SystemUInt32Type, 8 => system.SystemUInt64Type, _ => null };
                TypeAnalysisContext narrowType = width switch { 1 => system.SystemByteType, 2 => system.SystemUInt16Type, _ => system.SystemUInt32Type };
                if (unsignedType == null) continue;
                var whole = Temp("structArrayWhole", fieldType);
                prefix.Add(new Instruction(nextIndex++, OpCode.Move, whole, fieldRef));
                var bits = Temp("structArrayBits", unsignedType);
                prefix.Add(new Instruction(nextIndex++, OpCode.NumericConvert, bits, unsignedType, fieldType, whole));
                IOperand shifted = bits;
                if (inner > field.Offset)
                {
                    var s = Temp("structArrayShifted", unsignedType);
                    prefix.Add(new Instruction(nextIndex++, OpCode.ShiftRightUnsigned, s, bits, new Immediate((inner - field.Offset) * 8)));
                    shifted = s;
                }
                var part = Temp("structArrayPart", narrowType);
                prefix.Add(new Instruction(nextIndex++, OpCode.NumericConvert, part, narrowType, unsignedType, shifted));
                var destination = (LocalVariable)access.Operands[0];
                var target = destination.Type ?? system.SystemUInt32Type;
                destination.Type ??= target;
                access.OpCode = OpCode.NumericConvert;
                access.SetOperands(destination, target, narrowType, part);
                access.NativeReadSize = 0;
            }
            block.Instructions.InsertRange(block.Instructions.IndexOf(access), prefix);
            foreach (var branch in graph.Instructions)
            for (var s = 0; s < branch.Operands.Count; s++)
                if (ReferenceEquals(branch.Operands[s], access)) branch.SetOperand(s, prefix[0]);
            count++;
        }
        if (count > 0) DeadCodeEliminator.Run(method);
        return count;
    }

    private static bool UnsignedLoad(ApplicationAnalysisContext app, ulong address)
    {
        if (address == 0 || address % 4 != 0) return false;
        byte[]? word;
        if (app.Binary is LibCpp2IL.NintendoSwitch.NsoFile nso) word = nso.ReadOnlyMappedData(address, 4);
        else if (app.Binary.TryMapVirtualAddressToRaw(address, out var raw) && raw >= 0 && raw <= app.Binary.RawLength - 4)
            word = app.Binary.GetRawBinaryContent().Slice((int)raw, 4).ToArray();
        else word = null;
        if (word == null) return false;
        var w = BitConverter.ToUInt32(word, 0);
        // LDR (unsigned immediate / register / unscaled) integer, opc = 01: a zero-extending load
        return ((w >> 27) & 7) == 7 && ((w >> 26) & 1) == 0 && ((w >> 22) & 3) == 1;
    }
}
