using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork, fix pass 2026-12-02) An access NARROWER than the integer field it starts at touches only the field's low bytes
// (little-endian), but once the memory operand resolved to the field the width was lost:
// - LOAD: BTL_SICKCONT.get_causePokeID is `ldrb w8, [x0]; lsr w0, w8, #3` over `long raw` = (byte)raw >> 3 (5 bits); it became
//   (uint)raw >> 3 - 29 bits, turn count and parameter included - and every battle section passing SICKCONT.GetCausePokeID to
//   POKECON.GetPokeParam threw IndexOutOfRangeException (bind damage, poison/burn faint memories). The load goes into a temp of
//   the field's storage type; the destination takes (narrow)temp, zero- or sign-extended as the instruction says (LDRB/LDRH/
//   LDR W vs LDRSB/LDRSH/LDRSW).
// - STORE: PosEffect.EffectParam.set_DelayAttack_wazaNo is `strh w1, [x0]` into `int raw`, CoreDataBlockA.set_camp_friendship
//   `strb w1, [x0, #0x40]` into `uint _bitsC`: a whole stfld zeroed the other bytes. The store becomes the read-modify-write
//   field = (field & ~mask) | ((narrow)value).
// A narrower access of a scalar field that is not an integer (float, reference) has no such reading: the method is refused.
// Struct-typed fields are left to the struct passes (NativeAggregateFieldAccessorRecovery / NestedFieldAccess), generic
// parameters to their instantiation.
public static class NarrowFieldLoadRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var system = method.AppContext.SystemTypes;
        var log = Environment.GetEnvironmentVariable("CPP2IL_LOG_NARROW_FIELD_LOADS") != null;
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
            if (access is not { OpCode: OpCode.Move, Operands: [var target, var source] }) continue;
            var isLoad = access.NativeReadSize is 1 or 2 or 4 && source is FieldReference && access.NativeAddress > 0;
            var isStore = access.NativeWriteSize is 1 or 2 or 4 && target is FieldReference;
            if (!isLoad && !isStore) continue;
            var field = (FieldReference)(isLoad ? source : target);
            var width = isLoad ? access.NativeReadSize : access.NativeWriteSize;
            var declared = field.Field.FieldType;
            if (declared is GenericParameterTypeAnalysisContext || declared.HasAnyGenericParameters()) continue;
            var storage = declared.IsEnumType ? declared.EnumUnderlyingType : declared;
            if (storage == null) continue;
            var size = !declared.IsValueType ? 8 : TypeSizes.UnboxedSize(storage, 8);
            if (size <= width) continue;
            if (declared.IsValueType && !TypeSizes.IsScalarValueType(storage)) continue;
            TypeAnalysisContext? unsignedStorage = storage.FullName switch
            {
                "System.Int16" or "System.UInt16" or "System.Char" => system.SystemUInt16Type,
                "System.Int32" or "System.UInt32" => system.SystemUInt32Type,
                "System.Int64" or "System.UInt64" => system.SystemUInt64Type,
                _ => null,
            };
            var extension = isLoad ? Extension(method.AppContext, access.NativeAddress, width) : Extend.Zero;
            TypeAnalysisContext? narrowType = (width, extension) switch
            {
                (1, Extend.Zero) => system.SystemByteType,
                (2, Extend.Zero) => system.SystemUInt16Type,
                (4, Extend.Zero) => system.SystemUInt32Type,
                (1, Extend.Sign) => system.SystemSByteType,
                (2, Extend.Sign) => system.SystemInt16Type,
                (4, Extend.Sign) => system.SystemInt32Type,
                _ => null,
            };
            var other = isLoad ? target : source;
            var otherType = other switch { LocalVariable { Type: { } t } => t, Immediate => storage, _ => null };
            // (gap-memory r18) a load into a still untyped register defined by this load alone takes the narrow value's own type
            // (AssetManager.ProcessRequestItem: `ldr w24, [x8, #0x50]` of AssetBundleRecord.size (long) as BeginWrite's int count:
            // the W load is the low 4 bytes zero-extended, (uint)size)
            if (isLoad && otherType == null && narrowType != null && other is LocalVariable { Type: null } untypedTarget
                && graph.Instructions.Count(i => ReferenceEquals(i.Destination, untypedTarget)) == 1)
            {
                untypedTarget.Type = narrowType;
                otherType = narrowType;
            }
            var fixable = unsignedStorage != null && narrowType != null && otherType != null
                && (isLoad ? other is LocalVariable : other is LocalVariable or Immediate);
            if (log)
                Console.Error.WriteLine($"NARROW_FIELD_{(isLoad ? "LOAD" : "STORE")} {(fixable ? "fixed" : "refused")} {access.NativeAddress:X} "
                    + $"{width}/{size} {extension} {storage.FullName} {field.Field.DeclaringType?.FullName}.{field.Field.Name} in {method.FullName}");
            if (!fixable)
                throw new DecompilerException($"Partial field {(isLoad ? "load" : "store")}: {width} of {size} bytes of {field.Field.Name}");
            var index = block.Instructions.IndexOf(access);
            if (isLoad)
            {
                var destination = (LocalVariable)target;
                var whole = Temp("narrowFieldWhole", storage);
                access.SetOperand(0, whole);
                access.NativeReadSize = 0;
                var part = Temp("narrowFieldPart", narrowType!);
                block.Instructions.InsertRange(index + 1, new[]
                {
                    new Instruction(nextIndex++, OpCode.NumericConvert, part, narrowType!, storage, whole),
                    new Instruction(nextIndex++, OpCode.NumericConvert, destination, otherType!, narrowType!, part),
                });
            }
            else
            {
                // field = (field & ~mask) | (storage)(narrow)value; the receiver is a local, read twice
                var mask = (1UL << (8 * width)) - 1;
                var kept = unchecked((long)(~mask & (size == 8 ? ulong.MaxValue : (1UL << (8 * (int)size)) - 1)));
                var prefix = new List<Instruction>();
                var old = Temp("narrowStoreOld", storage);
                prefix.Add(new Instruction(nextIndex++, OpCode.Move, old, new FieldReference(field.Field, field.Local, field.Offset) { Parent = field.Parent }));
                var oldBits = Temp("narrowStoreOldBits", unsignedStorage!);
                prefix.Add(new Instruction(nextIndex++, OpCode.NumericConvert, oldBits, unsignedStorage!, storage, old));
                var keptBits = Temp("narrowStoreKept", unsignedStorage!);
                prefix.Add(new Instruction(nextIndex++, OpCode.And, keptBits, oldBits, new Immediate(kept)));
                IOperand inserted;
                if (source is Immediate constant)
                    inserted = new Immediate(unchecked((long)((ulong)constant.Value & mask)));
                else
                {
                    var part = Temp("narrowStorePart", narrowType!);
                    prefix.Add(new Instruction(nextIndex++, OpCode.NumericConvert, part, narrowType!, otherType!, source));
                    var wide = Temp("narrowStoreWide", unsignedStorage!);
                    prefix.Add(new Instruction(nextIndex++, OpCode.NumericConvert, wide, unsignedStorage!, narrowType!, part));
                    inserted = wide;
                }
                var mergedBits = Temp("narrowStoreMerged", unsignedStorage!);
                prefix.Add(new Instruction(nextIndex++, OpCode.Or, mergedBits, keptBits, inserted));
                var merged = Temp("narrowStoreValue", storage);
                prefix.Add(new Instruction(nextIndex++, OpCode.NumericConvert, merged, storage, unsignedStorage!, mergedBits));
                block.Instructions.InsertRange(index, prefix);
                access.SetOperand(1, merged);
                access.NativeWriteSize = 0;
            }
            count++;
        }
        return count;
    }

    private enum Extend { Unknown, Zero, Sign }

    // A64 load/store register (unsigned offset / unscaled / pre/post / register offset): bits 29-27 = 111, bit 26 (V) = 0,
    // size = bits 31-30, opc = bits 23-22: 01 = zero-extending load, 10/11 = sign-extending (LDRSW: size 10, opc 10).
    private static Extend Extension(ApplicationAnalysisContext app, ulong address, int width)
    {
        if (address == 0 || address % 4 != 0) return Extend.Unknown;
        byte[]? word;
        if (app.Binary is LibCpp2IL.NintendoSwitch.NsoFile nso) word = nso.ReadOnlyMappedData(address, 4);
        else if (app.Binary.TryMapVirtualAddressToRaw(address, out var raw) && raw >= 0 && raw <= app.Binary.RawLength - 4)
            word = app.Binary.GetRawBinaryContent().Slice((int)raw, 4).ToArray();
        else word = null;
        if (word == null) return Extend.Unknown;
        var w = BitConverter.ToUInt32(word, 0);
        if (((w >> 27) & 7) != 7 || ((w >> 26) & 1) != 0) return Extend.Unknown;
        if ((1 << (int)(w >> 30)) != width) return Extend.Unknown;
        return ((w >> 22) & 3) switch { 1 => Extend.Zero, 2 or 3 => Extend.Sign, _ => Extend.Unknown };
    }
}
