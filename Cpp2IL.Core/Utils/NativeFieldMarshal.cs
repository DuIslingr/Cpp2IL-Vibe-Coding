using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Utils;

/// <summary>
/// (BDSP fork, gap-classmeta 2026-12-03) The [MarshalAs] of a field (its FieldMarshal row), which IL2CPP compiles away: the generated
/// assembly kept the HasFieldMarshal flag but no descriptor, so Marshal.SizeOf(typeof(PlayerWork.SaveData)) threw "cannot be
/// marshaled as an unmanaged structure" on a CoreCLR/Mono player. Recovered from what the dump has, refused (no descriptor) otherwise:
/// <list type="bullet">
/// <item>global-metadata's Il2CppFieldMarshaledSize rows: the native size IL2CPP marshals a field with - a string's ByValTStr
/// SizeConst (characters), a bool's 1 (U1) or 4 (Bool), a scalar's own size;</item>
/// <item>an array's ByValArray SizeConst, which no table has: the type's pinvoke marshal-to-native function (CodeRegistration
/// .interopData) checks `if (SizeConst > array->max_length) throw` before copying - a load of the array field from the managed
/// struct (x0 or a copy of it), a load of its max_length (+0x18), a compare with a constant and a b.lo/b.hs; read by a small
/// forward dataflow over the function's ARM64 code (facts meet by equality at joins, so a value is used only when every path
/// agrees); one field with two different constants is refused. Element type bool marshals as Bool (IL2CPP's 4-byte default).</item>
/// </list>
/// </summary>
public static class NativeFieldMarshal
{
    private sealed class State
    {
        public readonly Dictionary<int, (int Type, int Size)> Sizes = new();
        public readonly Dictionary<int, ulong> ToNative = new();
        public readonly ConcurrentDictionary<int, Dictionary<long, int>> SizeConsts = new();
    }

    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, State> States = new();

    private static State Get(ApplicationAnalysisContext app) => States.GetValue(app, Build);

    private static State Build(ApplicationAnalysisContext app)
    {
        var state = new State();
        try
        {
            foreach (var (field, type, size) in app.Metadata.ReadFieldMarshaledSizes())
                state.Sizes[field] = (type, size);
        }
        catch (Exception) { state.Sizes.Clear(); }
        try
        {
            var registration = app.Binary.CodeRegistration;
            if (registration != null && registration.interopData != 0 && registration.interopDataCount is > 0 and < 100000 && !app.Binary.is32Bit)
            {
                const int width = 7;    // delegatePInvokeWrapper, marshalToNative, marshalFromNative, marshalCleanup, createCCW, guid, type
                var words = app.Binary.ReadNUintArrayAtVirtualAddress(registration.interopData, (long)registration.interopDataCount * width);
                for (var i = 0; i < (int)registration.interopDataCount; i++)
                {
                    var toNative = words[i * width + 1];
                    var typePointer = words[i * width + 6];
                    if (toNative == 0 || typePointer == 0) continue;
                    var type = app.Binary.ReadReadableAtVirtualAddress<Il2CppType>(typePointer);
                    if (type.Type != Il2CppTypeEnum.IL2CPP_TYPE_VALUETYPE) continue;
                    state.ToNative[(int)type.Datapoint] = toNative;
                }
            }
        }
        catch (Exception) { state.ToNative.Clear(); }
        return state;
    }

    public static MarshalDescriptor? Descriptor(FieldAnalysisContext field)
    {
        if (field.BackingData is not { } backing || (field.Attributes & FieldAttributes.HasFieldMarshal) == 0 || field.IsStatic) return null;
        var app = field.AppContext;
        var state = Get(app);
        var type = backing.Field.RawFieldType;
        if (type == null) return null;
        int? size = state.Sizes.TryGetValue(backing.Field.FieldIndex.Value, out var row) ? row.Size : null;
        switch (type.Type)
        {
            case Il2CppTypeEnum.IL2CPP_TYPE_BOOLEAN:
                return size switch { 1 => new SimpleMarshalDescriptor(NativeType.U1), 4 => new SimpleMarshalDescriptor(NativeType.Boolean), _ => null };
            case Il2CppTypeEnum.IL2CPP_TYPE_STRING:
                return size is > 0 ? new FixedSysStringMarshalDescriptor(size.Value) : null;
            case Il2CppTypeEnum.IL2CPP_TYPE_I1: return size == 1 ? new SimpleMarshalDescriptor(NativeType.I1) : null;
            case Il2CppTypeEnum.IL2CPP_TYPE_U1: return size == 1 ? new SimpleMarshalDescriptor(NativeType.U1) : null;
            case Il2CppTypeEnum.IL2CPP_TYPE_I2: return size == 2 ? new SimpleMarshalDescriptor(NativeType.I2) : null;
            case Il2CppTypeEnum.IL2CPP_TYPE_U2: return size == 2 ? new SimpleMarshalDescriptor(NativeType.U2) : null;
            case Il2CppTypeEnum.IL2CPP_TYPE_CHAR: return size == 2 ? new SimpleMarshalDescriptor(NativeType.U2) : size == 1 ? new SimpleMarshalDescriptor(NativeType.U1) : null;
            case Il2CppTypeEnum.IL2CPP_TYPE_I4: return size == 4 ? new SimpleMarshalDescriptor(NativeType.I4) : null;
            case Il2CppTypeEnum.IL2CPP_TYPE_U4: return size == 4 ? new SimpleMarshalDescriptor(NativeType.U4) : null;
            case Il2CppTypeEnum.IL2CPP_TYPE_I8: return size == 8 ? new SimpleMarshalDescriptor(NativeType.I8) : null;
            case Il2CppTypeEnum.IL2CPP_TYPE_U8: return size == 8 ? new SimpleMarshalDescriptor(NativeType.U8) : null;
            case Il2CppTypeEnum.IL2CPP_TYPE_R4: return size == 4 ? new SimpleMarshalDescriptor(NativeType.R4) : null;
            case Il2CppTypeEnum.IL2CPP_TYPE_R8: return size == 8 ? new SimpleMarshalDescriptor(NativeType.R8) : null;
            case Il2CppTypeEnum.IL2CPP_TYPE_SZARRAY:
            {
                if (field.DeclaringType.Definition is not { } owner || !owner.IsValueType) return null;
                if (!state.ToNative.TryGetValue(owner.TypeIndex.Value, out var function)) return null;
                var constants = state.SizeConsts.GetOrAdd(owner.TypeIndex.Value, _ => ArrayLengthChecks(app, function));
                if (!constants.TryGetValue(field.Offset, out var count) || count <= 0) return null;
                var element = app.Binary.ReadReadableAtVirtualAddress<Il2CppType>(type.Data.Type);
                return element.Type == Il2CppTypeEnum.IL2CPP_TYPE_BOOLEAN
                    ? new FixedArrayMarshalDescriptor(count, NativeType.Boolean)
                    : new FixedArrayMarshalDescriptor(count);
            }
            default:
                return null;
        }
    }

    // CPP2IL_MARSHAL_DUMP=<file>: one line per HasFieldMarshal field (type, field, offset, descriptor or "none")
    private static readonly string? DumpPath = Environment.GetEnvironmentVariable("CPP2IL_MARSHAL_DUMP");
    private static readonly object DumpLock = new();

    public static void Trace(FieldAnalysisContext field, MarshalDescriptor? descriptor)
    {
        if (string.IsNullOrEmpty(DumpPath)) return;
        var text = descriptor switch
        {
            null => "none",
            FixedArrayMarshalDescriptor array => $"ByValArray {array.Size} {array.ArrayElementType}",
            FixedSysStringMarshalDescriptor text1 => $"ByValTStr {text1.Size}",
            SimpleMarshalDescriptor simple => simple.NativeType.ToString(),
            _ => descriptor.ToString()
        };
        lock (DumpLock)
            System.IO.File.AppendAllText(DumpPath, $"{field.DeclaringType.FullName}\t{field.Name}\t{field.Offset}\t{field.FieldType.FullName}\t{text}\n");
    }

    private enum Kind : byte { None, Source, Field, Length, Constant }

    private readonly record struct Fact(Kind Kind, long Value);

    // the SizeConst per managed field offset (-1: two different constants), from the marshal-to-native function's length checks
    private static Dictionary<long, int> ArrayLengthChecks(ApplicationAnalysisContext app, ulong function)
    {
        var result = new Dictionary<long, int>();
        try
        {
            var binary = app.Binary;
            var limit = function + 0x10000;
            uint Word(ulong address)
            {
                var raw = binary.MapVirtualAddressToRaw(address);
                return BitConverter.ToUInt32(binary.GetRawBinaryContent().Slice((int)raw, 4));
            }
            var states = new Dictionary<ulong, Fact[]>();
            var work = new Stack<ulong>();
            var entry = new Fact[32];
            entry[0] = new Fact(Kind.Source, 0);
            states[function] = entry;
            work.Push(function);
            var steps = 0;
            while (work.Count > 0 && steps++ < 400000)
            {
                var pc = work.Pop();
                var facts = (Fact[])states[pc].Clone();
                var successors = Transfer(Word(pc), pc, facts);
                foreach (var next in successors)
                {
                    if (next < function || next >= limit) continue;
                    if (!states.TryGetValue(next, out var known)) { states[next] = (Fact[])facts.Clone(); work.Push(next); continue; }
                    var changed = false;
                    for (var r = 0; r < 32; r++)
                        if (known[r] != facts[r] && known[r].Kind != Kind.None) { known[r] = default; changed = true; }
                    if (changed) work.Push(next);
                }
            }
            if (work.Count > 0) return result;   // did not settle: nothing proven
            foreach (var (pc, facts) in states)
            {
                var word = Word(pc);
                long? value = null; var register = -1;
                if ((word & 0x7F80001F) == 0x7100001F)   // cmp Rn, #imm{, lsl #12}
                {
                    register = (int)(word >> 5) & 31;
                    value = ((word >> 10) & 0xFFF) << (((word >> 22) & 1) == 1 ? 12 : 0);
                }
                else if ((word & 0x7F20001F) == 0x6B00001F && ((word >> 10) & 0x3F) == 0)   // cmp Rn, Rm
                {
                    register = (int)(word >> 5) & 31;
                    var m = (int)(word >> 16) & 31;
                    if (m < 31 && facts[m].Kind == Kind.Constant) value = facts[m].Value;
                }
                if (value == null || register is < 0 or >= 31 || facts[register].Kind != Kind.Length) continue;
                if (!states.ContainsKey(pc + 4)) continue;
                var branch = Word(pc + 4);
                if ((branch & 0xFF000010) != 0x54000000 || (branch & 0xF) is not (0x3 or 0x2)) continue;   // b.lo / b.hs
                var offset = facts[register].Value;
                var count = value.Value is > 0 and < int.MaxValue ? (int)value.Value : -1;
                result[offset] = result.TryGetValue(offset, out var seen) && seen != count ? -1 : count;
            }
        }
        catch (Exception)
        {
            result.Clear();
        }
        return result;
    }

    private static long Extend(long value, int bits) => value << (64 - bits) >> (64 - bits);

    // facts after one instruction; returns its successors (empty: return / unknown jump / trap)
    private static ulong[] Transfer(uint w, ulong pc, Fact[] f)
    {
        void Kill(int r) { if (r < 31) f[r] = default; }
        void KillCallerSaved() { for (var r = 0; r <= 18; r++) f[r] = default; f[30] = default; }
        var next = pc + 4;
        if (w == 0xD65F03C0 || (w & 0xFFFFFC1F) == 0xD61F0000 || (w & 0xFFFF0000) == 0 || (w & 0xFFE0001F) == 0xD4200000) return [];
        if ((w & 0xFC000000) == 0x14000000) return [(ulong)((long)pc + Extend(w & 0x3FFFFFF, 26) * 4)];   // b
        if ((w & 0xFC000000) == 0x94000000 || (w & 0xFFFFFC1F) == 0xD63F0000) { KillCallerSaved(); return [next]; }   // bl / blr
        if ((w & 0xFF000010) == 0x54000000) return [next, (ulong)((long)pc + Extend((w >> 5) & 0x7FFFF, 19) * 4)];   // b.cond
        if ((w & 0x7E000000) == 0x34000000) return [next, (ulong)((long)pc + Extend((w >> 5) & 0x7FFFF, 19) * 4)];   // cbz / cbnz
        if ((w & 0x7E000000) == 0x36000000) return [next, (ulong)((long)pc + Extend((w >> 5) & 0x3FFF, 14) * 4)];   // tbz / tbnz
        var d = (int)(w & 31); var n = (int)(w >> 5) & 31;
        if ((w & 0xFFE0FFE0) == 0xAA0003E0)   // mov Xd, Xm
        {
            var m = (int)(w >> 16) & 31;
            var copy = m < 31 && f[m].Kind is Kind.Source or Kind.Constant ? f[m] : default;
            Kill(d); if (d < 31) f[d] = copy;
            return [next];
        }
        if ((w & 0xFFE0FFE0) == 0x2A0003E0)   // mov Wd, Wm
        {
            var m = (int)(w >> 16) & 31;
            var copy = m < 31 && f[m].Kind == Kind.Constant ? new Fact(Kind.Constant, f[m].Value & 0xFFFFFFFF) : default;
            Kill(d); if (d < 31) f[d] = copy;
            return [next];
        }
        if ((w & 0xFF800000) == 0x91000000)   // add Xd, Xn, #imm{, lsl #12}
        {
            var imm = (long)((w >> 10) & 0xFFF) << (((w >> 22) & 1) == 1 ? 12 : 0);
            var value = n < 31 && f[n].Kind == Kind.Source ? new Fact(Kind.Source, f[n].Value + imm) : default;
            Kill(d); if (d < 31) f[d] = value;
            return [next];
        }
        if ((w & 0x7F800000) == 0x52800000 || (w & 0x7F800000) == 0x12800000)   // movz / movn
        {
            var shift = (int)((w >> 21) & 3) * 16;
            var value = (long)((w >> 5) & 0xFFFF) << shift;
            if ((w & 0x7F800000) == 0x12800000) value = ~value;
            if ((w >> 31) == 0) value &= 0xFFFFFFFF;
            Kill(d); if (d < 31) f[d] = new Fact(Kind.Constant, value);
            return [next];
        }
        if ((w & 0x7F800000) == 0x72800000)   // movk
        {
            var shift = (int)((w >> 21) & 3) * 16;
            var value = d < 31 && f[d].Kind == Kind.Constant
                ? new Fact(Kind.Constant, (f[d].Value & ~(0xFFFFL << shift)) | ((long)((w >> 5) & 0xFFFF) << shift)) : default;
            Kill(d); if (d < 31) f[d] = value;
            return [next];
        }
        // ldr Xt / Wt, [Xn, #imm] (unsigned offset), ldur, pre/post-indexed
        long? offset = null; var writeback = false; var post = false;
        if ((w & 0xFFC00000) == 0xF9400000) offset = ((w >> 10) & 0xFFF) * 8;
        else if ((w & 0xFFC00000) == 0xB9400000) offset = ((w >> 10) & 0xFFF) * 4;
        else if ((w & 0xBFE00000) == 0xB8400000 && ((w >> 10) & 3) != 2)
        {
            offset = Extend((w >> 12) & 0x1FF, 9);
            var mode = (w >> 10) & 3;
            writeback = mode is 1 or 3; post = mode == 1;
        }
        if (offset != null)
        {
            var wide = (w >> 30) == 3;
            var basis = n < 31 ? f[n] : default;
            Fact loaded = default;
            if (wide && basis.Kind == Kind.Source) loaded = new Fact(Kind.Field, basis.Value + (post ? 0 : offset.Value));
            else if (basis.Kind == Kind.Field && !writeback && offset == 0x18) loaded = new Fact(Kind.Length, basis.Value);
            Kill(d); if (d < 31) f[d] = loaded;
            if (writeback && n != d && n < 31) f[n] = basis.Kind == Kind.Source ? new Fact(Kind.Source, basis.Value + offset.Value) : default;
            return [next];
        }
        if ((w & 0x7F80001F) == 0x7100001F || (w & 0x7F20001F) == 0x6B00001F) return [next];   // cmp: no register written
        // anything else: whatever it may write is no longer known
        if ((w & 0x3B200000) == 0x38000000)   // load/store register (immediate / unscaled / pre / post)
        {
            Kill(d);
            if (((w >> 10) & 3) is 1 or 3) Kill(n);
        }
        else if ((w & 0x38000000) == 0x28000000)   // load/store pair
        {
            Kill(d); Kill((int)(w >> 10) & 31);
            if (((w >> 23) & 3) is 1 or 3) Kill(n);
        }
        else Kill(d);
        return [next];
    }
}
