using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Analysis;

// (gap-battleui r4) A method returning a 9..16-byte struct that is no HFA returns it in X0:X1 (AAPCS64), often built from
// registers: DofParam.Factory(EffDepthOfFieldSet) is `ldp w1, w8, [x0, #0x34]; mov w0, #1; bfi x0, x8, #32, #32; ret` =
// { depthOfFieldEnable = true, focusDistance = other.focusDistance, fStop = other.fNum, focusRegionScale = 0 }. Lifted as
// `Return X0` it returned 8 bytes typed as an integer, X1 dropped as dead. Before SSA (Prepare) every `Return X0` of such a
// method keeps both registers: `r = default(T); [r] = X0; [r + 8] = X1; Return r`. After typing (Resolve) each half's value
// is taken apart byte by byte through its definitions (constants, zero-extending loads, 32-bit values, shifts by whole bytes,
// byte masks, or of disjoint bytes, conversions) and every scalar leaf of T in that half must be exactly one value of the
// leaf's type (or constant bytes): then the leaves are stored and the raw halves go. Anything else restores `Return X0`.
public static class PairRegisterReturnRecovery
{
    private const string Prefix = "pair_return_";

    // the returned struct and its size, when it travels in X0:X1
    private static long? PairSize(MethodAnalysisContext method)
    {
        var type = method.ReturnType;
        if (method.IsVoid || type is not { IsValueType: true } || type.IsEnumType || TypeSizes.IsScalarValueType(type)
            || type.HasAnyGenericParameters() || Arm64HfaLayout.Fields(type) != null
            || method.AppContext.InstructionSet.CallingConventionResolver is not Arm64CallingConventionResolver resolver
            || resolver.ReturnsViaHiddenBuffer(method)) return null;
        var size = type is GenericInstanceTypeAnalysisContext ? ClosedGenericValueLayout.LayoutFields(type, 8)?.Size ?? 0 : TypeSizes.UnboxedSize(type, 8);
        return size is >= 9 and <= 16 ? size : null;
    }

    public static int Prepare(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8 || PairSize(method) == null) return 0;
        var serial = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        var count = 0;
        foreach (var block in graph.Blocks)
            for (var k = 0; k < block.Instructions.Count; k++)
            {
                if (block.Instructions[k] is not { OpCode: OpCode.Return, Operands: [Register { Name: "X0" }] } ret) continue;
                // only registers BUILT here: when both halves are last written by loads (a struct field / element returned:
                // AggregateMemoryReturnRecovery's) or by a call (a pair passed on), or either is not found, the return stays
                var x0 = LastWrite(block, k, "X0", true);
                var x1 = LastWrite(block, k, "X1", true);
                if (x0 == null || x1 == null || x0.IsCall || x1.IsCall || x0.OpCode == OpCode.IndirectCall || x1.OpCode == OpCode.IndirectCall
                    || IsLoad(x0) && IsLoad(x1)) continue;
                var result = new Register(null, Prefix + serial);
                block.Instructions.InsertRange(k,
                [
                    new Instruction(serial++, OpCode.Move, result, new DefaultStructValue(method.ReturnType)) { NativeAddress = ret.NativeAddress },
                    new Instruction(serial++, OpCode.Move, new MemoryOperand(result), new Register(null, "X0")) { NativeAddress = ret.NativeAddress, NativeWriteSize = 8 },
                    new Instruction(serial++, OpCode.Move, new MemoryOperand(result, addend: 8), new Register(null, "X1")) { NativeAddress = ret.NativeAddress, NativeWriteSize = 8 },
                ]);
                k += 3;
                ret.SetOperands(result);
                count++;
            }
        return count;
    }

    private static bool IsLoad(Instruction write) => write is { OpCode: OpCode.Move, Operands: [_, MemoryOperand] };

    // the last instruction writing `name` before position `at` of `block`, back through single-predecessor blocks
    // (through register copies when followCopies: `ldr x8, [x0, #0x240]; ldr x1, [x0, #0x248]; mov x0, x8` is two loads)
    private static Instruction? LastWrite(Cpp2IL.Core.Graphs.Block block, int at, string name, bool followCopies = false)
    {
        for (var depth = 0; depth < 64; depth++)
        {
            for (var k = at - 1; k >= 0; k--)
            {
                var instruction = block.Instructions[k];
                if (instruction.Destination is Register written && written.Name == name)
                {
                    if (followCopies && instruction is { OpCode: OpCode.Move, Operands: [_, Register copied] } && copied.Name != name)
                    { name = copied.Name; continue; }
                    return instruction;
                }
                if (instruction.IsCall || instruction.OpCode == OpCode.IndirectCall) return instruction;   // a call clobbers X0 / X1
            }
            if (block.Predecessors is not [var single]) return null;
            block = single;
            at = block.Instructions.Count;
        }
        return null;
    }

    public static int Resolve(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || PairSize(method) is not { } size) return 0;
        var lanes = new ByteLanes(method);
        var count = 0;
        var retype = new List<(LocalVariable Local, List<Instruction> Stores)>();
        foreach (var block in graph.Blocks)
            for (var k = 0; k < block.Instructions.Count; k++)
            {
                if (block.Instructions[k] is not { OpCode: OpCode.Return, Operands: [LocalVariable result] } ret
                    || !result.Register.Name.StartsWith(Prefix, StringComparison.Ordinal)) continue;
                // the three prepared instructions right before the return, in this block
                var low = block.Instructions.Take(k).LastOrDefault(i => i is { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable b, Addend: 0 }, _] } && ReferenceEquals(b, result));
                var high = block.Instructions.Take(k).LastOrDefault(i => i is { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable b, Addend: 8 }, _] } && ReferenceEquals(b, result));
                var init = block.Instructions.Take(k).LastOrDefault(i => i is { OpCode: OpCode.Move, Operands: [LocalVariable r, DefaultStructValue] } && ReferenceEquals(r, result));
                if (low == null || high == null || init == null) continue;
                var stores = new List<Instruction>();
                var ok = lanes.Assign(method.ReturnType, result, 0, (int)Math.Min(8, size), low.Operands[1], ret, stores)
                         && lanes.Assign(method.ReturnType, result, 8, (int)(size - 8), high.Operands[1], ret, stores);
                if (ok)
                {
                    block.Instructions.Remove(low); block.Instructions.Remove(high);
                    block.Instructions.InsertRange(block.Instructions.IndexOf(ret), stores);
                    foreach (var store in stores)
                        if (store.Operands[1] is LocalVariable taken && lanes.LoadedAs.ContainsKey(taken)) retype.Add((taken, stores));
                }
                else
                {
                    // as it was: the low register returned (X1 unused again)
                    block.Instructions.Remove(init); block.Instructions.Remove(low); block.Instructions.Remove(high);
                    ret.SetOperands(low.Operands[1]);
                }
                k = block.Instructions.IndexOf(ret);
                count += ok ? 1 : 0;
            }
        lanes.Retype(retype);
        return count;
    }
}

// (gap-battleui r4) the bytes of a 64-bit register value through its definitions (constants, zero-extending loads, 32-bit values,
// whole-byte shifts, byte masks, or of disjoint bytes, conversions), and the scalar leaves of a struct those bytes are exactly
// (PairRegisterReturnRecovery's X0:X1 halves, PackedLaneFieldStoreRecovery's raw 8-byte stores of composed lanes)
internal sealed class ByteLanes
{
    private enum Kind { Unknown, Constant, Source }

    private readonly record struct Byte(Kind Kind, byte Value = 0, IOperand? Source = null, int SourceByte = 0, int SourceWidth = 0);

    private readonly MethodAnalysisContext method;
    private readonly Dictionary<LocalVariable, Instruction> definitions = new();
    private readonly LibCpp2IL.NintendoSwitch.NsoFile? nso;
    // a register loaded from a field of a known type (`ldp w1, w8, [x0, #0x34]`: integer registers holding float fields): the
    // value of that type, read where the load is (never re-read later), retyped once its integer uses are gone
    public readonly Dictionary<LocalVariable, TypeAnalysisContext> LoadedAs = new();

    public ByteLanes(MethodAnalysisContext method)
    {
        this.method = method;
        var multiple = new HashSet<LocalVariable>();
        foreach (var i in method.ControlFlowGraph!.Instructions)
            if (i.Destination is LocalVariable d && !definitions.TryAdd(d, i)) multiple.Add(d);
        foreach (var d in multiple) definitions.Remove(d);
        nso = method.AppContext.Binary as LibCpp2IL.NintendoSwitch.NsoFile;
    }

    // every scalar leaf of `owner` in [start, start + width) of `root` from the bytes of `value`: field stores appended to `stores`
    public bool Assign(TypeAnalysisContext owner, LocalVariable root, long start, int width, IOperand value, Instruction at, List<Instruction> stores)
    {
        if (NativeStructCopyRecovery.Leaves(owner, root, start, width, method) is not { } leaves) return false;
        var bytes = Lanes(value, 0);
        if (bytes == null) return false;
        var added = new List<Instruction>();
        foreach (var leaf in leaves)
        {
            if (NestedFieldAccess.Find(owner, root, start + leaf.Offset, leaf.Width, method) is not { } target) return false;
            var slice = bytes.Skip((int)leaf.Offset).Take(leaf.Width).ToArray();
            IOperand? source = null;
            if (slice.All(b => b.Kind == Kind.Constant))
            {
                ulong bits = 0;
                for (var n = slice.Length - 1; n >= 0; n--) bits = bits << 8 | slice[n].Value;
                source = Constant(leaf.Type, bits);
            }
            else if (slice[0] is { Kind: Kind.Source, Source: { } from }
                     && slice.Select((b, n) => b.Kind == Kind.Source && Equals(b.Source, from) && b.SourceByte == n && b.SourceWidth == leaf.Width).All(x => x)
                     && (Fits(from, leaf.Type, leaf.Width) || from is LocalVariable loaded && LoadedAs.TryGetValue(loaded, out var loadType)
                         && Fits(TypedValue(loadType), leaf.Type, leaf.Width)))
                source = from;
            if (source == null) return false;
            added.Add(new Instruction(at.Index, OpCode.Move, target, source) { NativeAddress = at.NativeAddress, NativeWriteSize = leaf.Width });
        }
        stores.AddRange(added);
        return true;
    }

    // after the rewrite: loaded registers whose only remaining uses are the new leaf stores take the field's type
    public void Retype(List<(LocalVariable Local, List<Instruction> Stores)> retype)
    {
        if (retype.Count == 0) return;
        DeadCodeEliminator.Run(method);
        var graph = method.ControlFlowGraph!;
        foreach (var (local, mine) in retype)
            if (graph.Instructions.All(i => mine.Contains(i) || ReferenceEquals(i.Destination, local) || !i.Operands.Skip(i.Destination != null ? 1 : 0).Any(o => ReferenceEquals(o, local))))
                local.Type = LoadedAs[local];
    }
    // the 8 bytes of a 64-bit register value, as far as its definitions show them
    private Byte[]? Lanes(IOperand operand, int depth)
        {
            if (depth > 24) return null;
            switch (operand)
            {
                case Immediate immediate:
                    return Enumerable.Range(0, 8).Select(n => new Byte(Kind.Constant, (byte)(immediate.UnsignedValue >> (8 * n)))).ToArray();
                case LocalVariable local when definitions.TryGetValue(local, out var def):
                    switch (def)
                    {
                        case { OpCode: OpCode.Move, Operands: [_, Immediate c] }:
                            return Lanes(c, depth + 1);
                        case { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, LocalVariable copied] }:
                            return Lanes(copied, depth + 1);
                        case { OpCode: OpCode.Move, NativeReadSize: > 0 and <= 8 and var w, Operands: [_, var loaded] } when loaded is FieldReference or MemoryOperand or ArrayAccess:
                            if (loaded is FieldReference typedField && Width(typedField.Field.FieldType) == w) LoadedAs[local] = typedField.Field.FieldType;
                            return Leaf(local, w, ZeroExtendingLoad(def.NativeAddress, w));
                        case { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, FieldReference field] } when Width(field.Field.FieldType) is var fw and > 0:
                            LoadedAs[local] = field.Field.FieldType;
                            return Leaf(local, fw, false);
                        case { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext to, TypeAnalysisContext from, var x] }:
                        {
                            if (Lanes(x, depth + 1) is not { } inner || Width(to) is not (> 0 and var tw) || Width(from) is not (> 0 and var fw2)) return null;
                            var keep = Math.Min(tw, fw2);
                            var unsignedFrom = from.FullName is "System.Byte" or "System.UInt16" or "System.UInt32" or "System.UInt64" or "System.Boolean";
                            return Enumerable.Range(0, 8).Select(n => n < keep ? inner[n]
                                : n < tw ? (unsignedFrom ? new Byte(Kind.Constant) : new Byte(Kind.Unknown))
                                : tw <= 4 ? new Byte(Kind.Constant) : new Byte(Kind.Unknown)).ToArray();
                        }
                        case { OpCode: OpCode.ShiftLeft, Operands: [_, var x, Immediate { Value: var s }] } when s % 8 == 0 && s is >= 0 and < 64:
                        {
                            if (Lanes(x, depth + 1) is not { } inner) return null;
                            var by = (int)(s / 8);
                            return Enumerable.Range(0, 8).Select(n => n < by ? new Byte(Kind.Constant) : inner[n - by]).ToArray();
                        }
                        case { OpCode: OpCode.ShiftRightUnsigned, Operands: [_, var x, Immediate { Value: var s }] } when s % 8 == 0 && s is >= 0 and < 64:
                        {
                            if (Lanes(x, depth + 1) is not { } inner) return null;
                            var by = (int)(s / 8);
                            return Enumerable.Range(0, 8).Select(n => n + by < 8 ? inner[n + by] : new Byte(Kind.Constant)).ToArray();
                        }
                        case { OpCode: OpCode.And, Operands: [_, var a, var b] }:
                        {
                            var (x, mask) = b is Immediate mb ? (a, mb) : a is Immediate ma ? (b, ma) : (null, default(Immediate));
                            if (x == null || Lanes(x, depth + 1) is not { } inner) return null;
                            var result = new Byte[8];
                            for (var n = 0; n < 8; n++)
                            {
                                var m = (byte)(mask.UnsignedValue >> (8 * n));
                                if (m == 0) result[n] = new Byte(Kind.Constant);
                                else if (m == 0xFF) result[n] = inner[n];
                                else if (inner[n].Kind == Kind.Constant) result[n] = new Byte(Kind.Constant, (byte)(inner[n].Value & m));
                                else return null;
                            }
                            return result;
                        }
                        case { OpCode: OpCode.Or, Operands: [_, var a, var b] }:
                        {
                            if (Lanes(a, depth + 1) is not { } left || Lanes(b, depth + 1) is not { } right) return null;
                            var result = new Byte[8];
                            for (var n = 0; n < 8; n++)
                            {
                                if (left[n] is { Kind: Kind.Constant, Value: 0 }) result[n] = right[n];
                                else if (right[n] is { Kind: Kind.Constant, Value: 0 }) result[n] = left[n];
                                else if (left[n].Kind == Kind.Constant && right[n].Kind == Kind.Constant) result[n] = new Byte(Kind.Constant, (byte)(left[n].Value | right[n].Value));
                                else result[n] = new Byte(Kind.Unknown);
                            }
                            return result;
                        }
                    }
                    goto default;
                default:
                    // a value of a known type: its own bytes (a 32-bit integer in an X register: the upper half zero)
                    if (operand is LocalVariable { Type: { } t } && Width(t) is var lw and > 0)
                        return Leaf(operand, lw, lw <= 4 && (TypeSizes.IsScalarValueType(t) || t.IsEnumType) && t.FullName is not "System.Single");
                    return null;
            }
        }

    private static Byte[] Leaf(IOperand source, int width, bool zeroAbove)
            => Enumerable.Range(0, 8).Select(n => n < width ? new Byte(Kind.Source, 0, source, n, width)
                : zeroAbove ? new Byte(Kind.Constant) : new Byte(Kind.Unknown)).ToArray();

        // ldr w / ldrb / ldrh / ldp w zero-extend into the X register; the sign-extending forms do not
    private bool ZeroExtendingLoad(ulong address, int width)
        {
            if (width >= 8 || nso == null || address == 0 || nso.ReadOnlyMappedData(address, 4) is not { } word) return false;
            try
            {
                var native = Disassembler.Disassemble(word, address, new Disassembler.Options(true, true, false)).Single();
                return native.Mnemonic is Arm64Mnemonic.LDRB or Arm64Mnemonic.LDURB or Arm64Mnemonic.LDRH or Arm64Mnemonic.LDURH
                       || native.Mnemonic is Arm64Mnemonic.LDR or Arm64Mnemonic.LDUR or Arm64Mnemonic.LDP
                       && native.Op0Reg is >= Arm64Register.W0 and <= Arm64Register.W31;
            }
            catch (Exception) { return false; }
        }

    private static int Width(TypeAnalysisContext type)
    {
        if (!type.IsValueType || type is PointerTypeAnalysisContext) return 8;
        var t = type.IsEnumType ? type.EnumUnderlyingType ?? type : type;
        return TypeSizes.IsScalarValueType(t) ? (int)TypeSizes.UnboxedSize(t, 8) : 0;
    }

    // a value that IS the leaf: of the leaf's width, and float only into float, integral (or enum / bool) into integral
    private static bool Fits(IOperand source, TypeAnalysisContext leafType, int width)
    {
        var type = source switch { FieldReference f => f.Field.FieldType, LocalVariable { Type: { } t } => t, _ => null };
        if (type == null || Width(type) != width) return false;
        if (!leafType.IsValueType || !type.IsValueType) return !leafType.IsValueType && !type.IsValueType;
        bool Floating(TypeAnalysisContext t) => t.FullName is "System.Single" or "System.Double";
        return Floating(leafType) == Floating(type);
    }

    // a stand-in operand of a given type for Fits
    private static IOperand TypedValue(TypeAnalysisContext type) => new LocalVariable("typed", new Register(null, "typed"), type);

    private static IOperand? Constant(TypeAnalysisContext type, ulong bits)
    {
        if (!type.IsValueType) return bits == 0 ? new Immediate(0) : null;
        if (type.FullName == "System.Single") return new FloatLiteral(BitConverter.Int32BitsToSingle(unchecked((int)(uint)bits)));
        if (type.FullName == "System.Double") return null;
        return new Immediate(unchecked((long)bits));
    }
}
