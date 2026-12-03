using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-eh verify r3) `*pos = v` for a Vector3 v in a frame slot is two native copies: `ldr x8, [sp, #0x30]` (x and y) into a
// register that is then stored whole-width `str x8, [x2]`, and `ldr s0, [sp, #0x38]; str s0, [x2, #8]` (z) lifted as the field
// copy pos.z = v.z. The register's local, a copy of the first 8 bytes of a 12-byte struct, gets no type (an inexact width never
// carries an aggregate type) and the IL stores an object into the Vector3 (verify: stores V:Vector3 into a O local). When a
// local t's only definition is such a piece `t = S` (S a local of struct type T, the read narrower than T) and every use of t is
// a store of that same width to the start of storage D of type T ([p] through a T& / T*, or a T local), and in the same block,
// with no call and no other access of D or write to S in between, the rest of D's bytes are written field by field from the
// same fields of S (D.f = S.f, or through one copied temporary), then D receives all of S: t is typed T and the store is the
// whole copy `D = S` - the field copies before or after it write the same bytes again.
public static class StructPieceCopyTyping
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var all = graph.Instructions.ToList();
        var definitions = all.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.ToList());
        var count = 0;
        var trace = System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_PIECE") == method.UnderlyingPointer.ToString("X");
        foreach (var block in graph.Blocks)
        for (var d = 0; d < block.Instructions.Count; d++)
        {
            var def = block.Instructions[d];
            if (trace && def is { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable { Type: { IsValueType: true } }] })
                System.Console.Error.WriteLine($"piece? {def} read={def.NativeReadSize} write={def.NativeWriteSize} copy={def.NativeRegisterCopySize}");
            if (def is not { OpCode: OpCode.Move, Operands: [LocalVariable { Type: null } piece, LocalVariable { Type: { } type } source] }
                || def.NativeWriteSize != 0 || !Struct(type) || definitions[piece].Count != 1
                || piece.IsThis || method.ParameterLocals.Contains(piece)) continue;
            var size = (int)TypeSizes.UnboxedSize(type, 8);
            var width = def.NativeReadSize;
            if (trace) System.Console.Error.WriteLine($"piece {def} read={def.NativeReadSize} copy={def.NativeRegisterCopySize} size={size}");
            if (width <= 0 || width >= size) continue;
            var uses = all.Where(i => !ReferenceEquals(i, def) && i.Operands.Any(o => Mentions(o, piece))).ToList();
            if (uses.Count == 0) continue;
            var ok = true;
            foreach (var store in uses)
            {
                var at = block.Instructions.IndexOf(store);
                if (at < 0 || store is not { OpCode: OpCode.Move, Operands: [var target, LocalVariable value] } || !ReferenceEquals(value, piece)
                    || store.NativeWriteSize != 0 && store.NativeWriteSize != width
                    || Root(target, type) is not { } root || ReferenceEquals(root, piece) || ReferenceEquals(root, source)) { if (trace) System.Console.Error.WriteLine($"piece use refused {store} write={store.NativeWriteSize}"); ok = false; break; }
                // the rest of D written from the same fields of S in this block
                var covered = new bool[size];
                for (var k = 0; k < width; k++) covered[k] = true;
                var first = System.Math.Min(d, at); var last = System.Math.Max(d, at);
                for (var k = 0; k < block.Instructions.Count; k++)
                {
                    var copy = block.Instructions[k];
                    if (copy is not { OpCode: OpCode.Move, Operands: [FieldReference { Parent: null } to, var from] }
                        || !ReferenceEquals(to.Local, root) || copy.NativeReadSize != 0 && copy.NativeWriteSize == 0) continue;
                    var read = from as FieldReference;
                    var readAt = k;
                    // through one temporary: tmp = S.f; D.f = tmp
                    if (read == null && from is LocalVariable temporary && definitions.TryGetValue(temporary, out var temporaryDefs)
                        && temporaryDefs is [{ OpCode: OpCode.Move, Operands: [_, FieldReference loaded] } load]
                        && block.Instructions.IndexOf(load) is var loadAt and >= 0 && loadAt < k)
                    { read = loaded; readAt = loadAt; }
                    if (read is not { Parent: null } || !ReferenceEquals(read.Local, source) || !ReferenceEquals(read.Field, to.Field)
                        || !ReferenceEquals(to.Field.DeclaringType, type) && to.Field.DeclaringType?.FullName != type.FullName) continue;
                    var fieldSize = (int)TypeSizes.UnboxedSize(to.Field.FieldType, 8);
                    if (to.Field.Offset < width || to.Field.Offset + fieldSize > size) continue;
                    first = System.Math.Min(first, System.Math.Min(k, readAt)); last = System.Math.Max(last, k);
                    for (var b = to.Field.Offset; b < to.Field.Offset + fieldSize; b++) covered[b] = true;
                }
                // (gap-dispatch r11) or the rest copied natively right after the piece (`ldr x8, [sp]; str x8, [sp, #0x10]; ldr w8,
                // [sp, #8]; str w8, [sp, #0x18]`) where the lifted rest went as a dead store into a frame slot named after its own
                // offset (FieldFishing.StartFishing's Vector3 copy before get_normalized): decoded from the binary
                if (!covered.All(c => c) && NativeRestCopied(method, def, store, width, size, covered)) { }
                if (!covered.All(c => c)) { if (trace) System.Console.Error.WriteLine("piece rest not covered"); ok = false; break; }
                // nothing in between reads D, writes S or calls anything
                for (var k = first + 1; k < last && ok; k++)
                {
                    var between = block.Instructions[k];
                    if (between.OpCode is OpCode.Nop) continue;
                    if (between.IsCall || between.OpCode is OpCode.IndirectCall) { ok = false; break; }
                    if (between.Destination is LocalVariable written && ReferenceEquals(written, source)) { ok = false; break; }
                    if (between.Operands.Count > 0 && between.Operands[0] is FieldReference { } w && ReferenceEquals(Base(w), source) && between.Destination == null) { ok = false; break; }
                    if (between.OpCode == OpCode.Move && between.Operands.Count == 2 && between.Operands[0] is FieldReference { Parent: null } t2 && ReferenceEquals(t2.Local, root)) continue;
                    if (ReferenceEquals(between, store)) continue;
                    if (between.Operands.Skip(between.Destination == null && between.OpCode == OpCode.Move ? 1 : 0).Any(o => Mentions(o, root))) { ok = false; break; }
                }
                if (!ok) break;
            }
            if (trace) System.Console.Error.WriteLine($"piece ok={ok}");
            if (!ok) continue;
            piece.Type = type;
            count++;
        }
        return count;
    }

    // the piece is `ldr xN, [B, #a]` immediately followed by its store `str xN, [B, #b]` (B = sp or x29); the instructions after it,
    // up to the first branch / call / write of B, copy [B, #a + k] to [B, #b + k] register by register (ldr/str of one register,
    // offset form) for bytes k not yet covered; no other store touches either range, and a register is stored only from its own
    // load of the matching source bytes. Marks the copied bytes.
    private static bool NativeRestCopied(MethodAnalysisContext method, Instruction load, Instruction store, int width, int size, bool[] covered)
    {
        if (method.AppContext.Binary is not LibCpp2IL.NintendoSwitch.NsoFile nso || load.NativeAddress == 0
            || store.NativeAddress != load.NativeAddress + 4) return false;
        Disarm.Arm64Instruction? Decode(ulong address)
        {
            if (nso.ReadOnlyMappedData(address, 4) is not { Length: 4 } word) return null;
            try { return Disarm.Disassembler.Disassemble(word, address, new Disarm.Disassembler.Options(true, true, false)).Single(); }
            catch (System.Exception) { return null; }
        }
        static int RegisterWidth(Disarm.InternalDisassembly.Arm64Register r) => r.ToString() is { Length: >= 2 } n
            ? n[0] switch { 'X' => 8, 'D' => 8, 'W' => 4, 'S' => 4, 'H' => 2, 'B' => 1, _ => 0 } : 0;
        static bool Plain(Disarm.Arm64Instruction n) => n.MemIndexMode == Disarm.Arm64MemoryIndexMode.Offset
            && n.MemAddendReg == Disarm.InternalDisassembly.Arm64Register.INVALID;
        if (Decode(load.NativeAddress) is not { } ldr || Decode(store.NativeAddress) is not { } str
            || ldr.Mnemonic is not (Disarm.Arm64Mnemonic.LDR or Disarm.Arm64Mnemonic.LDUR)
            || str.Mnemonic is not (Disarm.Arm64Mnemonic.STR or Disarm.Arm64Mnemonic.STUR)
            || !Plain(ldr) || !Plain(str) || ldr.MemBase != str.MemBase || ldr.Op0Reg != str.Op0Reg || RegisterWidth(ldr.Op0Reg) != width
            || ldr.MemBase.ToString() is not ("X31" or "SP" or "X29")) return false;
        var frameBase = ldr.MemBase;
        long from = ldr.MemOffset, to = str.MemOffset;
        if (System.Math.Abs(from - to) < size) return false;
        var pending = new System.Collections.Generic.Dictionary<string, (long Offset, int Width)>();
        // W5 / X5 are one register, S5 / D5 / Q5 / V5 another
        static string Alias(Disarm.InternalDisassembly.Arm64Register r) => r.ToString() is { Length: >= 2 } n ? (n[0] is 'W' or 'X' ? "G" : "V") + n.Substring(1) : r.ToString();
        var marked = (bool[])covered.Clone();
        for (var address = store.NativeAddress + 4; address < store.NativeAddress + 4 + 4 * 16; address += 4)
        {
            if (Decode(address) is not { } n) return false;
            var mnemonic = n.Mnemonic.ToString();
            if (mnemonic is "B" or "BL" or "BLR" or "BR" or "RET" or "CBZ" or "CBNZ" or "TBZ" or "TBNZ" || mnemonic.StartsWith("B.")) break;
            var memory = n.MemBase != Disarm.InternalDisassembly.Arm64Register.INVALID && (mnemonic.StartsWith("LD") || mnemonic.StartsWith("ST"));
            if (memory && n.MemBase == frameBase)
            {
                var single = mnemonic is "LDR" or "LDUR" or "STR" or "STUR" && Plain(n);
                var w = RegisterWidth(n.Op0Reg);
                if (mnemonic.StartsWith("ST"))
                {
                    // a pair / wider store is up to 16 bytes from its offset
                    long reach = single ? w : 16;
                    if (n.MemOffset < from + size && n.MemOffset + reach > from) return false;
                    if (!(n.MemOffset < to + size && n.MemOffset + reach > to)) continue;
                    var k = n.MemOffset - to;
                    if (!single || k < width || k + w > size || !pending.TryGetValue(Alias(n.Op0Reg), out var loaded) || loaded != (k, w)) return false;
                    for (var b = k; b < k + w; b++) marked[b] = true;
                    continue;
                }
                if (single && n.MemOffset >= from + width && n.MemOffset + w <= from + size)
                {
                    pending[Alias(n.Op0Reg)] = (n.MemOffset - from, w);
                    continue;
                }
            }
            else if (memory && mnemonic.StartsWith("ST")) return false;   // a store through another register might reach the frame
            // any other register write ends what a register holds; a write of the frame base ends the scan
            if (n.Op0Kind == Disarm.Arm64OperandKind.Register && !mnemonic.StartsWith("ST") && !mnemonic.StartsWith("CMP")
                && !mnemonic.StartsWith("CMN") && !mnemonic.StartsWith("TST"))
            {
                if (n.Op0Reg == frameBase || n.Op0Reg.ToString() is "SP" or "X31" or "X29") break;
                pending.Remove(Alias(n.Op0Reg));
                if (mnemonic is "LDP" or "LDNP" && n.Op1Kind == Disarm.Arm64OperandKind.Register) pending.Clear();
            }
        }
        if (!marked.All(c => c)) return false;
        System.Array.Copy(marked, covered, covered.Length);
        return true;
    }

    private static bool Struct(TypeAnalysisContext t) => t.IsValueType && !t.IsEnumType && !TypeSizes.IsScalarValueType(t)
        && !t.HasAnyGenericParameters() && t is not GenericInstanceTypeAnalysisContext;

    // the T-typed storage a whole store writes: [p] through a T& / T*, or a T local
    private static LocalVariable? Root(IOperand target, TypeAnalysisContext type) => target switch
    {
        MemoryOperand { Base: LocalVariable { Type: ByRefTypeAnalysisContext { ElementType: var e } } p, Index: null, Addend: 0 } when Same(e, type) => p,
        MemoryOperand { Base: LocalVariable { Type: PointerTypeAnalysisContext { ElementType: var e } } p, Index: null, Addend: 0 } when Same(e, type) => p,
        LocalVariable { Type: { } t } local when Same(t, type) => local,
        _ => null,
    };

    private static bool Same(TypeAnalysisContext? a, TypeAnalysisContext b) => a != null && (ReferenceEquals(a, b) || a.FullName == b.FullName);

    private static LocalVariable Base(FieldReference field)
    {
        while (field.Parent != null) field = field.Parent;
        return field.Local;
    }

    private static bool Mentions(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        AddressOf { Target: var t } => Mentions(t, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Mentions(f.Parent, local),
        MemoryOperand m => m.Base != null && Mentions(m.Base, local) || m.Index != null && Mentions(m.Index, local),
        ArrayAccess a => ReferenceEquals(a.Array, local) || Mentions(a.Index, local),
        ArrayLength l2 => ReferenceEquals(l2.Array, local),
        _ => false,
    };
}
