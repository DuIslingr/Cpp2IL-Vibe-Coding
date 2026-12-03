using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) clang turns a `switch` that only maps values to constants into a lookup table in .rodata:
//     sub w8, w0, #1; and w9, w8, #0xff; cmp w9, #6; b.hi default; sxtb x8, w8; adrp x9, T; add x9, x9, #0x200; ldr w0, [x9, x8, lsl #2]
// The read [T + i*4] names no managed storage. When T is a constant address in the image's read-only segments and the index
// range is PROVEN on the edge into the access - the index and the guarding branch condition are functions of one root value's
// low <= 16 bits (masks, narrowing conversions), so every root value is tried - the table is that many entries read from the image:
// the access becomes a read of a local array built from them (new T[n] { ... }[i]). Anything not proven stays an unmanaged read.
public static class ConstantTableLookupRecovery
{
    private const int MaxBits = 16;

    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary is not LibCpp2IL.NintendoSwitch.NsoFile nso) return 0;
        var system = method.AppContext.SystemTypes;
        var definitions = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.Count() == 1 ? g.Single() : null);
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        var count = 0;
        foreach (var block in graph.Blocks.ToList())
        foreach (var access in block.Instructions.ToArray())
        {
            int slot, width;
            if (access is { OpCode: OpCode.Move, Operands: [LocalVariable or FieldReference, MemoryOperand] }) { slot = 1; width = access.NativeReadSize; }
            else if (access is { OpCode: OpCode.Return, Operands: [MemoryOperand] }) { slot = 0; width = ReturnWidth(method); }
            else continue;
            if (width is not (1 or 2 or 4)) continue;
            var memory = (MemoryOperand)access.Operands[slot];
            if (memory is not { Base: LocalVariable tableBase, Index: LocalVariable index }) continue;
            if (memory.Scale != width && !(width == 1 && memory.Scale is 0 or 1)) continue;
            var trace = Environment.GetEnvironmentVariable("CPP2IL_TRACE_TABLE") == method.UnderlyingPointer.ToString("X");
            if (trace) Console.Error.WriteLine($"table access {access} width={width}");
            if (Constant(tableBase, definitions, 0) is not { } baseAddress) continue;
            var table = baseAddress + memory.Addend;
            if (table <= 0) continue;
            if (trace) Console.Error.WriteLine($"table base {table:X} guard {Guard(graph, block)}");
            if (Guard(graph, block) is not var (condition, polarity) || condition == null) continue;
            var values = IndexValues(index, condition, polarity, definitions, method);
            if (trace) Console.Error.WriteLine($"table values {(values == null ? "null" : string.Join(",", values.OrderBy(v => v).Take(20)))}");
            if (values == null || values.Count == 0 || values.Min() < 0 || values.Max() >= 4096) continue;
            var n = (int)values.Max() + 1;
            if (nso.ReadOnlyMappedData((ulong)table, n * width) is not { } bytes) continue;
            var unsigned = width < 4 ? TypeTailRecovery.UnsignedLoad(method.AppContext, access.NativeAddress) : false;
            // the element type: what the read is stored into, else the load's own width / extension
            var destinationType = slot == 1 ? access.Operands[0] switch { LocalVariable l => l.Type, FieldReference f => f.Field.FieldType, _ => null }
                : method.ReturnType;
            var scalar = destinationType is { IsEnumType: true } ? destinationType.EnumUnderlyingType : destinationType;
            // (a float table: ldr s0 / a 4-byte read into a float field)
            var floats = width == 4 && scalar?.FullName == "System.Single";
            TypeAnalysisContext element = width switch
            {
                4 => floats ? system.SystemSingleType : scalar?.FullName == "System.UInt32" ? system.SystemUInt32Type : system.SystemInt32Type,
                2 => unsigned ? system.SystemUInt16Type : system.SystemInt16Type,
                _ => unsigned ? system.SystemByteType : system.SystemSByteType,
            };
            if (scalar != null && TypeSizes.IsScalarValueType(scalar) && !floats && scalar.FullName is "System.Single" or "System.Double" or "System.Boolean") continue;
            if (scalar != null && !scalar.IsValueType) continue;
            if (slot == 1 && width < 4 && scalar != null && TypeSizes.UnboxedSize(scalar, 8) != width) continue;   // a widened narrow load
            var name = "constant_table_" + nextIndex;
            var arrayType = element.MakeSzArrayType();
            var tableLocal = new LocalVariable(name, new Register(null, name), arrayType);
            method.Locals.Add(tableLocal);
            var prefix = new List<Instruction> { new(nextIndex++, OpCode.NewArr, tableLocal, arrayType, new Immediate(n)) };
            for (var k = 0; k < n; k++)
            {
                long entry = width switch
                {
                    4 => element.FullName == "System.UInt32" ? BitConverter.ToUInt32(bytes, k * 4) : BitConverter.ToInt32(bytes, k * 4),
                    2 => unsigned ? BitConverter.ToUInt16(bytes, k * 2) : BitConverter.ToInt16(bytes, k * 2),
                    _ => unsigned ? bytes[k] : (sbyte)bytes[k],
                };
                IOperand value = floats ? new FloatLiteral(BitConverter.ToSingle(bytes, k * 4)) : new Immediate(entry);
                prefix.Add(new Instruction(nextIndex++, OpCode.Move, new ArrayAccess(tableLocal, new Immediate(k)), value));
            }
            block.Instructions.InsertRange(block.Instructions.IndexOf(access), prefix);
            foreach (var branch in graph.Instructions)
            for (var s = 0; s < branch.Operands.Count; s++)
                if (ReferenceEquals(branch.Operands[s], access)) branch.SetOperand(s, prefix[0]);
            access.SetOperand(slot, new ArrayAccess(tableLocal, index));
            access.NativeReadSize = 0;
            if (slot == 1 && access.Operands[0] is LocalVariable { Type: null } loaded && definitions.GetValueOrDefault(loaded) != null)
                loaded.Type = element;
            count++;
        }
        if (count > 0) DeadCodeEliminator.Run(graph);
        return count;
    }

    private static int ReturnWidth(MethodAnalysisContext method)
    {
        var type = method.ReturnType;
        if (type.FullName == "System.Void" || !type.IsValueType) return 0;
        var scalar = type.IsEnumType ? type.EnumUnderlyingType : type;
        if (scalar == null || !TypeSizes.IsScalarValueType(scalar) || scalar.FullName is "System.Single" or "System.Double") return 0;
        return (int)TypeSizes.UnboxedSize(scalar, 8);
    }

    // a constant address built in registers: adrp + add (Add of two immediates), a copy of one
    private static long? Constant(IOperand operand, Dictionary<LocalVariable, Instruction?> definitions, int depth)
    {
        if (depth > 6) return null;
        if (operand is Immediate immediate) return immediate.Value;
        if (operand is not LocalVariable local || definitions.GetValueOrDefault(local) is not { } definition) return null;
        return definition switch
        {
            { OpCode: OpCode.Move, Operands: [_, var source] } => Constant(source, definitions, depth + 1),
            { OpCode: OpCode.Add, Operands: [_, var left, var right] } when Constant(left, definitions, depth + 1) is { } a
                && Constant(right, definitions, depth + 1) is { } b => a + b,
            _ => null,
        };
    }

    // the condition on the one edge every path to the block takes: up a chain of single-predecessor blocks to a conditional jump
    private static (LocalVariable? Condition, bool Polarity)? Guard(ISILControlFlowGraph graph, Block block)
    {
        var current = block;
        for (var depth = 0; depth < 6; depth++)
        {
            if (current.Predecessors.Count != 1) return null;
            var predecessor = current.Predecessors[0];
            if (predecessor.Instructions.Count == 0) return null;
            var last = predecessor.Instructions[^1];
            if (last is { OpCode: OpCode.ConditionalJump, Operands: [var target, LocalVariable condition] })
            {
                var taken = target switch { Block b => b, Instruction i => graph.FindBlockByInstruction(i), _ => null };
                if (taken == null || predecessor.Successors.Count != 2 || predecessor.Successors.Distinct().Count() != 2) return null;
                return (condition, ReferenceEquals(taken, current));
            }
            if (predecessor.Successors.Count != 1) return null;
            current = predecessor;
        }
        return null;
    }

    // ---- the proof: every root value (its low bits) through the index and condition DAGs ------------------------------------

    private static readonly OpCode[] Pure =
    [
        OpCode.Move, OpCode.Add, OpCode.Subtract, OpCode.Multiply, OpCode.And, OpCode.Or, OpCode.Xor, OpCode.ShiftLeft, OpCode.ShiftRight,
        OpCode.ShiftRightUnsigned, OpCode.Not, OpCode.NumericConvert, OpCode.CheckEqual, OpCode.CheckNotEqual, OpCode.CheckLess,
        OpCode.CheckGreater, OpCode.CheckLessOrEqual, OpCode.CheckGreaterOrEqual,
    ];

    private static HashSet<long>? IndexValues(LocalVariable index, LocalVariable condition, bool polarity,
        Dictionary<LocalVariable, Instruction?> definitions, MethodAnalysisContext method)
    {
        // the leaves: locals that are not pure single definitions; exactly one (the root)
        var leaves = new HashSet<LocalVariable>();
        var visited = new HashSet<LocalVariable>();
        bool Walk(IOperand operand, int depth)
        {
            if (depth > 40) return false;
            switch (operand)
            {
                case Immediate: return true;
                case TypeAnalysisContext: return true;
                case LocalVariable local:
                    if (!visited.Add(local)) return true;
                    if (definitions.GetValueOrDefault(local) is { } d && Pure.Contains(d.OpCode)
                        && d.Operands.Skip(1).All(o => o is Immediate or LocalVariable or TypeAnalysisContext))
                        return d.Operands.Skip(1).All(o => Walk(o, depth + 1));
                    leaves.Add(local);
                    return true;
                default: return false;
            }
        }
        if (!Walk(index, 0) || !Walk(condition, 0) || leaves.Count > 1) return null;
        var root = leaves.SingleOrDefault();
        // a leaf must be a parameter or have a single definition: the same value at the guard and at the access
        if (root != null && !method.ParameterLocals.Contains(root) && definitions.GetValueOrDefault(root) == null) return null;
        var lowPreserving = new Dictionary<LocalVariable, bool>();
        var determined = new Dictionary<LocalVariable, int>();
        int RootBits() => root?.Type is { } t && Width(t) is var w and > 0 && w <= 64 ? w : 64;
        // low k bits of the value depend only on the root's low k bits (for every k)
        bool LowPreserving(IOperand operand)
        {
            if (operand is Immediate or TypeAnalysisContext) return true;
            if (operand is not LocalVariable local) return false;
            if (ReferenceEquals(local, root)) return true;
            if (lowPreserving.TryGetValue(local, out var known)) return known;
            lowPreserving[local] = false;
            var d = definitions[local]!;
            var result = d.OpCode is OpCode.Move or OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.And or OpCode.Or
                    or OpCode.Xor or OpCode.NumericConvert
                || d.OpCode == OpCode.ShiftLeft && d.Operands[2] is Immediate;
            result = result && d.Operands.Skip(1).All(LowPreserving);
            return lowPreserving[local] = result;
        }
        // the number of the root's low bits that fully determine the value
        int Determined(IOperand operand)
        {
            if (operand is Immediate or TypeAnalysisContext) return 0;
            var local = (LocalVariable)operand;
            if (ReferenceEquals(local, root)) return RootBits();
            if (determined.TryGetValue(local, out var known)) return known;
            determined[local] = 64;
            var d = definitions[local]!;
            var bits = d.Operands.Skip(1).Select(Determined).DefaultIfEmpty(0).Max();
            if (d is { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext target, _, var source] } && Width(target) is var tw and > 0
                && tw < 64 && LowPreserving(source))
                bits = Math.Min(bits, tw);
            if (d is { OpCode: OpCode.And, Operands: [_, var x, Immediate { Value: var mask }] } && mask > 0 && (mask & (mask + 1)) == 0
                && LowPreserving(x))
                bits = Math.Min(bits, 64 - (int)ulong.LeadingZeroCount((ulong)mask));
            if (local.Type != null && Width(local.Type) is var lw and > 0 and < 64 && d.Operands.Skip(1).All(LowPreserving)
                && d.OpCode is OpCode.Move or OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.And or OpCode.Or or OpCode.Xor
                    or OpCode.ShiftLeft or OpCode.NumericConvert)
                bits = Math.Min(bits, lw);
            return determined[local] = bits;
        }
        var needed = Math.Max(Determined(index), Determined(condition));
        if (root != null && needed > MaxBits) return Pieces(root, index, condition, polarity, definitions);
        var values = new HashSet<long>();
        var domain = root == null ? 1 : 1L << needed;
        for (long r = 0; r < domain; r++)
        {
            var cache = new Dictionary<LocalVariable, long>();
            if (root != null) cache[root] = Wrap(r, root.Type);
            var c = Evaluate(condition, cache, definitions);
            if (c == null) return null;
            if ((c.Value != 0) != polarity) continue;
            var i = Evaluate(index, cache, definitions);
            if (i == null) return null;
            values.Add(i.Value);
        }
        return values;
    }

    // (BDSP fork) a wide root (an Int32 enum: sub w8, w0, #1; cmp w8, #0x19; b.hs) where every value on the way is root + b
    // (constant adds, conversions) and the condition combines comparisons of those with constants: the condition is constant
    // between breakpoints (each compared constant - b, + 1, and each type boundary a conversion of root + b crosses), so it is
    // evaluated on every piece (both ends must agree) and the index enumerated on the pieces that pass (at most 4096 values)
    private static HashSet<long>? Pieces(LocalVariable root, LocalVariable index, LocalVariable condition, bool polarity,
        Dictionary<LocalVariable, Instruction?> definitions)
    {
        if (root.Type is not { } rootType || Width(rootType) is not (8 or 16 or 32 or 64) || Width(rootType) == 64 && Unsigned(rootType)) return null;
        long rootMin, rootMax;
        var w = Width(rootType);
        if (Unsigned(rootType)) { rootMin = 0; rootMax = (1L << w) - 1; }
        else { rootMin = w == 64 ? long.MinValue : -(1L << (w - 1)); rootMax = w == 64 ? long.MaxValue : (1L << (w - 1)) - 1; }
        var breaks = new HashSet<long> { rootMin };
        void Break(System.Numerics.BigInteger at) { if (at > rootMin && at <= rootMax) breaks.Add((long)at); }
        void Bounds(TypeAnalysisContext? type, long b)
        {
            if (type == null || Width(type) is not (8 or 16 or 32 or 64) is var bad && bad) return;
            Widths(Width(type), b);
        }
        // both readings' wrap points of a value root + b seen at a width: 0, 2^(w-1) and 2^w (and -2^(w-1))
        void Widths(int tw, long b)
        {
            var half = System.Numerics.BigInteger.One << (tw - 1);
            foreach (var at in new[] { System.Numerics.BigInteger.Zero, half, -half, half * 2 }) Break(at - b);
        }
        var offsets = new Dictionary<LocalVariable, long>();
        // root + b for an affine node, null otherwise
        long? Offset(IOperand operand, int depth)
        {
            if (depth > 40 || operand is not LocalVariable local) return null;
            if (ReferenceEquals(local, root)) return 0;
            if (offsets.TryGetValue(local, out var known)) return known;
            if (definitions.GetValueOrDefault(local) is not { } d) return null;
            long? result = d switch
            {
                { OpCode: OpCode.Move, Operands: [_, LocalVariable s] } => Offset(s, depth + 1),
                { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext t, TypeAnalysisContext f, LocalVariable s] }
                    when Offset(s, depth + 1) is { } o => Mark(o, f, t),
                { OpCode: OpCode.Add, Operands: [_, LocalVariable s, Immediate k] } when Offset(s, depth + 1) is { } o => o + k.Value,
                { OpCode: OpCode.Add, Operands: [_, Immediate k, LocalVariable s] } when Offset(s, depth + 1) is { } o => o + k.Value,
                { OpCode: OpCode.Subtract, Operands: [_, LocalVariable s, Immediate k] } when Offset(s, depth + 1) is { } o => o - k.Value,
                _ => null,
            };
            if (result is { } r) { Bounds(local.Type, r); offsets[local] = r; }
            return result;
            long Mark(long o, TypeAnalysisContext from, TypeAnalysisContext to) { Bounds(from, o); Bounds(to, o); return o; }
        }
        // a predicate: comparisons of affine nodes with constants, and boolean combinations of predicates
        var predicates = new HashSet<LocalVariable>();
        bool Predicate(IOperand operand, int depth)
        {
            if (depth > 40) return false;
            if (operand is Immediate { Value: 0 or 1 }) return true;
            if (operand is not LocalVariable local || definitions.GetValueOrDefault(local) is not { } d) return false;
            if (predicates.Contains(local)) return true;
            bool ok;
            if (d.OpCode is OpCode.CheckEqual or OpCode.CheckNotEqual or OpCode.CheckLess or OpCode.CheckGreater or OpCode.CheckLessOrEqual
                or OpCode.CheckGreaterOrEqual && d.Operands is [_, var a, var b])
            {
                if (a is LocalVariable la && b is Immediate k && Offset(a, 0) is { } o)
                { Break((System.Numerics.BigInteger)k.Value - o); Break((System.Numerics.BigInteger)k.Value - o + 1); Widths(32, o); Widths(64, o); ok = true; }
                else if (b is LocalVariable && a is Immediate k2 && Offset(b, 0) is { } o2)
                { Break((System.Numerics.BigInteger)k2.Value - o2); Break((System.Numerics.BigInteger)k2.Value - o2 + 1); Widths(32, o2); Widths(64, o2); ok = true; }
                else ok = d.OpCode is OpCode.CheckEqual or OpCode.CheckNotEqual && Predicate(a, depth + 1) && Predicate(b, depth + 1);
            }
            else if (d.OpCode is OpCode.Not or OpCode.Move) ok = Predicate(d.Operands[1], depth + 1);
            else if (d.OpCode is OpCode.And or OpCode.Or or OpCode.Xor) ok = Predicate(d.Operands[1], depth + 1) && Predicate(d.Operands[2], depth + 1);
            else ok = false;
            if (ok) predicates.Add(local);
            return ok;
        }
        if (Offset(index, 0) == null || !Predicate(condition, 0)) return null;
        var sorted = breaks.OrderBy(x => x).ToList();
        var values = new HashSet<long>();
        long? Run(long r, LocalVariable what)
        {
            var cache = new Dictionary<LocalVariable, long> { [root] = r };
            return Evaluate(what, cache, definitions);
        }
        for (var n = 0; n < sorted.Count; n++)
        {
            var start = sorted[n];
            var end = n + 1 < sorted.Count ? sorted[n + 1] - 1 : rootMax;
            if (Run(start, condition) is not { } c1 || Run(end, condition) is not { } c2 || c1 != c2) return null;
            if ((c1 != 0) != polarity) continue;
            if ((System.Numerics.BigInteger)end - start >= 4096) return null;
            for (var r = start; ; r++)
            {
                if (Run(r, condition) is not { } c || (c != 0) != polarity) return null;
                if (Run(r, index) is not { } i) return null;
                values.Add(i);
                if (r == end) break;
            }
        }
        return values;
    }

    private static int Width(TypeAnalysisContext type)
    {
        var t = type.IsEnumType ? type.EnumUnderlyingType ?? type : type;
        return t.FullName switch
        {
            "System.Boolean" or "System.Byte" or "System.SByte" => 8,
            "System.Int16" or "System.UInt16" or "System.Char" => 16,
            "System.Int32" or "System.UInt32" => 32,
            "System.Int64" or "System.UInt64" => 64,
            _ => 0,
        };
    }

    private static bool Unsigned(TypeAnalysisContext type)
    {
        var t = type.IsEnumType ? type.EnumUnderlyingType ?? type : type;
        return t.FullName is "System.Boolean" or "System.Byte" or "System.UInt16" or "System.Char" or "System.UInt32" or "System.UInt64";
    }

    private static long Wrap(long value, TypeAnalysisContext? type)
    {
        if (type == null) return value;
        return Width(type) switch
        {
            8 => Unsigned(type) ? (byte)value : (sbyte)value,
            16 => Unsigned(type) ? (ushort)value : (short)value,
            32 => Unsigned(type) ? (uint)value : (int)value,
            _ => value,
        };
    }

    // the value IL computes; null where the interpretations (signed / unsigned, 32 / 64-bit) of a comparison or a shift disagree
    private static long? Evaluate(IOperand operand, Dictionary<LocalVariable, long> cache, Dictionary<LocalVariable, Instruction?> definitions)
    {
        if (operand is Immediate immediate) return immediate.Value;
        if (operand is not LocalVariable local) return null;
        if (cache.TryGetValue(local, out var known)) return known;
        var d = definitions.GetValueOrDefault(local);
        if (d == null) return null;
        long? Arg(int k) => Evaluate(d.Operands[k], cache, definitions);
        long? result;
        switch (d.OpCode)
        {
            case OpCode.Move: result = Arg(1); break;
            case OpCode.Not:
            {
                var logical = local.Type?.FullName == "System.Boolean" || d.Operands[1] is LocalVariable { Type.FullName: "System.Boolean" };
                var bitwise = local.Type is { } nt && Width(nt) > 8;
                result = Arg(1) is { } nv && logical != bitwise ? (logical ? (nv == 0 ? 1 : 0) : ~nv) : null;
                break;
            }
            case OpCode.NumericConvert:
                result = d.Operands is [_, TypeAnalysisContext target, TypeAnalysisContext source, var x] && Evaluate(x, cache, definitions) is { } cv
                    && Width(target) > 0 && Width(source) > 0 ? Wrap(Wrap(cv, source), target) : null;
                break;
            case OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.And or OpCode.Or or OpCode.Xor or OpCode.ShiftLeft:
            {
                if (Arg(1) is not { } a || Arg(2) is not { } b) return null;
                result = d.OpCode switch
                {
                    OpCode.Add => unchecked(a + b), OpCode.Subtract => unchecked(a - b), OpCode.Multiply => unchecked(a * b),
                    OpCode.And => a & b, OpCode.Or => a | b, OpCode.Xor => a ^ b,
                    _ => b is >= 0 and < 64 ? a << (int)b : null,
                };
                break;
            }
            case OpCode.ShiftRight or OpCode.ShiftRightUnsigned:
            {
                if (Arg(1) is not { } a || Arg(2) is not { } b || b is < 0 or >= 32) return null;
                // only where the 32- and 64-bit views agree
                long r64 = d.OpCode == OpCode.ShiftRight ? a >> (int)b : (long)((ulong)a >> (int)b);
                long r32 = d.OpCode == OpCode.ShiftRight ? (int)a >> (int)b : (uint)a >> (int)b;
                if (a != (int)a && a != (uint)a || r64 != r32) return null;
                result = r64;
                break;
            }
            case OpCode.CheckEqual or OpCode.CheckNotEqual or OpCode.CheckLess or OpCode.CheckGreater or OpCode.CheckLessOrEqual
                or OpCode.CheckGreaterOrEqual:
            {
                if (Arg(1) is not { } a || Arg(2) is not { } b) return null;
                bool Compare(long x, long y, bool unsigned) => d.OpCode switch
                {
                    OpCode.CheckEqual => x == y, OpCode.CheckNotEqual => x != y,
                    OpCode.CheckLess => unsigned ? (ulong)x < (ulong)y : x < y,
                    OpCode.CheckGreater => unsigned ? (ulong)x > (ulong)y : x > y,
                    OpCode.CheckLessOrEqual => unsigned ? (ulong)x <= (ulong)y : x <= y,
                    _ => unsigned ? (ulong)x >= (ulong)y : x >= y,
                };
                // typed operands: what IL does (clt / clt.un per the instruction, at the operands' width); otherwise every
                // reading of the operands must give the same answer, or no proof
                var widths = d.Operands.Skip(1).Select(o => o switch { Immediate => 0, LocalVariable { Type: { } t } => Width(t), _ => -1 }).ToList();
                if (widths.All(x => x >= 0) && widths.Max() is 32 or 64 or 16 or 8)
                {
                    var narrow = widths.Max() <= 32;
                    result = (narrow ? (d.UnsignedComparison ? Compare((uint)a, (uint)b, true) : Compare((int)a, (int)b, false))
                        : Compare(a, b, d.UnsignedComparison)) ? 1 : 0;
                    break;
                }
                var readings = new[]
                {
                    Compare(a, b, false), Compare(a, b, true),
                    Compare((int)a, (int)b, false), Compare((uint)a, (uint)b, true),
                };
                if (readings.Distinct().Count() != 1) return null;
                result = readings[0] ? 1 : 0;
                break;
            }
            default: return null;
        }
        if (result is not { } value) return null;
        value = Wrap(value, local.Type);
        cache[local] = value;
        return value;
    }
}
