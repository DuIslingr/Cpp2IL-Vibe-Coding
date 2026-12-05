using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-battleui r4) a 9..16-byte non-HFA struct comes back in X0:X1; a caller that spills both halves to adjacent frame slots
// rebuilds the struct there and reads its fields back (CardFrontView.<>c__DisplayClass13_0.<Initialize>b__4: GetStartTime() ->
// `str x0, [sp]; str w1, [sp, #8]; ldur x1, [sp, #4]` = .timestmp, a field across the two halves). Arm64HfaRecovery's X1
// projection needs every field inside one half, so X1 stayed the stale pre-call value. Exact form only: the two stores are X0 (8
// bytes) at s and X1 (size - 8 bytes) at s + 8 in the call's block, nothing writes X0 / X1 between, X1 is read only by its store,
// nothing else writes or takes the address of [s, s + size), and every read of those bytes is one whole field read after the
// stores in that block. Then the call's result gets a name of its own, the reads are its fields and the spills go.
public static class CallPairResultFieldForward
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var count = 0;
        var serial = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        foreach (var block in graph.Blocks)
            for (var index = 0; index < block.Instructions.Count; index++)
            {
                var call = block.Instructions[index];
                if (call is not { OpCode: OpCode.Call, Destination: Register { Name: "X0" } }) continue;
                if ((call.Operands[0] is Immediate address && method.AppContext.MethodsByAddress.TryGetValue(address.UnsignedValue, out var targets) && targets.Count >= 1
                        ? InstructionSets.NewArmV8InstructionSet.RepresentativeCallee(targets) : call.Operands[0] as MethodAnalysisContext) is not { } target) continue;
                var type = target.ReturnType;
                var size = (int)Arm64CallingConventionResolver.PairSize(type);
                if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_PAIRCALL") == "1")
                    System.Console.Error.WriteLine($"PAIRCALL {method.FullName} {target.FullName} {type.FullName} size {size} fields {(Fields(type, size == 0 ? 16 : size) is { } fl ? string.Join(",", fl.Select(f => f.Offset + "/" + f.Size)) : "null")} next [{string.Join("; ", block.Instructions.Skip(index + 1).Take(6).Select(i => i + " w" + i.NativeWriteSize + " r" + i.NativeReadSize))}]");
                if (size == 0 || Fields(type, size) is not { } fields) continue;
                if (Rewrite(method, graph, block, index, size, fields, ref serial)) count++;
            }
        return count;
    }

    // the struct's fields (offset, size), each a scalar or a reference, together covering no byte twice
    private static List<(FieldAnalysisContext Field, int Offset, int Size)>? Fields(TypeAnalysisContext type, int size)
    {
        var list = new List<(FieldAnalysisContext, int, int)>();
        foreach (var field in type.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0).OrderBy(f => f.Offset))
        {
            var fieldType = field.FieldType.IsEnumType ? field.FieldType.EnumUnderlyingType! : field.FieldType;
            var width = !fieldType.IsValueType ? 8 : TypeSizes.IsScalarValueType(fieldType) ? (int)TypeSizes.UnboxedSize(fieldType, 8) : 0;
            if (width is not (1 or 2 or 4 or 8) || field.Offset < 0 || field.Offset + width > size
                || list.Count > 0 && list[^1].Item2 + list[^1].Item3 > field.Offset) return null;
            list.Add((field, field.Offset, width));
        }
        return list.Count > 0 ? list : null;
    }

    private static bool Rewrite(MethodAnalysisContext method, Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, Cpp2IL.Core.Graphs.Block block, int index,
        int size, List<(FieldAnalysisContext Field, int Offset, int Size)> fields, ref int serial)
    {
        // the straight line from the call on: its block, then on through blocks entered only from the one before (a call ends its block)
        var line = new List<(Cpp2IL.Core.Graphs.Block Block, Instruction Instruction)>();
        var current = block; var from = index + 1;
        for (var hop = 0; hop < 8; hop++)
        {
            for (var n = from; n < current.Instructions.Count; n++) line.Add((current, current.Instructions[n]));
            if (current.Successors is not [var next] || next.Predecessors.Count != 1 || next == graph.ExitBlock || ReferenceEquals(next, block)) break;
            current = next; from = 0;
        }
        Instruction? low = null, high = null; int start = 0, highAt = -1;
        for (var at = 0; at < line.Count && (low == null || high == null); at++)
        {
            var i = line[at].Instruction;
            if (i.IsCall || i.OpCode is OpCode.Return or OpCode.ConditionalJump or OpCode.IndirectJump) return false;
            if (i is { OpCode: OpCode.Move, Operands: [Register { Name: var slot }, Register { Name: "X0" }], NativeWriteSize: 8 } && low == null && Offset(slot, out var s))
            { low = i; start = s; continue; }
            if (i is { OpCode: OpCode.Move, Operands: [Register { Name: var slot2 }, Register { Name: "X1" }] } && high == null && low != null
                && Offset(slot2, out var s2) && s2 == start + 8 && i.NativeWriteSize == size - 8)
            { high = i; highAt = at; continue; }
            if (Writes(i, "X0") || Writes(i, "X1") || Reads(i, "X1")) return false;
        }
        if (low == null || high == null) return false;
        var after = line.Skip(highAt + 1).Select(p => p.Instruction).ToHashSet();
        // every other access of the rebuilt bytes: a whole-field read after both stores on that line
        var reads = new List<(Instruction Read, int Field)>();
        foreach (var b in graph.Blocks)
            foreach (var i in b.Instructions)
            {
                if (ReferenceEquals(i, low) || ReferenceEquals(i, high)) continue;
                for (var k = 0; k < i.Operands.Count; k++)
                {
                    var o = i.Operands[k];
                    var named = o is Register r ? r.Name : o is AddressOf { Target: Register ar } ? "&" + ar.Name : o is MemoryOperand { Base: Register mr } ? "[" + mr.Name : null;
                    if (named == null) continue;
                    var bare = named.TrimStart('&', '[');
                    if (!Offset(bare, out var off) || off + 8 <= start || off >= start + size) continue;
                    if (named != bare || k != 1 || i is not { OpCode: OpCode.Move, Operands: [Register, Register] } || !after.Contains(i)
                        || off < start || fields.FindIndex(f => f.Offset == off - start && f.Size == i.NativeReadSize) is var field && field < 0) return false;
                    reads.Add((i, field));
                }
            }
        if (reads.Count == 0) return false;
        var result = new Register(null, "pair_call_" + (serial++).ToString(CultureInfo.InvariantCulture));
        // the call keeps X0 as its destination (the call resolution and typing read it there); the copy names the struct
        var copy = new Instruction(serial++, OpCode.Move, result, new Register(null, "X0")) { NativeAddress = low.NativeAddress };
        foreach (var b in graph.Blocks)
        {
            var lowAt = b.Instructions.IndexOf(low);
            if (lowAt >= 0) b.Instructions[lowAt] = copy;
            b.Instructions.Remove(high);
        }
        foreach (var (read, field) in reads)
            read.SetOperand(1, new MemoryOperand(result, addend: fields[field].Offset));
        return true;
    }

    private static bool Writes(Instruction i, string name) => i.Destination is Register { Name: var d } && d == name;
    private static bool Reads(Instruction i, string name) => i.Operands.Skip(i.Destination != null ? 1 : 0).Any(o => o is Register { Name: var r } && r == name
        || o is MemoryOperand { Base: Register { Name: var b } } && b == name);

    private static bool Offset(string name, out int offset)
    {
        offset = 0;
        if (!name.StartsWith("stack_", System.StringComparison.Ordinal)) return false;
        var value = name.Substring(6); var negative = value.StartsWith("-", System.StringComparison.Ordinal);
        if (negative) value = value.Substring(1);
        if (!int.TryParse(value, NumberStyles.AllowHexSpecifier, CultureInfo.InvariantCulture, out var magnitude)) return false;
        offset = negative ? -magnitude : magnitude; return true;
    }
}
