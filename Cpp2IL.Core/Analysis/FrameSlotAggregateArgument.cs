using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// (BDSP gap-classmeta r7) A struct argument whose register halves / float lanes are read straight from one frame region S right
/// before the call: `ldp s0, s1, [sp]; ldp s2, s3, [sp, #8]; blr set_color` after `Color..ctor(&amp;sp, ..)` built the colour there, or
/// `ldp x1, x2, [sp]` after `Decimal.TryParse(.., out d)` wrote it. The lane slots S+k are separate frame names to SSA, never
/// written themselves (only through S's address), so each lane read the stale zero of `stp xzr, xzr` or nothing at all (a lane
/// "unassigned", and the colour's r and b silently 0). When every lane comes from S + its own offset, and no slot inside the
/// region is written directly except as the zero half of a zero pair over S, nor addressed, the argument is the whole slot S.
/// Its type is proven after typing (<see cref="Check"/>): the slot's local must have the argument's type, else the body is refused.
/// </summary>
public static class FrameSlotAggregateArgument
{
    private static readonly ConditionalWeakTable<Instruction, TypeAnalysisContext> WholeReads = new();

    public static void Register(Instruction wholeRead, TypeAnalysisContext type) => WholeReads.AddOrUpdate(wholeRead, type);

    internal static bool TrySlot(string name, out long offset)
    {
        offset = 0;
        if (!name.StartsWith("stack_", System.StringComparison.Ordinal)) return false;
        var text = name.Substring(6); var negative = text.StartsWith('-');
        if (!long.TryParse(negative ? text.Substring(1) : text, System.Globalization.NumberStyles.AllowHexSpecifier,
                System.Globalization.CultureInfo.InvariantCulture, out offset)) return false;
        if (negative) offset = -offset;
        return true;
    }

    private static string? NameOf(IOperand operand) => operand switch
    {
        Register r => r.Name,
        LocalVariable l => l.Register.Name,
        _ => null
    };

    private static bool Zero(Instruction i) => i is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 } or Register { Name: "XZR" or "WZR" }] };

    /// <summary>The region [S, S + size) is one value: inner slots never addressed and written directly only by zeros in a block that
    /// zeroes S too, with no call between the two (the zero-initialisation of the whole: `stp xzr, xzr` / `str xzr; str wzr`); S itself
    /// written directly only by zeros or whole default values.</summary>
    internal static bool WholeRegion(ISILControlFlowGraph graph, long start, long size)
    {
        static bool ZeroOfStart(Instruction i, long start) => i.Destination is { } d && NameOf(d) is { } n && TrySlot(n, out var o) && o == start
            && (Zero(i) || i is { OpCode: OpCode.Move, Operands: [_, DefaultStructValue] });
        foreach (var block in graph.Blocks)
        for (var k = 0; k < block.Instructions.Count; k++)
        {
            var i = block.Instructions[k];
            if (i.Destination is { } d && NameOf(d) is { } n && TrySlot(n, out var o) && o >= start && o < start + size && i.OpCode != OpCode.Phi)
            {
                if (o == start)
                {
                    if (!Zero(i) && i is not { OpCode: OpCode.Move, Operands: [_, DefaultStructValue] }) return false;
                }
                else
                {
                    if (!Zero(i)) return false;
                    var paired = false;
                    for (var j = k; j >= 0 && !paired; j--)
                    {
                        if (j < k && block.Instructions[j].IsCall) break;
                        paired = ZeroOfStart(block.Instructions[j], start);
                    }
                    for (var j = k + 1; j < block.Instructions.Count && !paired; j++)
                    {
                        if (block.Instructions[j].IsCall) break;
                        paired = ZeroOfStart(block.Instructions[j], start);
                    }
                    if (!paired) return false;
                }
            }
            foreach (var operand in i.Operands)
                if (operand is AddressOf { Target: var t } && NameOf(t) is { } a && TrySlot(a, out var ao) && ao > start && ao < start + size)
                    return false;
        }
        return true;
    }

    /// <summary>SSA form: every lane operand a local defined once by a plain read of the frame slot S + its offset (same S, in the
    /// call's block, no call between the read and the call): the local of S that the first lane read, else null.</summary>
    public static LocalVariable? WholeHfa(ISILControlFlowGraph graph, Block block, Instruction call, IReadOnlyList<(IOperand Raw, long Offset)> lanes, long size)
    {
        if (lanes.Count < 2) return null;
        var callAt = block.Instructions.IndexOf(call);
        LocalVariable? start = null; long startOffset = 0;
        foreach (var (raw, offset) in lanes)
        {
            if (raw is not LocalVariable lane) return null;
            var at = -1;
            for (var k = callAt - 1; k >= 0; k--)
            {
                var i = block.Instructions[k];
                if (i.IsCall) return null;
                if (ReferenceEquals(i.Destination, lane)) { at = k; break; }
            }
            if (at < 0 || graph.Instructions.Count(i => ReferenceEquals(i.Destination, lane)) != 1) return null;
            if (block.Instructions[at] is not { OpCode: OpCode.Move, Operands: [_, LocalVariable slot] } || !TrySlot(slot.Register.Name, out var slotOffset))
                return null;
            if (offset == 0) { start = slot; startOffset = slotOffset; }
            else if (start == null || slotOffset != startOffset + offset) return null;
        }
        return start != null && WholeRegion(graph, startOffset, size) ? start : null;
    }

    // after typing: each whole frame-slot argument read has the argument's struct type, else the body is refused
    public static int Check(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var count = 0;
        foreach (var i in graph.Instructions)
        {
            if (!WholeReads.TryGetValue(i, out var type) || i.OpCode != OpCode.Move) continue;
            if (i.Operands is [_, LocalVariable { Type: { } local }] && TrivialConstructorRecovery.SameType(local, type)) continue;
            // (2026-12-04 gap-boot r2) or a field of that type which StackFieldRecovery proved the slot to be (a returned tuple's Item2)
            if (i.Operands is [_, FieldReference { Field.FieldType: { } fieldType }] && TrivialConstructorRecovery.SameType(fieldType, type)) continue;
            i.OpCode = OpCode.NotImplemented;
            i.SetOperands(new StringLiteral($"Frame slot aggregate argument not proven a {type.Name}: {(i.Operands.Count > 1 ? i.Operands[1] : null)}"));
            count++;
        }
        return count;
    }
}
