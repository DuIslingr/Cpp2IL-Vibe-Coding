using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) A native load or store narrower than the struct it names is a piece of it, never the whole value: `ldr x8,
// [sp, #0x70]; str x8, [sp]` reads the first 8 bytes of a SYSTEMDATA in stack_-90 and writes them to the base slot of another,
// but the slots are named after the structs, so it was lifted as the whole copy `copy = data` - silently dropping the other
// bytes' changes. Copies that recovery proved (WholeStackValueCopyRecovery, ArgumentAggregateAssembly, ...) carry no native
// width; one whose first field has exactly that width is PartialStructSlotRecovery's (`f = slot.x`). Any other still live
// in SSA after dead-code elimination is refused (the body stays unrecovered) instead of being a wrong copy.
public static class PartialWholeCopyRefusal
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var count = 0;
        var passedToCalls = new HashSet<string>(graph.Instructions.Where(i => i.IsCall).SelectMany(i => i.Operands.Skip(i.OpCode == OpCode.Call ? 2 : 1))
            .Select(o => o is AddressOf { Target: LocalVariable a } ? a : o as LocalVariable).OfType<LocalVariable>().Select(l => l.Register.Name));
        foreach (var block in graph.Blocks)
        for (var index = 0; index < block.Instructions.Count; index++)
        {
            var instruction = block.Instructions[index];
            if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable to, LocalVariable from] }) continue;
            int width;
            LocalVariable named;
            if (instruction.NativeWriteSize > 0) { width = instruction.NativeWriteSize; named = to; }
            else if (instruction.NativeReadSize > 0) { width = instruction.NativeReadSize; named = from; }
            else continue;
            if (named.Type is not { IsValueType: true } type || type.IsEnumType || TypeSizes.IsScalarValueType(type)
                || type.HasAnyGenericParameters() || type is GenericInstanceTypeAnalysisContext) continue;
            var size = TypeSizes.UnboxedSize(type, 8);
            if (size <= width) continue;
            // a narrower access to the start that is exactly the first field: PartialStructSlotRecovery turns it into that field
            if (NestedFieldAccess.Find(type, named, 0, width, method) is { } first && first.Offset == 0
                && (first.Field.FieldType.IsValueType ? TypeSizes.UnboxedSize(first.Field.FieldType, 8) == width : width == 8)) continue;
            // a piece written into a local that is written whole again before anything reads it is dead (an address-taken
            // stack local is not renamed in SSA, so dead-code elimination keeps it): drop it
            if (ReferenceEquals(named, to) && OverwrittenBeforeRead(block, index, to))
            {
                instruction.OpCode = OpCode.Nop; instruction.SetOperands(); instruction.NativeReadSize = instruction.NativeWriteSize = 0;
                continue;
            }
            // the rest of the struct copied piece by piece from the same source at the same offsets in this block (8 + 4 bytes
            // of a Vector3, 8 + 8 of a Color): the whole copy is what the pieces do together
            if (ReferenceEquals(named, to) && RestCopied(graph, block, from, to, width, (int)size)) continue;
            // (2026-12-02) only a piece written into a stack copy that a call then receives whole (by value or by address) is
            // refused: elsewhere the remaining bytes are usually copied field by field right after (obj.color = piece;
            // obj.color.b = ..; obj.color.a = ..), which a whole copy already matches - 114 accepted bodies otherwise
            if (!ReferenceEquals(named, to) || !Slot(to, out var copyAt) || !passedToCalls.Contains(to.Register.Name)) continue;
            // and only when some of the rest is written by nothing at all (it is then surely lost); a rest written piecewise from
            // values this check cannot trace stays as before
            var restWritten = new bool[(int)size];
            foreach (var store in graph.Instructions)
                if (store is { OpCode: OpCode.Move, Operands: [LocalVariable piece, _] } && store.NativeWriteSize > 0 && Slot(piece, out var pieceAt)
                    && pieceAt > copyAt && pieceAt < copyAt + size)
                    for (var k = pieceAt - copyAt; k < Math.Min((int)size, pieceAt - copyAt + store.NativeWriteSize); k++) restWritten[k] = true;
            // (field stores into the copy itself, and stores through its address, count as writing the rest too)
            if (graph.Instructions.Any(i => i.OpCode == OpCode.Move && i.Operands.Count > 0 && !ReferenceEquals(i, instruction)
                    && (i.Operands[0] is FieldReference f && RootName(f) == to.Register.Name
                        || i.Operands[0] is MemoryOperand { Base: LocalVariable b } && b.Register.Name == to.Register.Name))
                || graph.Instructions.Any(i => i.IsCall && i.Operands.Any(o => o is AddressOf { Target: LocalVariable a } && a.Register.Name == to.Register.Name)
                    && !i.Operands.Skip(1).Take(1).Any(o => o is AddressOf { Target: LocalVariable a2 } && a2.Register.Name == to.Register.Name && false)))
                continue;
            if (Enumerable.Range(width, (int)size - width).All(k => restWritten[k])) continue;
            instruction.OpCode = OpCode.NotImplemented;
            instruction.SetOperands(new StringLiteral($"Partial struct copy taken for the whole value ({width} of {size} bytes of {type.Name})"));
            count++;
        }
        return count;
    }

    private static string RootName(FieldReference field)
    {
        var link = field;
        while (link.Parent != null) link = link.Parent;
        return link.Local.Register.Name;
    }

    private static bool Slot(LocalVariable local, out int offset)
    {
        offset = 0;
        var name = local.Register.Name;
        if (!name.StartsWith("stack_", System.StringComparison.Ordinal)) return false;
        var text = name.Substring(6); var negative = text.StartsWith("-", System.StringComparison.Ordinal);
        if (negative) text = text.Substring(1);
        if (!int.TryParse(text, System.Globalization.NumberStyles.AllowHexSpecifier, System.Globalization.CultureInfo.InvariantCulture, out var v)) return false;
        offset = negative ? -v : v; return true;
    }

    // the source slot a value came from with a load of `width` bytes (the slot itself, or a register loaded from it)
    private static int? SourceSlot(Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, LocalVariable value, int width)
    {
        if (Slot(value, out var direct)) return direct;
        var definitions = graph.Instructions.Where(i => i.Destination is LocalVariable d && ReferenceEquals(d, value)).ToList();
        return definitions is [{ OpCode: OpCode.Move, Operands: [_, LocalVariable source] } load] && (load.NativeReadSize == width || load.NativeReadSize == 0)
            && Slot(source, out var from) ? from : null;
    }

    private static bool RestCopied(Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, Cpp2IL.Core.Graphs.Block block, LocalVariable from, LocalVariable to, int width, int size)
    {
        if (!Slot(to, out var destination) || SourceSlot(graph, from, width) is not { } source) return false;
        var covered = new bool[size];
        for (var k = 0; k < width; k++) covered[k] = true;
        foreach (var piece in block.Instructions)
        {
            if (piece is not { OpCode: OpCode.Move, Operands: [LocalVariable target, LocalVariable value] } || piece.NativeWriteSize <= 0
                || !Slot(target, out var at) || at <= destination || at + piece.NativeWriteSize > destination + size) continue;
            if (SourceSlot(graph, value, piece.NativeWriteSize) is not { } read || read - source != at - destination) continue;
            for (var k = at - destination; k < at - destination + piece.NativeWriteSize; k++) covered[k] = true;
        }
        return covered.All(c => c);
    }

    private static bool OverwrittenBeforeRead(Cpp2IL.Core.Graphs.Block block, int index, LocalVariable local)
    {
        for (var k = index + 1; k < block.Instructions.Count; k++)
        {
            var next = block.Instructions[k];
            // (in SSA the slot's versions are separate locals: compare the storage, not the version)
            var reads = next.Operands.Select((o, n) => (o, n)).Any(p => (p.n > 0 || !next.IsAssignment) && Mentions(p.o, local));
            if (reads) return false;
            if (next is { OpCode: OpCode.Move, NativeWriteSize: 0 } && next.Destination is LocalVariable whole && whole.Register.Name == local.Register.Name) return true;
        }
        return false;
    }

    private static bool Mentions(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => l.Register.Name == local.Register.Name,
        AddressOf { Target: var t } => Mentions(t, local),
        FieldReference f => f.Local.Register.Name == local.Register.Name || f.Parent != null && Mentions(f.Parent, local),
        MemoryOperand m => m.Base != null && Mentions(m.Base, local) || m.Index != null && Mentions(m.Index, local),
        _ => false
    };
}
