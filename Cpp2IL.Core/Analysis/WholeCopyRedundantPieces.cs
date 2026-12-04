using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-memory r18, e2e boot: EmissionColorChanger.get_Item) A struct field selected by a switch and returned: each case reads the
// field in register pieces (ldp x8, x9, [this, #off]; ldr s10, [this, #off + 0x10]) and the join stores them into the return
// buffer. The first piece became a whole copy `w = this._morningProp` (typed as the struct, so in IL a copy of all of it), the
// others stayed piece stores next to it (`rb.intensity = s`, `[rb + 8] = x9`). When the block stores `D = W` whole and, in the
// same block, pieces `D.f = L` / `[D + k] = L` where, on EVERY definition of W (`W = obj.F`), L's definition in the same block
// reads exactly those bytes of the same obj.F (`L = obj.F.f`, or `[obj + off(F) + k]` of that width) with nothing between the two
// reads writing memory or calling, the piece stores write what the whole copy writes: they go. Anything else stays.
public static class WholeCopyRedundantPieces
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var defs = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.ToList());
        var homes = new Dictionary<Instruction, Block>();
        foreach (var block in graph.Blocks) foreach (var instruction in block.Instructions) homes[instruction] = block;
        var count = 0;
        foreach (var block in graph.Blocks)
        foreach (var whole in block.Instructions.ToArray())
        {
            if (whole is not { OpCode: OpCode.Move, Operands: [LocalVariable { Type: { IsValueType: true, IsEnumType: false } structType } destination, LocalVariable source] }
                || TypeSizes.IsScalarValueType(structType) || !TrivialConstructorRecovery.SameType(source.Type ?? structType, structType)
                || !defs.TryGetValue(source, out var sourceDefs) || sourceDefs.Count == 0) continue;
            // every definition of W: a read of a struct field of exactly the struct's type, with no parent chain
            var reads = new List<(Instruction Definition, FieldReference Field)>();
            foreach (var d in sourceDefs)
                if (d is { OpCode: OpCode.Move, Operands: [_, FieldReference { Parent: null } f] } && TrivialConstructorRecovery.SameType(f.Field.FieldType, structType)
                    && homes.ContainsKey(d)) reads.Add((d, f));
            if (reads.Count != sourceDefs.Count) continue;
            // the piece stores into D in this block
            foreach (var piece in block.Instructions.ToArray())
            {
                if (ReferenceEquals(piece, whole) || piece.OpCode != OpCode.Move || piece.Operands.Count != 2 || piece.Operands[1] is not LocalVariable value) continue;
                long at; int width;
                if (piece.Operands[0] is FieldReference { Parent: null, Local: var pl } pf && ReferenceEquals(pl, destination) && !pf.Field.IsStatic)
                { at = pf.Offset; width = Width(pf.Field.FieldType); }
                else if (piece.Operands[0] is MemoryOperand { Base: LocalVariable mb, Index: null } pm && ReferenceEquals(mb, destination) && piece.NativeWriteSize > 0)
                { at = pm.Addend; width = piece.NativeWriteSize; }
                else continue;
                if (width <= 0 || !defs.TryGetValue(value, out var valueDefs) || valueDefs.Count != reads.Count) continue;
                var ok = true;
                foreach (var (definition, field) in reads)
                {
                    var home = homes[definition];
                    // L's definition in the same block as this W definition, reading the same bytes of the same field
                    var mine = valueDefs.Where(v => homes.TryGetValue(v, out var vh) && ReferenceEquals(vh, home)).ToList();
                    if (mine is not [var valueDefinition] || !SameBytes(valueDefinition, field, at, width) || !Quiet(home, definition, valueDefinition))
                    { ok = false; break; }
                }
                if (!ok) continue;
                // a piece stored BEFORE the whole copy is overwritten by it - unless D is read in between (that read sees the piece)
                int p = block.Instructions.IndexOf(piece), w = block.Instructions.IndexOf(whole);
                if (p < w && block.Instructions.Skip(p + 1).Take(w - p - 1).Any(x => x.Operands.Skip(x.Destination != null ? 1 : 0).Any(o => Mentions(o, destination))
                        || x.Operands.Count > 0 && x.Destination == null && Mentions(x.Operands[0], destination))) continue;
                piece.OpCode = OpCode.Nop; piece.SetOperands(); piece.NativeWriteSize = 0; piece.NativeReadSize = 0;
                count++;
            }
        }
        if (count > 0) DeadCodeEliminator.Run(method);
        return count;
    }

    private static bool Mentions(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        MemoryOperand m => m.Base is { } b && Mentions(b, local) || m.Index is { } x && Mentions(x, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Mentions(f.Parent, local),
        AddressOf a => Mentions(a.Target, local),
        ArrayAccess a => ReferenceEquals(a.Array, local) || Mentions(a.Index, local),
        _ => false,
    };

    private static int Width(TypeAnalysisContext type)
        => !type.IsValueType ? 8 : (int)TypeSizes.UnboxedSize(type.IsEnumType ? type.EnumUnderlyingType ?? type : type, 8);

    // the read takes bytes [at, at + width) of field F of the same object
    private static bool SameBytes(Instruction read, FieldReference field, long at, int width)
    {
        if (read is { OpCode: OpCode.Move, Operands: [_, FieldReference { Parent: { } parent } inner] }
            && parent.Parent == null && ReferenceEquals(parent.Field, field.Field) && ReferenceEquals(parent.Local, field.Local)
            && inner.Offset == at && Width(inner.Field.FieldType) == width) return true;
        return read is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: LocalVariable b, Index: null } m] }
            && ReferenceEquals(b, field.Local) && m.Addend == field.Offset + at && read.NativeReadSize == width;
    }

    // nothing between the two reads writes memory, a field or calls
    private static bool Quiet(Block block, Instruction a, Instruction b)
    {
        int i = block.Instructions.IndexOf(a), j = block.Instructions.IndexOf(b);
        if (i < 0 || j < 0) return false;
        for (var k = System.Math.Min(i, j) + 1; k < System.Math.Max(i, j); k++)
        {
            var x = block.Instructions[k];
            if (x.IsCall || x.OpCode is OpCode.IndirectCall or OpCode.Invalid or OpCode.NotImplemented) return false;
            if (x.Operands.Count > 0 && x.Operands[0] is MemoryOperand or FieldReference or ArrayAccess && x.Destination == null) return false;
        }
        return true;
    }
}
