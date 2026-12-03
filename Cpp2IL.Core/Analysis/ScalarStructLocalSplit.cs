using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-rejects r9) One register holding a small struct on one path and a plain scalar on another: ItemInfo.count inlined as
// `_isDummy ? _dummyCount : PlayerWork.GetItem(_workNo).Count` keeps w0 = _dummyCount or x0 = GetItem's SaveItem (X0:X1) and
// reads the low word after the join. Out of SSA that is one SaveItem local the int is stored into (verify: stores I4 into a
// V:SaveItem local). When every read of the local is its offset-0 field (or a read of another field nothing uses), the joined
// value IS that field: a new scalar local takes each scalar write, and after each struct write the struct's field; the field
// reads read it. Only a field of the scalars' exact type, filling the bytes the scalar writes.
public static class ScalarStructLocalSplit
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        var count = 0;
        var candidates = graph.Instructions.Where(i => i.Destination is LocalVariable { Type: { IsValueType: true, IsEnumType: false } t }
                && !TypeSizes.IsScalarValueType(t) && !t.HasAnyGenericParameters())
            .Select(i => (LocalVariable)i.Destination!).Distinct().ToList();
        foreach (var local in candidates)
        {
            if (method.ParameterLocals.Contains(local)) continue;
            var type = local.Type!;
            var fields = type.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0).ToList();
            if (fields.Where(f => f.Offset == 0).ToList() is not [var first]) continue;
            var firstType = first.FieldType.IsEnumType ? first.FieldType.EnumUnderlyingType : first.FieldType;
            if (firstType == null || !firstType.IsValueType || !TypeSizes.IsScalarValueType(firstType)
                || firstType.FullName is "System.Single" or "System.Double") continue;
            var writes = graph.Instructions.Where(i => ReferenceEquals(i.Destination, local)).ToList();
            var scalarWrites = new List<Instruction>(); var structWrites = new List<Instruction>(); var ok = true;
            foreach (var write in writes)
            {
                var written = write switch
                {
                    { OpCode: OpCode.Move, Operands: [_, LocalVariable { Type: var t }] } => t,
                    { OpCode: OpCode.Move, Operands: [_, FieldReference f] } => f.Field.FieldType,
                    { OpCode: OpCode.Move, Operands: [_, Immediate] } => first.FieldType,
                    { OpCode: OpCode.Call, Operands: [MethodAnalysisContext callee, ..] } => callee.ReturnType,
                    _ => null
                };
                if (written == null) { ok = false; break; }
                if (TrivialConstructorRecovery.SameType(written, type)) structWrites.Add(write);
                else if (written.FullName == first.FieldType.FullName || written.FullName == firstType.FullName) scalarWrites.Add(write);
                else { ok = false; break; }
            }
            if (!ok || scalarWrites.Count == 0 || structWrites.Count == 0) continue;
            // every read: first.field, or another field into a local nothing reads
            var firstReads = new List<(Instruction Instruction, int Slot)>();
            foreach (var instruction in graph.Instructions)
            {
                for (var slot = 0; slot < instruction.Operands.Count && ok; slot++)
                {
                    var operand = instruction.Operands[slot];
                    if (slot == (instruction.OpCode == OpCode.Call ? 1 : 0) && ReferenceEquals(operand, instruction.Destination)
                        && ReferenceEquals(operand, local)) continue;
                    if (!Mentions(operand, local)) continue;
                    if (operand is FieldReference { Parent: null } read && ReferenceEquals(read.Local, local) && read.Offset == 0
                        && ReferenceEquals(read.Field, first) && (slot != 0 || instruction.Destination == null || instruction.OpCode == OpCode.Call))
                    { firstReads.Add((instruction, slot)); continue; }
                    if (operand is FieldReference { Parent: null } other && ReferenceEquals(other.Local, local) && slot == 1
                        && instruction is { OpCode: OpCode.Move, Destination: LocalVariable sink } && Dead(graph, sink, 0)) continue;
                    ok = false;
                }
                if (!ok) break;
            }
            if (!ok || firstReads.Count == 0) continue;
            var name = "split_first_" + nextIndex;
            var split = new LocalVariable(name, new Register(null, name), first.FieldType);
            method.Locals.Add(split);
            foreach (var write in scalarWrites) write.SetOperand(0, split);
            foreach (var write in structWrites)
            {
                var home = graph.Blocks.First(b => b.Instructions.Contains(write));
                home.Instructions.Insert(home.Instructions.IndexOf(write) + 1,
                    new Instruction(nextIndex++, OpCode.Move, split, new FieldReference(first, local, 0)));
            }
            foreach (var (instruction, slot) in firstReads) instruction.SetOperand(slot, split);
            count++;
        }
        if (count > 0) DeadCodeEliminator.Run(method);
        return count;
    }

    // nothing observable reads it: every reader is a pure register operation (copy, conversion, bit/arithmetic op) into a local
    // that is itself dead (the packed upper-half projections of the X0:X1 pair nobody uses)
    private static bool Dead(Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, LocalVariable local, int depth)
    {
        if (depth > 6) return false;
        foreach (var i in graph.Instructions)
        {
            if (!i.Operands.Where((o, k) => !(k == (i.OpCode == OpCode.Call ? 1 : 0) && ReferenceEquals(o, i.Destination))).Any(o => Mentions(o, local))) continue;
            if (i.OpCode is not (OpCode.Move or OpCode.NumericConvert or OpCode.And or OpCode.Or or OpCode.Xor or OpCode.ShiftLeft
                    or OpCode.ShiftRight or OpCode.ShiftRightUnsigned or OpCode.Add or OpCode.Subtract or OpCode.Not)
                || i.Destination is not LocalVariable next || ReferenceEquals(next, local)
                || i.Operands.Skip(1).Any(o => o is not (LocalVariable or Immediate or TypeAnalysisContext)) || !Dead(graph, next, depth + 1)) return false;
        }
        return true;
    }

    private static bool Mentions(IOperand o, LocalVariable l) => o switch
    {
        LocalVariable v => ReferenceEquals(v, l),
        AddressOf a => Mentions(a.Target, l),
        MemoryOperand m => m.Base != null && Mentions(m.Base, l) || m.Index != null && Mentions(m.Index, l),
        FieldReference f => ReferenceEquals(f.Local, l) || f.Parent != null && Mentions(f.Parent, l),
        ArrayAccess a => ReferenceEquals(a.Array, l) || Mentions(a.Index, l),
        ArrayLength a => ReferenceEquals(a.Array, l),
        _ => false
    };
}
