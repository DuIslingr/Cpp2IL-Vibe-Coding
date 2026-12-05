using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-battleui r2) `cond ? this._a : this._b` read by offset: clang selects the FIELD OFFSET (`csel x20, x12, x11, gt` of
// 0x28 / 0x30) and reads `ldr x1, [x19, x20]` - possibly far away, inside a loop (BUISituationParam.Initialize: arrow sprite
// _upArrow / _downArrow; BUIPokeBallList.PreparaNext: _nextButton / _prevButton). Out of SSA the offset is a local whose every
// write is one of two constants; each names a field of the object's class of the read's width. The read is split at the use:
// `d = I == c1 ? obj.f1 : obj.f2` as two blocks meeting again - the same read, made where it was, of the field the offset names.
public static class FieldSelectLoadSplit
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } cfg || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var count = 0;
        for (var guard = 0; guard < 16; guard++)
        {
            var found = false;
            foreach (var block in cfg.Blocks.ToArray())
            {
                for (var k = 0; k < block.Instructions.Count && !found; k++)
                {
                    var load = block.Instructions[k];
                    if (load is not { OpCode: OpCode.Move, NativeReadSize: > 0 and var width, Operands: [LocalVariable destination,
                            MemoryOperand { Base: LocalVariable owner, Index: LocalVariable offsetLocal, Scale: 0 or 1, Addend: 0 }] }
                        || ReferenceEquals(destination, offsetLocal) || ReferenceEquals(destination, owner)
                        || owner.Type is not { IsValueType: false } ownerType || ownerType is PointerTypeAnalysisContext
                        || Constants(cfg, offsetLocal) is not [var first, var second]
                        || FieldAt(ownerType, first, width) is null || FieldAt(ownerType, second, width) is null) continue;
                    Split(method, cfg, block, k, destination, owner, offsetLocal, first, second, width);
                    found = true;
                    count++;
                }
                if (found) break;
            }
            if (!found) break;
        }
        if (count > 0) MetadataResolver.ResolveFieldOffsets(method);
        return count;
    }

    // every write of the local is `Move local, constant` (or a copy of a local whose writes are): the distinct constants, else null
    private static long[]? Constants(ISILControlFlowGraph cfg, LocalVariable local)
    {
        var values = new HashSet<long>();
        var seen = new HashSet<LocalVariable>();
        var work = new Stack<LocalVariable>();
        work.Push(local);
        while (work.Count > 0)
        {
            var current = work.Pop();
            if (!seen.Add(current) || seen.Count > 16) { if (seen.Count > 16) return null; continue; }
            var writes = cfg.Instructions.Where(i => ReferenceEquals(i.Destination, current) || i.ImplicitDefinition is Register r && r.Name == current.Register.Name).ToList();
            if (writes.Count == 0) return null;
            foreach (var write in writes)
            {
                if (write is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: var value and > 0 and < 0x10000 }] }) values.Add(value);
                else if (write is { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, LocalVariable copied] }) work.Push(copied);
                else return null;
            }
        }
        // the address of the local must not escape either (a write through it would be another value)
        if (cfg.Instructions.Any(i => i.Operands.Any(o => o is AddressOf { Target: LocalVariable t } && seen.Contains(t)))) return null;
        return values.OrderBy(v => v).ToArray();
    }

    // the one instance field at that offset of the class (or a base), of the read's width
    private static FieldAnalysisContext? FieldAt(TypeAnalysisContext type, long offset, int width)
    {
        if (GenericInstanceFieldLayout.FindInheritedFieldAtOffset(type, offset, width) is { } generic) return generic;
        FieldAnalysisContext? found = null;
        for (var level = type is GenericInstanceTypeAnalysisContext g ? g.GenericType : type; level != null; level = level.BaseType)
        {
            if (level.GenericParameters.Count > 0) return null;
            foreach (var field in level.Fields)
            {
                if (field.IsStatic || (field.Attributes & System.Reflection.FieldAttributes.Literal) != 0 || field.BackingData?.FieldOffset != offset) continue;
                if (found != null) return null;
                found = field;
            }
        }
        if (found == null) return null;
        var size = found.FieldType.IsValueType ? TypeSizes.UnboxedSize(found.FieldType, 8) : 8;
        return size == width ? found : null;
    }

    private static void Split(MethodAnalysisContext method, ISILControlFlowGraph cfg, Block block, int k, LocalVariable destination,
        LocalVariable owner, LocalVariable offsetLocal, long first, long second, int width)
    {
        var load = block.Instructions[k];
        var nextId = cfg.Blocks.Max(b => b.ID) + 1;
        var nextIndex = cfg.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        var address = load.NativeAddress;
        var test = new LocalVariable("field_select_" + nextIndex, new Register(null, "field_select_" + nextIndex), method.AppContext.SystemTypes.SystemBooleanType);
        method.Locals.Add(test);

        var join = new Block { ID = nextId++, Instructions = block.Instructions.Skip(k + 1).ToList(), Successors = block.Successors.ToList() };
        foreach (var successor in join.Successors)
            for (var p = 0; p < successor.Predecessors.Count; p++)
                if (ReferenceEquals(successor.Predecessors[p], block)) successor.Predecessors[p] = join;
        // a join that ends without a branch of its own falls through to the old successor: make it explicit
        if (join.Instructions.LastOrDefault() is not { OpCode: OpCode.Jump or OpCode.ConditionalJump or OpCode.Return or OpCode.IndirectJump or OpCode.Throw }
            && join.Successors is [var only])
            join.Instructions.Add(new Instruction(nextIndex++, OpCode.Jump, only) { NativeAddress = address });

        Block Arm(long offset)
        {
            var arm = new Block
            {
                ID = nextId++,
                Instructions =
                [
                    new Instruction(nextIndex++, OpCode.Move, destination, new MemoryOperand(owner, addend: offset)) { NativeAddress = address, NativeReadSize = width },
                    new Instruction(nextIndex++, OpCode.Jump, join) { NativeAddress = address },
                ],
                Predecessors = [block], Successors = [join],
            };
            join.Predecessors.Add(arm);
            return arm;
        }
        var firstArm = Arm(first);
        var secondArm = Arm(second);

        block.Instructions.RemoveRange(k, block.Instructions.Count - k);
        block.Instructions.Add(new Instruction(nextIndex++, OpCode.CheckEqual, test, offsetLocal, new Immediate(first)) { NativeAddress = address });
        block.Instructions.Add(new Instruction(nextIndex++, OpCode.ConditionalJump, firstArm, test) { NativeAddress = address });
        block.Successors = [firstArm, secondArm];
        cfg.Blocks.AddRange([firstArm, secondArm, join]);
        foreach (var changed in new[] { block, firstArm, secondArm, join }) changed.CalculateBlockType();
    }
}
