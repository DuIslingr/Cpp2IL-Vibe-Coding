using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) clang turns `return cond ? this._a : this._b;` into a select of the FIELD OFFSET and one load:
//   tst w1,#2; mov w8,#0x48; mov w9,#0x50; csel x8,x9,x8,eq; ldr x0,[x0,x8]
// Out of SSA that is k = 0x50 / k = 0x48 in the two arms and [base + k] in the join. When every definition of k is a
// constant, each predecessor of the join defines k exactly once and has the join as its only successor, and nothing
// in the join before the load writes memory, calls or changes the base, the load is the field at the arm's constant
// read at the end of each arm: t = base.fieldA / t = base.fieldB, and the join reads t. Every arm's field must have
// exactly the load's width and all the same type (t's type).
public static class SelectedFieldOffsetRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var count = 0;
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        foreach (var join in graph.Blocks.ToArray())
        foreach (var load in join.Instructions.ToArray())
        {
            int slot; int width;
            if (load is { OpCode: OpCode.Move, Operands: [LocalVariable, MemoryOperand], NativeReadSize: > 0 }) { slot = 1; width = load.NativeReadSize; }
            else if (load is { OpCode: OpCode.Return, Operands: [MemoryOperand] } && ReturnWidth(method) is > 0 and var w) { slot = 0; width = w; }
            else continue;
            if (load.Operands[slot] is not MemoryOperand { Base: LocalVariable root, Index: LocalVariable selector, Scale: 0 or 1 } memory
                || root.Type is null or SzArrayTypeAnalysisContext or RuntimeClassTypeAnalysisContext or PointerTypeAnalysisContext
                || ReferenceEquals(root, selector) || method.ParameterLocals.Contains(selector)) continue;
            var owner = root.Type is ByRefTypeAnalysisContext byref ? byref.ElementType : root.Type;
            if (owner is GenericParameterTypeAnalysisContext || owner.IsValueType && root.Type is not ByRefTypeAnalysisContext) continue;
            var selectorDefs = graph.Instructions.Where(i => ReferenceEquals(i.Destination, selector)).ToList();
            if (selectorDefs.Count < 2 || selectorDefs.Any(d => d is not { OpCode: OpCode.Move, Operands: [_, Immediate] })) continue;
            // nothing before the load in the join may define the selector or the root, write memory or call
            var at = join.Instructions.IndexOf(load);
            // (gap-typetail-b) or reads of instance fields into other locals (`x = this._controller; y = this[sel]`): a read reordered
            // before another read of the same storage-free kind changes nothing
            if (join.Instructions.Take(at).Any(i => i.OpCode != OpCode.Nop
                    && !(i.OpCode == OpCode.Move && i.Operands is [LocalVariable d, LocalVariable or Immediate]
                         && !ReferenceEquals(d, selector) && !ReferenceEquals(d, root))
                    && !InstanceFieldRead(i, selector, root))) continue;
            if (join.Predecessors.Count < 2 || join.Predecessors.Distinct().Count() != join.Predecessors.Count) continue;
            var arms = new List<(Block Block, FieldReference Field)>();
            foreach (var arm in join.Predecessors)
            {
                if (ReferenceEquals(arm, join) || arm.Successors.Count != 1 || !ReferenceEquals(arm.Successors[0], join)) break;
                var mine = arm.Instructions.Where(i => selectorDefs.Contains(i)).ToList();
                if (mine.Count != 1) break;
                // after the selector's definition: only copies of locals / constants and the final jump (no call, no memory)
                var from = arm.Instructions.IndexOf(mine[0]);
                // (gap-typetail-b) and instance field reads (another selected load of this join, put here a moment ago)
                if (arm.Instructions.Skip(from + 1).Any(i => !(i.OpCode is OpCode.Nop or OpCode.Jump
                        || i.OpCode == OpCode.Move && i.Operands is [LocalVariable d, LocalVariable or Immediate] && !ReferenceEquals(d, root)
                        || InstanceFieldRead(i, selector, root)))) break;
                var offset = ((Immediate)mine[0].Operands[1]).Value + memory.Addend;
                if ((NestedFieldAccess.Find(owner, root, offset, width, method) ?? ReferenceSlot(owner, root, offset, width)) is not { } field) break;
                arms.Add((arm, field));
            }
            if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_SELECTED_FIELD") == "1")
                System.Console.Error.WriteLine($"selected-field {method.FullName}: arms {arms.Count}/{join.Predecessors.Count} " + string.Join(",", join.Predecessors.Select(p => p.ID + ":" + p.Successors.Count)));
            if (arms.Count != join.Predecessors.Count) continue;
            var type = arms[0].Field.Field.FieldType;
            if (arms.Any(a => !TrivialConstructorRecovery.SameType(a.Field.Field.FieldType, type))) continue;
            var name = "selected_field_" + nextIndex;
            var value = new LocalVariable(name, new Register(null, name), type);
            method.Locals.Add(value);
            foreach (var (arm, field) in arms)
            {
                var insert = arm.Instructions.Count > 0 && arm.Instructions[^1].OpCode == OpCode.Jump ? arm.Instructions.Count - 1 : arm.Instructions.Count;
                arm.Instructions.Insert(insert, new Instruction(nextIndex++, OpCode.Move, value, field));
            }
            load.SetOperand(slot, value);
            load.NativeReadSize = 0;
            if (slot == 1 && load.Operands[0] is LocalVariable { Type: null } loaded && !method.ParameterLocals.Contains(loaded)
                && graph.Instructions.Count(i => ReferenceEquals(i.Destination, loaded)) == 1)
                loaded.Type = type;
            count++;
        }
        if (count > 0) DeadCodeEliminator.Run(method);
        return count;
    }

    // a reference-typed field of a (non-generic) class at exactly this offset, read whole (NestedFieldAccess leaves the
    // object's own reference slots to the metadata lookup)
    // (gap-typetail-b: internal - TypeTailBRecovery.SelectedFieldsAcrossBlocks uses the same slot rule)
    internal static FieldReference? ReferenceSlot(TypeAnalysisContext owner, LocalVariable root, long offset, int width)
    {
        if (width != 8 || owner.IsValueType || owner is GenericInstanceTypeAnalysisContext || owner.HasAnyGenericParameters()) return null;
        var found = new List<FieldAnalysisContext>();
        for (var type = owner; type != null; type = type.BaseType)
        {
            if (type is GenericInstanceTypeAnalysisContext || type.GenericParameters.Count > 0) return null;
            found.AddRange(type.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0
                && f.BackingData?.FieldOffset == offset));
        }
        return found is [{ FieldType.IsValueType: false } only] && only.FieldType is not GenericParameterTypeAnalysisContext
            ? new FieldReference(only, root, (int)offset) : null;
    }

    // (gap-typetail-b) `d = local.f` (an instance field, no memory write, no call) into neither the selector nor the root
    private static bool InstanceFieldRead(Instruction i, LocalVariable selector, LocalVariable root)
        => i is { OpCode: OpCode.Move, NativeReadSize: >= 0, Operands: [LocalVariable d, FieldReference { Local: not null } f] }
           && f.RequiresReceiver && !ReferenceEquals(d, selector) && !ReferenceEquals(d, root);

    // the width of a value returned in X0/W0/S0/D0: a reference is a pointer; a scalar its own size; anything else 0
    // (gap-typetail-b: also 1 / 2 - `return c ? this.b1 : this.b2` of byte fields reads ldrb w0, the field's own width)
    private static int ReturnWidth(MethodAnalysisContext method)
    {
        var type = method.ReturnType;
        if (type.FullName == "System.Void" || type is GenericParameterTypeAnalysisContext) return 0;
        if (!type.IsValueType) return 8;
        var scalar = type.IsEnumType ? type.EnumUnderlyingType : type;
        if (scalar == null || !TypeSizes.IsScalarValueType(scalar)) return 0;
        var size = TypeSizes.UnboxedSize(scalar, 8);
        return size is 1 or 2 or 4 or 8 ? (int)size : 0;
    }
}
