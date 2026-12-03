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
            // (gap-memory r10) a definition may copy a local that is itself one constant (mov w9, #0x50 earlier, k = x9 in the arm)
            long? ConstantOf(Instruction definition) => definition switch
            {
                { OpCode: OpCode.Move, Operands: [_, Immediate immediate] } => immediate.Value,
                { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] } when !ReferenceEquals(copied, selector) && !ReferenceEquals(copied, root)
                    && graph.Instructions.Where(i => ReferenceEquals(i.Destination, copied)).ToList() is [{ OpCode: OpCode.Move, Operands: [_, Immediate only] }]
                    && !method.ParameterLocals.Contains(copied) => only.Value,
                _ => null
            };
            if (selectorDefs.Count < 2) continue;
            if (selectorDefs.Any(d => ConstantOf(d) == null))
            {
                if (Shadow(method, graph, join, load, slot, width, root, selector, memory, owner, ref nextIndex)) count++;
                continue;
            }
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
            bool Clean(Instruction i) => i.OpCode is OpCode.Nop or OpCode.Jump
                || i.OpCode == OpCode.Move && i.Operands is [LocalVariable d, LocalVariable or Immediate] && !ReferenceEquals(d, root) && !ReferenceEquals(d, selector);
            // an arm: a predecessor that defines the selector once (a constant) and then only copies; or (gap-memory r10) a block
            // that merges arms itself (no definition of the selector, only copies, one successor): its own predecessors are the
            // arms - the selector then is a phi of constants under the select (`mov w8,#0x28; mov w9,#0x18 | mov w8,#0x30; mov
            // w9,#0x20` before one csel: FieldManager.AttributeEventSE picks the sound label of four)
            bool Collect(Block arm, Block target, int depth)
            {
                if (ReferenceEquals(arm, join) || ReferenceEquals(arm, target) || arm.Successors.Count != 1 || !ReferenceEquals(arm.Successors[0], target)) return false;
                var mine = arm.Instructions.Where(i => selectorDefs.Contains(i)).ToList();
                if (mine.Count == 0)
                {
                    if (depth >= 2 || arm.Predecessors.Count < 2 || arm.Predecessors.Distinct().Count() != arm.Predecessors.Count
                        || !arm.Instructions.All(Clean)) return false;
                    return arm.Predecessors.All(p => Collect(p, arm, depth + 1));
                }
                if (mine.Count != 1) return false;
                // after the selector's definition: only copies of locals / constants and the final jump (no call, no memory)
                var from = arm.Instructions.IndexOf(mine[0]);
                // (gap-typetail-b) and instance field reads (another selected load of this join, put here a moment ago)
                if (arm.Instructions.Skip(from + 1).Any(i => !(i.OpCode is OpCode.Nop or OpCode.Jump
                        || i.OpCode == OpCode.Move && i.Operands is [LocalVariable d, LocalVariable or Immediate] && !ReferenceEquals(d, root)
                        || InstanceFieldRead(i, selector, root)))) return false;
                var offset = ConstantOf(mine[0])!.Value + memory.Addend;
                if ((NestedFieldAccess.Find(owner, root, offset, width, method) ?? ReferenceSlot(owner, root, offset, width)) is not { } field) return false;
                arms.Add((arm, field));
                return true;
            }
            var collected = join.Predecessors.All(p => Collect(p, join, 0));
            if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_SELECTED_FIELD") == "1")
                System.Console.Error.WriteLine($"selected-field {method.FullName}: arms {arms.Count}/{join.Predecessors.Count} " + string.Join(",", join.Predecessors.Select(p => p.ID + ":" + p.Successors.Count)));
            if (!collected || arms.Count < 2) continue;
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

    // (gap-memory r10) The selector reaches the load through copies of other selector-like locals (clang tail-merged two selects:
    // `mov w8,#0x28; mov w9,#0x18` | `mov w8,#0x30; mov w9,#0x20`, then one csel and one `ldr x22, [x22, x8]` -
    // FieldManager.AttributeEventSE's four sound labels): every local in the selector's copy closure has only constant or
    // in-closure copy definitions. Each gets a shadow t_X holding the field it selects: `X = c` -> `t_X = root.field(c)` right
    // after it, `X = Y` -> `t_X = t_Y`; the load reads t_selector. Proven when the root has one definition that dominates every
    // constant definition (or is a parameter / this), and no path from any closure definition to the load calls, stores to
    // memory or returns (so the field's value read early is the value read at the load). Every selected field must exist with the
    // load's width and all of one type.
    private static bool Shadow(MethodAnalysisContext method, Graphs.ISILControlFlowGraph graph, Graphs.Block join, Instruction load, int slot,
        int width, LocalVariable root, LocalVariable selector, MemoryOperand memory, TypeAnalysisContext owner, ref int nextIndex)
    {
        var definitions = new Dictionary<LocalVariable, List<Instruction>>();
        foreach (var i in graph.Instructions)
            if (i.Destination is LocalVariable d) { if (!definitions.TryGetValue(d, out var l)) definitions[d] = l = []; l.Add(i); }
        var closure = new HashSet<LocalVariable>();
        var work = new Stack<LocalVariable>(); work.Push(selector);
        while (work.Count > 0)
        {
            var local = work.Pop();
            if (!closure.Add(local)) continue;
            if (closure.Count > 8 || method.ParameterLocals.Contains(local) || ReferenceEquals(local, root)
                || !definitions.TryGetValue(local, out var defs)) return false;
            foreach (var d in defs)
                if (d is { OpCode: OpCode.Move, Operands: [_, Immediate] }) continue;
                else if (d is { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] }) work.Push(copied);
                else return false;
        }
        var all = closure.SelectMany(l => definitions[l]).ToList();
        // the fields
        var fields = new Dictionary<Instruction, FieldReference>();
        TypeAnalysisContext? type = null;
        foreach (var d in all.Where(d => d.Operands[1] is Immediate))
        {
            var offset = ((Immediate)d.Operands[1]).Value + memory.Addend;
            if ((NestedFieldAccess.Find(owner, root, offset, width, method) ?? ReferenceSlot(owner, root, offset, width)) is not { } field) return false;
            if (type == null) type = field.Field.FieldType;
            else if (!TrivialConstructorRecovery.SameType(type, field.Field.FieldType)) return false;
            fields[d] = field;
        }
        if (type == null) return false;
        // the root: one dominating definition (or none: a parameter / this)
        var dominance = new DominatorInfo(graph);
        Graphs.Block? BlockOf(Instruction i) => graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(i));
        if (definitions.TryGetValue(root, out var rootDefs))
        {
            if (rootDefs.Count != 1 || BlockOf(rootDefs[0]) is not { } rootBlock) return false;
            foreach (var d in all)
            {
                if (BlockOf(d) is not { } db) return false;
                if (db == rootBlock ? db.Instructions.IndexOf(rootDefs[0]) > db.Instructions.IndexOf(d) : !dominance.Dominates(rootBlock, db)) return false;
            }
        }
        else if (!method.ParameterLocals.Contains(root) && !root.IsThis) return false;
        // no call, memory store or return on a path from a closure definition to the load
        bool Effect(Instruction i) => i.IsCall || i.OpCode is OpCode.Return or OpCode.IndirectCall or OpCode.IndirectJump or OpCode.Throw
            || i.OpCode == OpCode.Move && i.Operands.Count > 0 && i.Operands[0] is MemoryOperand or FieldReference or ArrayAccess;
        var reachesLoad = new HashSet<Graphs.Block>();
        var back = new Stack<Graphs.Block>(); back.Push(join);
        while (back.Count > 0) { var b = back.Pop(); if (reachesLoad.Add(b)) foreach (var p in b.Predecessors) back.Push(p); }
        var loadAt = join.Instructions.IndexOf(load);
        foreach (var d in all)
        {
            var db = BlockOf(d)!;
            var at = db.Instructions.IndexOf(d);
            // the rest of the definition's block (up to the load if it is the join and the load follows)
            var end = db == join && loadAt > at ? loadAt : db.Instructions.Count;
            if (db.Instructions.Skip(at + 1).Take(end - at - 1).Any(Effect)) return false;
            if (db == join && loadAt > at) continue;
            var seen = new HashSet<Graphs.Block>();
            var forward = new Stack<Graphs.Block>(db.Successors);
            while (forward.Count > 0)
            {
                var b = forward.Pop();
                if (!reachesLoad.Contains(b) || !seen.Add(b)) continue;
                var stop = b == join ? loadAt : b.Instructions.Count;
                if (b.Instructions.Take(stop).Any(Effect)) return false;
                if (b == join) continue;
                foreach (var s in b.Successors) forward.Push(s);
            }
        }
        // shadows
        var shadows = new Dictionary<LocalVariable, LocalVariable>();
        foreach (var l in closure)
        {
            var name = "selected_field_" + nextIndex++;
            var v = new LocalVariable(name, new Register(null, name), type);
            method.Locals.Add(v);
            shadows[l] = v;
        }
        foreach (var d in all)
        {
            var db = BlockOf(d)!;
            var shadow = shadows[(LocalVariable)d.Operands[0]];
            var copy = d.Operands[1] is Immediate
                ? new Instruction(nextIndex++, OpCode.Move, shadow, fields[d])
                : new Instruction(nextIndex++, OpCode.Move, shadow, shadows[(LocalVariable)d.Operands[1]]);
            db.Instructions.Insert(db.Instructions.IndexOf(d) + 1, copy);
        }
        load.SetOperand(slot, shadows[selector]);
        load.NativeReadSize = 0;
        if (slot == 1 && load.Operands[0] is LocalVariable { Type: null } loaded && !method.ParameterLocals.Contains(loaded)
            && graph.Instructions.Count(i => ReferenceEquals(i.Destination, loaded)) == 1)
            loaded.Type = type;
        return true;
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
