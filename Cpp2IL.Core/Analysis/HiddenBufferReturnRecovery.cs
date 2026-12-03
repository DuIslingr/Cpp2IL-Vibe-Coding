using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) A struct returned through the caller's buffer (X8, AAPCS64 indirect result) is whatever the method wrote into that
// buffer; X0 at the RET is not part of the result. The lifted RET still returns X0, which recovery sets to the value when it
// proves one (a copied struct, *ref); otherwise X0 is just the last call's leftover (StatueItemData.ToSaveData returned
// Vector2Int.get_y's int; "returns I4 from a V method"). When the returned local is not of the return type and the method
// writes the buffer (its fields or the whole value), the method returns the buffer.
public static class HiddenBufferReturnRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.ReturnType is not { IsValueType: true } returned || returned.IsEnumType) return 0;
        var buffer = method.Locals.FirstOrDefault(l => l.IsReturnBuffer);
        if (buffer == null || buffer.Type == null || !TrivialConstructorRecovery.SameType(buffer.Type, returned) && buffer.Type.FullName != returned.FullName) return 0;
        bool IsBuffer(LocalVariable? l) => l != null && (l.IsReturnBuffer || ReferenceEquals(l, buffer) || l.Register.Name == buffer.Register.Name && l.Name == buffer.Name);
        // (the buffer's uses may be other LocalVariable instances of the same storage: compare the flag, not the instance)
        // (a field store's target is its operand 0; Destination does not report field references)
        var written = graph.Instructions.Any(i => i.OpCode == OpCode.Move && i.Operands.Count > 0 && i.Operands[0] is FieldReference f && IsBuffer(Root(f))
            || i.Destination is LocalVariable l && IsBuffer(l)
            || i.Destination is MemoryOperand { Base: LocalVariable b } && IsBuffer(b)
            || i.IsCall && i.Operands.Any(o => o is AddressOf { Target: LocalVariable a } && IsBuffer(a)));
        if (!written) return 0;
        buffer = graph.Instructions.Select(i => i.OpCode == OpCode.Move && i.Operands.Count > 0 && i.Operands[0] is FieldReference f ? Root(f) : i.Destination as LocalVariable)
            .FirstOrDefault(IsBuffer) ?? buffer;
        var count = 0;
        foreach (var ret in graph.Instructions.Where(i => i.OpCode == OpCode.Return))
        {
            if (ret.Operands is not [LocalVariable value] || IsBuffer(value)) continue;
            // a value of another type, or one typed only by this return: the result of a call that returns something else
            var definitions = graph.Instructions.Where(i => ReferenceEquals(i.Destination, value)).ToArray();
            var leftover = value.Type == null || !TrivialConstructorRecovery.SameType(value.Type, returned)
                || definitions.Length > 0 && definitions.All(d => d.IsCall && d.Operands[0] is MethodAnalysisContext callee
                    && !TrivialConstructorRecovery.SameType(callee.ReturnType, returned))
                // (gap-dispatch r4) a value integer arithmetic made is no struct: an address left in X0 (`ldr x9, [x0, #0xfc]!`
                // walks x0 to this._motionTimingData before copying it into the buffer: BOPokemon.GetMotionTimingData returned
                // `this + 252`, verify "add: O + I4")
                || definitions.Length > 0 && definitions.All(d => d.OpCode is OpCode.Add or OpCode.Subtract or OpCode.Multiply
                    or OpCode.And or OpCode.Or or OpCode.Xor or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned
                    or OpCode.Not or OpCode.Negate)
                // (gap-typetail r5) the out-of-SSA copies of X0 at a join: every definition copies a local of ANOTHER known type
                // (FieldObjWork.Get: the call's _FIELDOBJ_SAVE on the copy path, a bool on the zero path) - no value of the
                // return type ever reaches it
                || definitions.Length > 0 && definitions.All(d => d is { OpCode: OpCode.Move, Operands: [_, LocalVariable { Type: { } copiedType }] }
                    && !TrivialConstructorRecovery.SameType(copiedType, returned) && copiedType.FullName != returned.FullName);
            if (!leftover) continue;
            // the leftover was typed by this return only: give it back its own type
            if (value.Type != null && TrivialConstructorRecovery.SameType(value.Type, returned) && definitions.Length > 0
                && definitions[0].Operands[0] is MethodAnalysisContext producer
                && definitions.All(d => d.Operands[0] is MethodAnalysisContext c && TrivialConstructorRecovery.SameType(c.ReturnType, producer.ReturnType)))
                value.Type = producer.ReturnType;
            var arithmetic = definitions.Length > 0 && definitions.All(d => d.OpCode is OpCode.Add or OpCode.Subtract or OpCode.Multiply
                or OpCode.And or OpCode.Or or OpCode.Xor or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned
                or OpCode.Not or OpCode.Negate);
            ret.SetOperands(buffer);
            // an arithmetic leftover nothing else reads: gone (it was only the stale X0; as an address it is not even valid IL)
            if (arithmetic && !graph.Instructions.Any(i => !definitions.Contains(i) && i.Operands.Any(o => ReferenceEquals(o, value)
                    || o is MemoryOperand { Base: var b } && ReferenceEquals(b, value))))
                foreach (var definition in definitions) { definition.OpCode = OpCode.Nop; definition.SetOperands(); }
            // (gap-typetail r5) the copies of X0 that only carried the stale value to this return: each copy of a local of another
            // type whose written local is not read again on any path before it is redefined (the join's bool local was given
            // the _FIELDOBJ_SAVE call result on one path - "stores V into a I4 local")
            if (!arithmetic)
            {
                var pending = new Queue<Instruction>(definitions);
                var seen = new HashSet<Instruction>();
                while (pending.TryDequeue(out var copy))
                {
                    if (!seen.Add(copy) || copy is not { OpCode: OpCode.Move, Operands: [LocalVariable copyTarget, LocalVariable { Type: { } copiedType } copied] }
                        || copyTarget.Type is not { } writtenType || TrivialConstructorRecovery.SameType(writtenType, copiedType)
                        && !ReferenceEquals(copyTarget, value) || graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(copy)) is not { } home
                        || !DeadAfter(home, home.Instructions.IndexOf(copy), copyTarget)) continue;
                    copy.OpCode = OpCode.Nop; copy.SetOperands();
                    // the copied local's own copy into it may now be dead in turn
                    foreach (var source in graph.Instructions.Where(i => i is { OpCode: OpCode.Move, Operands: [LocalVariable w, LocalVariable] } && ReferenceEquals(w, copied)))
                        pending.Enqueue(source);
                }
            }
            buffer.IsReturn = true;
            count++;
        }
        return count;
    }

    // no path from just after (block, index) reads `local` before writing it again
    private static bool DeadAfter(Cpp2IL.Core.Graphs.Block start, int index, LocalVariable local)
    {
        static bool Mentions(IOperand operand, LocalVariable local) => operand switch
        {
            LocalVariable l => ReferenceEquals(l, local),
            MemoryOperand m => m.Base is { } b && Mentions(b, local) || m.Index is { } x && Mentions(x, local),
            FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Mentions(f.Parent, local),
            AddressOf a => Mentions(a.Target, local),
            ArrayAccess a => ReferenceEquals(a.Array, local) || Mentions(a.Index, local),
            ArrayLength a => ReferenceEquals(a.Array, local),
            _ => false,
        };
        var work = new Stack<(Cpp2IL.Core.Graphs.Block Block, int From)>();
        var visited = new HashSet<Cpp2IL.Core.Graphs.Block>();
        work.Push((start, index + 1));
        while (work.TryPop(out var item))
        {
            var (block, from) = item;
            var killed = false;
            for (var k = from; k < block.Instructions.Count; k++)
            {
                var i = block.Instructions[k];
                var writes = ReferenceEquals(i.Destination, local);
                for (var o = 0; o < i.Operands.Count; o++)
                {
                    if (o == 0 && writes && i.Operands[0] is LocalVariable) continue;
                    if (Mentions(i.Operands[o], local)) return false;
                }
                if (writes) { killed = true; break; }
            }
            if (killed) continue;
            foreach (var next in block.Successors)
                if (visited.Add(next)) work.Push((next, 0));
        }
        return true;
    }

    private static LocalVariable Root(FieldReference field)
    {
        var link = field;
        while (link.Parent != null) link = link.Parent;
        return link.Local;
    }
}
