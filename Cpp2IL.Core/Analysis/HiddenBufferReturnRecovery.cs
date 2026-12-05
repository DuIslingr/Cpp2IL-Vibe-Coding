using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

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
        if (ForwardedBuffer(method, graph, returned) is var forwarded and > 0) return forwarded;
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
        // (2026-12-04 gap-boot) a returned join of copies, some of the buffer (or a value of the return type) and some of a stale X0 of
        // another kind (PlayerWork.<SetWarp>g__GetLocationWork: the default arm zeroes the buffer and leaves X0 = the closure ref):
        // the stale copies carry the buffer instead - the result is the buffer on every path
        foreach (var ret in graph.Instructions.Where(i => i.OpCode == OpCode.Return).ToList())
        {
            if (ret.Operands is not [LocalVariable joined] || IsBuffer(joined) || joined.ParameterIndex >= 0 || method.ParameterLocals.Contains(joined)) continue;
            var copies = graph.Instructions.Where(i => ReferenceEquals(i.Destination, joined)).ToArray();
            if (copies.Length < 2 || copies.Any(c => c is not { OpCode: OpCode.Move, Operands: [_, LocalVariable { Type: not null }] })) continue;
            bool Struct(LocalVariable l) => IsBuffer(l) || TrivialConstructorRecovery.SameType(l.Type!, returned) || l.Type!.FullName == returned.FullName;
            // (2026-12-04 gap-boot r2) or of a local nothing defines (X0 after the GC write barrier, which is gone as a key function:
            // TradeSelectPokeModel.SettingBoxPokeData - typed the return type only by this join)
            bool Undefined(LocalVariable l) => !IsBuffer(l) && !l.IsThis && !method.ParameterLocals.Contains(l)
                && !graph.Instructions.Any(i => ReferenceEquals(i.Destination, l));
            var stale = copies.Where(c => Undefined((LocalVariable)c.Operands[1]) || !Struct((LocalVariable)c.Operands[1])
                && ((LocalVariable)c.Operands[1]).Type is { IsValueType: false } or ByRefTypeAnalysisContext or PointerTypeAnalysisContext).ToList();
            if (stale.Count == 0 || copies.Any(c => !stale.Contains(c) && !Struct((LocalVariable)c.Operands[1]))) continue;
            // (gap-boot r2) every copy stale: the return is the buffer itself, as it is at the return (the method returns through X8,
            // written above, never through X0; a copy of the buffer at the copies' places would snapshot it before its fields are set)
            if (stale.Count == copies.Length) { ret.SetOperand(0, buffer); count++; continue; }
            foreach (var copy in stale) { copy.SetOperand(1, buffer); count++; }
        }
        foreach (var ret in graph.Instructions.Where(i => i.OpCode == OpCode.Return))
        {
            // (gap-verify r3) a constant left in X0 at the RET (TransitionParams.Factory: `mov w0, #0`-style leftovers, "returns I4
            // from a V method"): never the struct - the buffer, which the method writes, is the result
            if (ret.Operands is [Immediate])
            {
                ret.SetOperands(buffer);
                buffer.IsReturn = true;
                count++;
                continue;
            }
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
                // (gap-memory r9) nothing defines it at all (the last call before the RET was the write barrier, removed as a key
                // function: RELARIVE_POKE_OPTION.Factory returned an unassigned local) and it is no parameter
                // (gap-verify r3) only defined from constants / runtime handles (FastMath.Reflection: X0 kept the Mathf class
                // pointer from the class-init check; the local was typed Matrix4x4 by this return alone): never a struct value
                || definitions.Length > 0 && value.ParameterIndex < 0 && !method.ParameterLocals.Contains(value)
                   && definitions.All(d => d is { OpCode: OpCode.Move, Operands: [_, Immediate or TypeAnalysisContext or MethodAnalysisContext] }
                       // (gap-battleui r4) or the address of a local (ShakeParam.Factory: X0 = &frame Vector3, the ctor's receiver)
                       || d is { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: LocalVariable }] })
                || definitions.Length == 0 && value.ParameterIndex < 0 && !value.IsThis && !method.ParameterLocals.Contains(value)
                // (gap-memory r9 / gap-typetail r5) only copies of values of another known type: the out-of-SSA copies of X0 at a
                // join (ShadowCastObject.Factory: a loop's last call's ShadowCastingMode; FieldObjWork.Get: the call's
                // _FIELDOBJ_SAVE on one path, a bool on the other) - no value of the return type ever reaches it
                || definitions.Length > 0 && value.ParameterIndex < 0 && !method.ParameterLocals.Contains(value)
                   && definitions.All(d => d is { OpCode: OpCode.Move, Operands: [_, LocalVariable { Type: { } source }] }
                       && !TrivialConstructorRecovery.SameType(source, returned) && source.FullName != returned.FullName);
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
            // (gap-memory r9 / gap-typetail r5) the copies that only carried the stale X0 to this return go (a value of another type
            // in a local typed as the struct, or in the join's bool local, is invalid IL - "stores I4 into a V local", "stores V
            // into a I4 local"): a copy into the leftover itself, then on back through the copies into its sources whose types
            // differ from what they copy - each only when its written local is not read again on any path before it is
            // redefined (a leftover nothing reads at all qualifies everywhere)
            {
                var pending = new Queue<Instruction>(definitions.Where(d => d.OpCode == OpCode.Move));
                var seen = new HashSet<Instruction>();
                while (pending.TryDequeue(out var copy))
                {
                    if (!seen.Add(copy) || copy is not { OpCode: OpCode.Move, Operands: [LocalVariable copyTarget, var copiedOperand] }) continue;
                    if (!ReferenceEquals(copyTarget, value)
                        && (copiedOperand is not LocalVariable { Type: { } copiedType } || copyTarget.Type is not { } writtenType
                            || TrivialConstructorRecovery.SameType(writtenType, copiedType))) continue;
                    if (graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(copy)) is not { } home
                        || !DeadAfter(home, home.Instructions.IndexOf(copy), copyTarget)) continue;
                    copy.OpCode = OpCode.Nop; copy.SetOperands();
                    // the copied local's own copies into it may now be dead in turn
                    if (copiedOperand is LocalVariable copied)
                        foreach (var source in graph.Instructions.Where(i => i is { OpCode: OpCode.Move, Operands: [LocalVariable w, LocalVariable] } && ReferenceEquals(w, copied)))
                            pending.Enqueue(source);
                }
            }
            buffer.IsReturn = true;
            count++;
        }
        return count;
    }

    // (gap-verify r6) the caller's buffer handed on: `mov x21, x8 ... mov x8, x21; bl Native(..)` - the method's X8 is the X8 of a
    // call returning the same > 16-byte struct, so the callee writes the result straight into the caller's buffer and the method
    // never writes it itself (PiaPluginTransport.*.Send/Receive: `r = SendNative(..); handle.Free(); return r;` returned
    // &handle, the X0 of Free - "returns M from a V method"). When no instruction writes the buffer, exactly one call returns
    // the return type (its result a register value, defined there only, not written again), that call is on every path to every
    // return, and each return carries something else (an address, a value of another type, nothing defines it): the call's
    // result is what every return returns.
    private static int ForwardedBuffer(MethodAnalysisContext method, Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, TypeAnalysisContext returned)
    {
        if (TypeSizes.UnboxedSize(returned, 8) <= 16) return 0;
        var buffer = method.Locals.FirstOrDefault(l => l.IsReturnBuffer);
        if (buffer != null && graph.Instructions.Any(i => i.Operands.Any(o => o is LocalVariable l && (l.IsReturnBuffer || ReferenceEquals(l, buffer))
                || o is FieldReference f && Root(f).IsReturnBuffer || o is AddressOf { Target: LocalVariable a } && a.IsReturnBuffer
                || o is MemoryOperand { Base: LocalVariable b } && b.IsReturnBuffer))) return 0;
        var producers = graph.Instructions.Where(i => i.OpCode == OpCode.Call && i.Operands.Count > 1 && i.Operands[0] is MethodAnalysisContext callee
            && TrivialConstructorRecovery.SameType(callee.ReturnType, returned)).ToList();
        if (producers is not [var producer] || producer.Operands[1] is not LocalVariable result || result.Register.Name?.StartsWith("stack_") == true
            || graph.Instructions.Count(i => ReferenceEquals(i.Destination, result)) != 1) return 0;
        var returns = graph.Instructions.Where(i => i.OpCode == OpCode.Return).ToList();
        if (returns.Count == 0) return 0;
        foreach (var ret in returns)
        {
            if (ret.Operands is not [var carried]) return 0;
            if (carried is LocalVariable l && (ReferenceEquals(l, result) || l.Type != null && TrivialConstructorRecovery.SameType(l.Type, returned)
                    && graph.Instructions.Any(i => ReferenceEquals(i.Destination, l)))) return 0;
            if (carried is not (AddressOf or LocalVariable or Immediate)) return 0;
        }
        // the producer on every path from the entry to each return
        var home = graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(producer));
        if (home == null) return 0;
        var reach = new HashSet<Cpp2IL.Core.Graphs.Block>();
        var work = new Stack<Cpp2IL.Core.Graphs.Block>();
        work.Push(graph.EntryBlock);
        while (work.TryPop(out var b))
        {
            if (ReferenceEquals(b, home) || !reach.Add(b)) continue;
            foreach (var n in b.Successors) work.Push(n);
        }
        if (returns.Any(r => graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(r)) is not { } rb || reach.Contains(rb)
            || ReferenceEquals(rb, home) && rb.Instructions.IndexOf(r) < rb.Instructions.IndexOf(producer))) return 0;
        foreach (var ret in returns) ret.SetOperands(result);
        result.IsReturn = true;
        return returns.Count;
    }

    // no path from just after (block, index) reads `local` before writing it again
    internal static bool DeadAfter(Cpp2IL.Core.Graphs.Block start, int index, LocalVariable local)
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
