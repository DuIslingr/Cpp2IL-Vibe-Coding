using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-verify r8) A 9..16-byte struct argument passed in X[n]:X[n+1] that Arm64HfaRecovery rebuilt field by field from the two
// registers (S = default; S.f = (T)(X[n+h] >> 8k) ...), where both registers were read from ONE struct local L of the argument's
// type in the call's block - X[n] its first 8 bytes, X[n+1] the bytes from offset 8 - with nothing writing L or taking its address
// between those reads and the call (KinomiWork.PlantKinomi: grow's fields set, set_selfPlant(&grow), then `ldp x1, x2, [sp]`;
// SetGrow(placeIndex, grow)). Every field of S is then the same bytes of L: S = L. The field rebuild is dropped, and with it the
// read of L's first 8 bytes into an integer (a struct IL cannot store into an integer local: "stores V into a I8 local").
// Anything else (a root that is not such a read, a store into S from elsewhere, L touched in between) is left as it was.
public static class PairArgumentWholeLocal
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var count = 0;
        var reads = new List<Instruction>();
        var chains = new List<Instruction>();
        foreach (var block in graph.Blocks)
        for (var c = 0; c < block.Instructions.Count; c++)
        {
            var call = block.Instructions[c];
            if (!call.IsCall) continue;
            foreach (var operand in call.Operands.Skip(1).ToList())
            {
                if (operand is not LocalVariable { Register.Name: var storageName, Type: { IsValueType: true, IsEnumType: false } type } storage
                    || !storageName.StartsWith("pair_arg_", System.StringComparison.Ordinal)
                    || TypeSizes.UnboxedSize(type, 8) is var size && size is not (> 8 and <= 16)) continue;
                if (TryCollapse(block, c, storage, type, (int)size, reads, chains)) count++;
            }
        }
        if (count == 0) return 0;
        DeadCodeEliminator.Run(graph);
        // the unpacking chains (conversions, shifts, the float bit cast) and the halves' reads, once the field rebuild is gone, when
        // nothing reads what they define (DCE keeps loads and these chains here)
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var dead in chains.Concat(reads))
                if (dead.OpCode != OpCode.Nop && dead.Destination is LocalVariable defined
                    && !graph.Instructions.Any(i => !ReferenceEquals(i, dead) && i.Operands.Skip(ReferenceEquals(i.Destination, defined) && i.Operands.Count > 0
                        && ReferenceEquals(i.Operands[0], defined) ? 1 : 0).Any(o => Mentions(o, defined))))
                { dead.OpCode = OpCode.Nop; dead.SetOperands(); changed = true; }
        }
        return count;
    }

    private static bool TryCollapse(Graphs.Block block, int callIndex, LocalVariable storage, TypeAnalysisContext type, int size, List<Instruction> reads, List<Instruction> chains)
    {
        var list = block.Instructions;
        // S = default(T), then only field stores into S up to the call
        var init = -1;
        var stores = new List<Instruction>();
        for (var k = callIndex - 1; k >= 0; k--)
        {
            var i = list[k];
            if (i is { OpCode: OpCode.Move, Operands: [LocalVariable d, DefaultStructValue] } && ReferenceEquals(d, storage)) { init = k; break; }
            if (i.OpCode == OpCode.Move && i.Operands.Count == 2 && Into(i.Operands[0], storage) && !Mentions(i.Operands[1], storage)) { stores.Add(i); continue; }
            if (i.Operands.Any(o => Mentions(o, storage)) || ReferenceEquals(i.Destination, storage)) return false;
        }
        if (init < 0 || stores.Count == 0) return false;
        // each stored value: a chain of single in-block definitions (conversions, unsigned shifts, the float bit cast) ending at a read
        // of L's first 8 bytes (low) or of the bytes from L + 8 (high)
        LocalVariable? whole = null;
        var roots = new List<int>();
        var traced = new List<Instruction>();
        int LastDefinition(LocalVariable l, int before)
        {
            for (var k = before - 1; k > init; k--) if (ReferenceEquals(list[k].Destination, l)) return k;
            return -1;
        }
        bool Trace(IOperand value, int at, int depth)
        {
            if (depth > 8 || value is not LocalVariable local) return false;
            var d = LastDefinition(local, at);
            if (d < 0)
            {
                // the reads may sit before S's initialisation in the block
                for (var k = init - 1; k >= 0; k--) if (ReferenceEquals(list[k].Destination, local)) { d = k; break; }
                if (d < 0) return false;
            }
            var def = list[d];
            if (def.OpCode is OpCode.NumericConvert or OpCode.ShiftRightUnsigned or OpCode.Call) traced.Add(def);
            switch (def)
            {
                case { OpCode: OpCode.NumericConvert, Operands: [_, _, _, var from] }: return Trace(from, d, depth + 1);
                case { OpCode: OpCode.ShiftRightUnsigned, Operands: [_, var from, Immediate { Value: > 0 and < 64 and var s }] } when s % 8 == 0:
                    return Trace(from, d, depth + 1);
                case { OpCode: OpCode.Call, Operands: [MethodAnalysisContext { Name: "Int32BitsToSingle" }, _, var from] }: return Trace(from, d, depth + 1);
                case { OpCode: OpCode.Move, NativeReadSize: 8, Operands: [_, LocalVariable { Type: { } lt } l] }
                    when !ReferenceEquals(l, storage) && TrivialConstructorRecovery.SameType(lt, type):
                    if (whole != null && !ReferenceEquals(whole, l)) return false;
                    whole = l; roots.Add(d); return true;
                case { OpCode: OpCode.Move, NativeReadSize: > 0 and var width, Operands: [_, var high] } when width >= size - 8 && HighBase(high) is { Type: { } ht } hl
                    && !ReferenceEquals(hl, storage) && TrivialConstructorRecovery.SameType(ht, type):
                    if (whole != null && !ReferenceEquals(whole, hl)) return false;
                    whole = hl; roots.Add(d); return true;
                default: return false;
            }
        }
        foreach (var store in stores)
            if (!Trace(store.Operands[1], list.IndexOf(store), 0)) return false;
        if (whole == null || roots.Count == 0) return false;
        // both halves read; nothing between the first read and the call writes L or takes its address
        var first = roots.Min();
        for (var k = first + 1; k < callIndex; k++)
        {
            var i = list[k];
            if (i.OpCode is OpCode.IndirectCall or OpCode.IndirectJump || ReferenceEquals(i.Destination, whole)
                || i.Destination != null && Into(i.Destination, whole) || i.Operands.Any(o => o is AddressOf a && Mentions(a.Target, whole))) return false;
        }
        if (!roots.Any(r => list[r].Operands[1] is LocalVariable) || !roots.Any(r => list[r].Operands[1] is not LocalVariable)) return false;
        list[init].SetOperand(1, whole);
        foreach (var store in stores) { store.OpCode = OpCode.Nop; store.SetOperands(); }
        reads.AddRange(roots.Distinct().Select(r => list[r]));
        chains.AddRange(traced);
        return true;
    }

    // the struct local whose bytes from offset 8 the operand reads ([L + 8] or the field of L at offset 8)
    private static LocalVariable? HighBase(IOperand operand) => operand switch
    {
        MemoryOperand { Base: LocalVariable l, Index: null, Addend: 8 } => l,
        FieldReference { Parent: null, Local: { } l, Offset: 8 } => l,
        _ => null
    };

    // a write into the local's own storage (a field of it or its memory)
    private static bool Into(IOperand target, LocalVariable local) => target switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        FieldReference f => Root(f) is { } r && ReferenceEquals(r, local),
        MemoryOperand { Base: LocalVariable b } => ReferenceEquals(b, local),
        _ => false
    };

    private static LocalVariable? Root(FieldReference f)
    {
        var current = f;
        for (var depth = 0; current.Parent != null && depth < 8; depth++) current = current.Parent;
        return current.Local;
    }

    private static bool Mentions(IOperand? operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Mentions(f.Parent, local),
        MemoryOperand m => Mentions(m.Base, local) || Mentions(m.Index, local),
        AddressOf a => Mentions(a.Target, local),
        ArrayAccess a => Mentions(a.Array, local) || Mentions(a.Index, local),
        _ => false
    };
}
