using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) A loop counter clang keeps beside the induction (i = 0; ...; i += 1) has no typed source: it is defined only
// by integer constants, by itself +/- a constant, and by copies within that set - so type inference leaves it untyped and
// the IL makes it `object` (stloc of I4 into an O local). Such a set is an integer: Int32 when a step is a native 32-bit
// add, Int64 otherwise. Sets with any other definition stay untyped.
public static class CounterTypeRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var system = method.AppContext.SystemTypes;
        // (BDSP fork) x & 0xFFFFFFFF at 64 bits over a 32-bit integer is its zero-extension (a down-counter's start:
        // `n = (ulong)(uint)array.Length`): the conversion, not an I4 & I8 mix
        foreach (var and in graph.Instructions)
            if (and is { OpCode: OpCode.And, NativeArithmeticSize: 8, Operands: [LocalVariable wide, LocalVariable { Type.FullName: "System.Int32" or "System.UInt32" } narrow, Immediate { Value: 0xFFFFFFFFL }] }
                && wide.Type?.FullName is null or "System.Int64" or "System.UInt64")
            {
                and.OpCode = OpCode.NumericConvert;
                and.SetOperands(wide, wide.Type ?? system.SystemInt64Type, system.SystemUInt32Type, narrow);
                and.NativeArithmeticSize = 0;
                wide.Type ??= system.SystemInt64Type;
            }
        // (BDSP fork) a 32-bit and with all ones over a 64-bit integer is its truncation (`and w8, w8, #0xffffffff` after a
        // 64-bit length): the conversion, not an I8 & I4 mix
        foreach (var and in graph.Instructions)
            if (and is { OpCode: OpCode.And, Operands: [LocalVariable low, LocalVariable { Type.FullName: "System.Int64" or "System.UInt64" } full, Immediate { Value: 0xFFFFFFFFL or -1 }] }
                && (and.NativeArithmeticSize == 4 ? low.Type?.FullName is null or "System.Int32" or "System.UInt32" : low.Type?.FullName is "System.Int32" or "System.UInt32"))
            {
                var lowType = low.Type ?? system.SystemUInt32Type;
                and.OpCode = OpCode.NumericConvert;
                and.SetOperands(low, lowType, full.Type!, full);
                and.NativeArithmeticSize = 0;
                low.Type ??= lowType;
            }
        // ... and a 64-bit `x & 0xFFFFFFFF` over a 64-bit integer keeps its low half: (ulong)(uint)x
        foreach (var block in graph.Blocks)
        foreach (var and in block.Instructions.ToArray())
            if (and is { OpCode: OpCode.And, NativeArithmeticSize: 8, Operands: [LocalVariable kept, LocalVariable { Type.FullName: "System.Int64" or "System.UInt64" } whole, Immediate { Value: 0xFFFFFFFFL }] }
                && kept.Type?.FullName is null or "System.Int64" or "System.UInt64")
            {
                var name = "low_half_" + and.Index;
                var half = new LocalVariable(name, new Register(null, name), system.SystemUInt32Type);
                method.Locals.Add(half);
                block.Instructions.Insert(block.Instructions.IndexOf(and), new Instruction(and.Index, OpCode.NumericConvert, half, system.SystemUInt32Type, whole.Type!, whole));
                var keptType = kept.Type ?? whole.Type!;
                and.OpCode = OpCode.NumericConvert;
                and.SetOperands(kept, keptType, system.SystemUInt32Type, half);
                and.NativeArithmeticSize = 0;
                kept.Type ??= keptType;
            }
        var defs = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.ToList());
        var candidates = defs.Where(p => p.Key.Type == null && !method.ParameterLocals.Contains(p.Key)).Select(p => p.Key).ToHashSet();
        // drop any whose definitions are not constants / self-steps / copies of candidates, until stable
        bool Ok(Instruction d, LocalVariable l) => d switch
        {
            { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, Immediate { Value: >= int.MinValue and <= int.MaxValue }] } => true,
            { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, LocalVariable src] } => candidates.Contains(src),
            { OpCode: OpCode.Add or OpCode.Subtract, Operands: [_, LocalVariable src, Immediate { Value: >= -4096 and <= 4096 }] } => candidates.Contains(src),
            // (BDSP fork) a start converted from a typed integer (n = (ulong)(uint)len)
            { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext { FullName: "System.Int64" or "System.UInt64" or "System.Int32" or "System.UInt32" },
                TypeAnalysisContext, LocalVariable { Type.FullName: "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.UInt16" or "System.Byte" }] } => true,
            _ => false,
        };
        for (var removed = true; removed;)
        {
            removed = false;
            foreach (var l in candidates.ToList())
                if (!defs[l].All(d => Ok(d, l))) { candidates.Remove(l); removed = true; }
        }
        // a set must actually step (a pure constant/copy local is left to the normal typing)
        var count = 0;
        var parent = candidates.ToDictionary(c => c, c => c);
        LocalVariable Find(LocalVariable x) { while (!ReferenceEquals(parent[x], x)) x = parent[x] = parent[parent[x]]; return x; }
        foreach (var l in candidates)
            foreach (var d in defs[l])
                if (d.Operands.Count > 1 && d.Operands[1] is LocalVariable src && candidates.Contains(src)) parent[Find(l)] = Find(src);
        foreach (var set in candidates.GroupBy(Find))
        {
            var steps = set.SelectMany(l => defs[l]).Where(d => d.OpCode is OpCode.Add or OpCode.Subtract).ToList();
            if (steps.Count == 0)
            {
                // (BDSP fork) no step: a flag/value set only from integer constants (and copies) - `bool started = 0 / 1`. With at
                // least one non-zero constant it cannot be a null reference: Int32 (Int64 when a constant needs it)
                var constants = set.SelectMany(l => defs[l]).Where(d => d is { OpCode: OpCode.Move, Operands: [_, Immediate] })
                    .Select(d => ((Immediate)d.Operands[1]).Value).ToList();
                if (constants.Count == 0 || constants.All(v => v == 0)
                    || set.SelectMany(l => defs[l]).Any(d => d.OpCode == OpCode.NumericConvert)) continue;
                // a 64-bit native use (arithmetic or compare at 8 bytes) makes it Int64: `x = c ? 8 : 40; x - (ulong)n`
                var members = set.ToHashSet();
                var wideUse = graph.Instructions.Any(i => (i.NativeArithmeticSize == 8 || i.NativeComparisonSize == 8)
                    && i.Operands.Skip(i.Destination != null ? 1 : 0).Any(o => o is LocalVariable l && members.Contains(l)));
                var flagType = !wideUse && constants.All(v => v is >= int.MinValue and <= int.MaxValue)
                    ? method.AppContext.SystemTypes.SystemInt32Type : method.AppContext.SystemTypes.SystemInt64Type;
                foreach (var l in set) l.Type = flagType;
                count++;
                continue;
            }
            var type = steps.Any(s => s.NativeArithmeticSize == 4) ? method.AppContext.SystemTypes.SystemInt32Type : method.AppContext.SystemTypes.SystemInt64Type;
            // a converted start fixes the type (all such starts must agree)
            var seeds = set.SelectMany(l => defs[l]).Where(d => d.OpCode == OpCode.NumericConvert).Select(d => (TypeAnalysisContext)d.Operands[1]).ToList();
            if (seeds.Count > 0)
            {
                if (seeds.Any(t => t.FullName != seeds[0].FullName)) continue;
                type = seeds[0];
            }
            foreach (var l in set) l.Type = type;
            count++;
        }
        // (also when another pass typed the counter: InductionArrayAccessRecovery types its offset)
        // values computed from the newly typed counters (obj = i - 4) were untyped too: forward integer typing
        var integral = new HashSet<string> { "System.Int32", "System.Int64", "System.UInt32", "System.UInt64" };
        for (var grew = true; grew;)
        {
            grew = false;
            foreach (var d in graph.Instructions)
            {
                if (d.Destination is not LocalVariable { Type: null } dest || defs.GetValueOrDefault(dest)?.Count != 1) continue;
                TypeAnalysisContext? t = null; var ok = true;
                if (d.OpCode is OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.And or OpCode.Or or OpCode.Xor
                    or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned || d is { OpCode: OpCode.Move, Operands: [_, LocalVariable] })
                {
                    foreach (var o in d.Operands.Skip(1))
                    {
                        if (o is Immediate) continue;
                        // (BDSP fork) small integers are Int32 on the IL stack (ushort * int)
                        var ot = o is LocalVariable { Type: { } lt } ? (lt.IsEnumType ? lt.EnumUnderlyingType ?? lt : lt) : null;
                        if (ot?.FullName is "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16" or "System.Char" or "System.Boolean")
                            ot = method.AppContext.SystemTypes.SystemInt32Type;
                        if (ot != null && integral.Contains(ot.FullName) && (t == null || t.FullName == ot.FullName)) { t = ot; continue; }
                        ok = false; break;
                    }
                }
                else ok = false;
                // (BDSP fork) arithmetic on constants only (`4 - 4` left by folding): Int32, Int64 at a 64-bit native width
                if (ok && t == null && d.OpCode is OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.And or OpCode.Or or OpCode.Xor
                        or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned
                    && d.Operands.Skip(1).All(o => o is Immediate))
                    t = d.NativeArithmeticSize == 8 ? method.AppContext.SystemTypes.SystemInt64Type : method.AppContext.SystemTypes.SystemInt32Type;
                if (!ok || t == null) continue;
                dest.Type = t; grew = true;
            }
        }
        return count;
    }
}
