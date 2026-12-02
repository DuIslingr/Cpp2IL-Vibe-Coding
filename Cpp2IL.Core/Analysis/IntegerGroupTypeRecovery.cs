using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) Out of SSA a loop counter is a GROUP of locals - `i = 4 - 4` before the loop, `t = off - 4` in the body,
// `i = t` on the back edge - and none of them has a single definition, so LateScalarTypeRecovery leaves them untyped and
// the IL generator gives them `object` (verify: "stores I4 into a O local"). A group of untyped locals joined by copies
// and arithmetic is typed as an integer when:
//   - every definition of every member is an immediate, a copy of a member, or Add/Subtract of members, immediates and
//     locals of an integral type, all with the same native arithmetic width (W -> UInt32, X -> Int64, as LateScalar does);
//   - at least one definition is such arithmetic (a group of bare immediates may be null references);
//   - every use of a member is as a plain value in a copy, integer arithmetic, a comparison, a numeric conversion or an
//     array index - never an address, a memory base, a field receiver, a call argument or a return value.
// Then the group's values are integers computed the way the native code computes them; only their IL storage changes.
public static class IntegerGroupTypeRecovery
{
    private static bool Integral(TypeAnalysisContext? type) => type?.FullName is
        "System.SByte" or "System.Byte" or "System.Int16" or "System.UInt16" or "System.Char"
        or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64";

    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var instructions = graph.Instructions.ToArray();
        var untyped = instructions.Select(i => i.Destination).OfType<LocalVariable>()
            .Where(l => l.Type == null && !method.ParameterLocals.Contains(l)).ToHashSet();
        if (untyped.Count == 0) return 0;
        var defs = instructions.Where(i => i.Destination is LocalVariable l && untyped.Contains(l))
            .GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.ToList());
        // a destination written implicitly (a call's second result register...) is not a plain value
        var implicitWrites = instructions.Where(i => i.ImplicitDefinition != null)
            .Select(i => (i.ImplicitDefinition!.Value.Number, i.ImplicitDefinition.Value.Name)).ToHashSet();
        var parent = new Dictionary<LocalVariable, LocalVariable>();
        LocalVariable Find(LocalVariable l) { while (parent.TryGetValue(l, out var p) && !ReferenceEquals(p, l)) l = p; return l; }
        void Union(LocalVariable a, LocalVariable b) { parent.TryAdd(a, a); parent.TryAdd(b, b); var (x, y) = (Find(a), Find(b)); if (!ReferenceEquals(x, y)) parent[x] = y; }
        foreach (var (local, list) in defs)
        {
            parent.TryAdd(local, local);
            foreach (var d in list)
            foreach (var o in d.Operands.Skip(1))
                if (o is LocalVariable s && untyped.Contains(s)) Union(local, s);
        }
        // every use of each local outside its own definitions' destination slot
        var uses = new Dictionary<LocalVariable, List<(Instruction Instruction, int Slot)>>();
        foreach (var instruction in instructions)
            for (var slot = 0; slot < instruction.Operands.Count; slot++)
            {
                if (slot == 0 && instruction.Destination is LocalVariable && ReferenceEquals(instruction.Operands[0], instruction.Destination)
                    && instruction.OpCode is not (OpCode.Call or OpCode.IndirectCall)) continue;
                foreach (var l in Locals(instruction.Operands[slot]))
                    if (untyped.Contains(l))
                    {
                        if (!uses.TryGetValue(l, out var list)) uses[l] = list = new();
                        list.Add((instruction, slot));
                    }
            }
        var count = 0;
        foreach (var group in parent.Keys.GroupBy(Find))
        {
            var members = group.ToHashSet();
            if (members.Any(m => implicitWrites.Contains((m.Register.Number, m.Register.Name)))) continue;
            int? width = null; var arithmetic = false; var ok = true; var arithmetic4 = false; TypeAnalysisContext? copied4 = null;
            bool Value(IOperand o) => o is Immediate { Value: > int.MinValue and < int.MaxValue }
                || o is LocalVariable l && (members.Contains(l) || Integral(l.Type) || l.Type?.FullName == "System.Boolean");
            foreach (var d in members.SelectMany(m => defs.GetValueOrDefault(m) ?? new List<Instruction>()))
            {
                if (d is { OpCode: OpCode.Move, Operands: [_, var source] } && d.NativeReadSize == 0 && d.NativeWriteSize == 0
                    && (source is Immediate { Value: >= int.MinValue and <= int.MaxValue } || source is LocalVariable s && members.Contains(s)))
                    continue;
                // a copy of an integral local anchors the group as well as arithmetic does
                if (d is { OpCode: OpCode.Move, Operands: [_, LocalVariable { Type: var copiedType }], NativeReadSize: 0, NativeWriteSize: 0 }
                    && Integral(copiedType) && TypeSizes.UnboxedSize(copiedType!, 8) is 4 or 8)
                {
                    var size = (int)TypeSizes.UnboxedSize(copiedType!, 8);
                    if (width != null && width != size) { ok = false; break; }
                    width = size; arithmetic = true;
                    if (size == 4) copied4 = copied4 == null || TrivialConstructorRecovery.SameType(copied4, copiedType!) ? copiedType : method.AppContext.SystemTypes.SystemUInt32Type;
                    continue;
                }
                if (d is { OpCode: OpCode.Add or OpCode.Subtract, Operands: [_, var a, var b], NativeFloatingPointSize: 0 }
                    && Value(a) && Value(b) && d.NativeArithmeticSize is 4 or 8)
                {
                    if (width != null && width != d.NativeArithmeticSize) { ok = false; break; }
                    width = d.NativeArithmeticSize; arithmetic = true; arithmetic4 |= width == 4;
                    continue;
                }
                ok = false; break;
            }
            if (!ok || !arithmetic || width == null) continue;
            foreach (var member in members)
            foreach (var (instruction, slot) in uses.GetValueOrDefault(member) ?? new())
            {
                var operand = instruction.Operands[slot];
                var plain = operand is LocalVariable;
                var index = operand is ArrayAccess { Index: LocalVariable ix } && ReferenceEquals(ix, member)
                    || operand is AddressOf { Target: ArrayAccess { Index: LocalVariable ax } } && ReferenceEquals(ax, member);
                var allowed = index || plain && instruction.OpCode switch
                {
                    OpCode.Move => instruction.Destination is LocalVariable dest && (members.Contains(dest) || Integral(dest.Type)),
                    OpCode.Add or OpCode.Subtract => instruction.Destination is LocalVariable dest2 && (members.Contains(dest2) || Integral(dest2.Type)),
                    OpCode.CheckEqual or OpCode.CheckNotEqual or OpCode.CheckLess or OpCode.CheckLessOrEqual
                        or OpCode.CheckGreater or OpCode.CheckGreaterOrEqual => slot > 0,
                    OpCode.NumericConvert => slot == 3,
                    _ => false,
                };
                if (!allowed) { ok = false; break; }
            }
            if (!ok) continue;
            // (a W group only copied from one 32-bit integral type keeps that type; W arithmetic keeps UInt32 as LateScalar does)
            var type = width == 4 ? (!arithmetic4 && copied4 != null ? copied4 : method.AppContext.SystemTypes.SystemUInt32Type)
                : method.AppContext.SystemTypes.SystemInt64Type;
            foreach (var member in members) member.Type = type;
            count++;
        }
        return count;
    }

    private static IEnumerable<LocalVariable> Locals(IOperand operand)
    {
        switch (operand)
        {
            case LocalVariable l: yield return l; break;
            case MemoryOperand m:
                if (m.Base != null) foreach (var x in Locals(m.Base)) yield return x;
                if (m.Index != null) foreach (var x in Locals(m.Index)) yield return x;
                break;
            case FieldReference f:
                if (f.Local != null) yield return f.Local;
                if (f.Parent != null) foreach (var x in Locals(f.Parent)) yield return x;
                break;
            case AddressOf a: foreach (var x in Locals(a.Target)) yield return x; break;
            case ArrayAccess aa:
                yield return aa.Array;
                foreach (var x in Locals(aa.Index)) yield return x;
                break;
            case ArrayLength al: yield return al.Array; break;
        }
    }
}
