using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-g1) Untyped locals that only carry a struct from struct locals to struct locals or to a by-value argument: a group of
// untyped locals joined by plain copies, whose every value comes from a local of struct type T and whose every use is a copy
// into another member, into a local of type T, or the address handed for a by-value parameter of type T
// (FieldEncount.FieldEncount_Check's water path: the 40-byte ENC_FLD_SPA argument copy assembled whole, carried through the
// register of its first 8-byte piece and the outgoing argument slot, neither typed because no 8-byte read is the whole struct).
// Left untyped they are object locals holding a struct - invalid IL, the whole method fails to JIT. They take T: the copies
// through them are already whole-struct copies in the IL. Only in the by-value retry (the call is in ByValueCallHints): that
// analysis assembles the argument from every native store into its slot, while in the first one a store straight into the slot
// may already be gone as a dead frame store (SealPreviewViewSystem's LoadTrainerModel lambda: `stur w0, [x29, #-0x58]` is the
// colorID of the TrainerSimpleParam copied at -0x68) - typing the carriers there would pass the copy without it.
public static class StructCopyChainTyping
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.ByValueCallHints is not { Count: > 0 }) return 0;
        var instructions = graph.Instructions.ToList();
        var definitions = instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.ToList());
        bool Candidate(LocalVariable l) => l.Type == null && !method.ParameterLocals.Contains(l) && !l.IsThis;
        var done = new HashSet<LocalVariable>();
        var count = 0;
        foreach (var start in definitions.Keys.Where(Candidate).ToList())
        {
            if (done.Contains(start)) continue;
            // the group: untyped locals joined by local-to-local copies (either direction)
            var group = new HashSet<LocalVariable> { start };
            var pending = new Stack<LocalVariable>(); pending.Push(start);
            var ok = true;
            var hinted = false;
            TypeAnalysisContext? carried = null;
            bool Carry(TypeAnalysisContext type)
            {
                if (!type.IsValueType || type.IsEnumType || TypeSizes.IsScalarValueType(type)) return false;
                if (carried != null && !TrivialConstructorRecovery.SameType(carried, type)) return false;
                carried = type;
                return true;
            }
            while (pending.Count > 0 && ok && group.Count <= 16)
            {
                var local = pending.Pop();
                foreach (var definition in definitions.GetValueOrDefault(local) ?? [])
                {
                    if (definition is not { OpCode: OpCode.Move, Operands: [_, LocalVariable source] }) { ok = false; break; }
                    if (Candidate(source)) { if (group.Add(source)) pending.Push(source); }
                    else if (source.Type == null || !Carry(source.Type)) { ok = false; break; }
                }
                if (!ok) break;
                foreach (var use in instructions)
                {
                    for (var slot = 0; slot < use.Operands.Count && ok; slot++)
                    {
                        if (!Mentions(use.Operands[slot], local) || slot == 0 && ReferenceEquals(use.Destination, local)) continue;
                        if (use is { OpCode: OpCode.Move, Operands: [LocalVariable target, LocalVariable used] } && slot == 1 && ReferenceEquals(used, local))
                        {
                            if (Candidate(target)) { if (group.Add(target)) pending.Push(target); }
                            else if (target.Type == null || !Carry(target.Type)) ok = false;
                            continue;
                        }
                        // the address of the copy handed for a by-value struct parameter
                        if (use.OpCode is OpCode.Call or OpCode.CallVoid && use.Operands[0] is MethodAnalysisContext callee
                            && use.Operands[slot] is AddressOf { Target: LocalVariable addressed } && ReferenceEquals(addressed, local))
                        {
                            var first = use.OpCode == OpCode.Call ? (callee.IsStatic ? 2 : 3) : (callee.IsStatic ? 1 : 2);
                            var ordinal = slot - first;
                            if (ordinal < 0 || ordinal >= callee.Parameters.Count || !Carry(callee.Parameters[ordinal].ParameterType)) ok = false;
                            hinted |= use.NativeAddress != 0 && method.ByValueCallHints?.ContainsKey(use.NativeAddress) == true;
                            continue;
                        }
                        ok = false;
                    }
                    if (!ok) break;
                }
            }
            done.UnionWith(group);
            if (!ok || carried == null || group.Count > 16) continue;
            // at least one value must come from a typed struct local (not only from the argument's type)
            if (!group.Any(l => (definitions.GetValueOrDefault(l) ?? []).Any(d => d.Operands[1] is LocalVariable { Type: not null }))) continue;
            if (!hinted) continue;
            foreach (var member in group) member.Type = carried;
            count += group.Count;
        }
        return count;
    }

    private static bool Mentions(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        MemoryOperand m => m.Base is { } b && Mentions(b, local) || m.Index is { } x && Mentions(x, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Mentions(f.Parent, local),
        AddressOf a => Mentions(a.Target, local),
        ArrayAccess a => ReferenceEquals(a.Array, local) || Mentions(a.Index, local),
        ArrayLength a => ReferenceEquals(a.Array, local),
        _ => false,
    };
}
