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
                // (gap-memory r9) nothing defines it at all (the last call before the RET was the write barrier, removed as a key
                // function: RELARIVE_POKE_OPTION.Factory returned an unassigned local) and it is no parameter
                || definitions.Length == 0 && value.ParameterIndex < 0 && !value.IsThis && !method.ParameterLocals.Contains(value)
                // (gap-memory r9) only copies of values of another type (the X0 of a loop's last call, merged into the return:
                // ShadowCastObject.Factory returned a ShadowCastingMode, verify "stores I4 into a V local")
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
            // (gap-memory r9) copies into the leftover nothing reads any more: gone (a value of another type in a local typed as
            // the struct is invalid IL)
            if (!graph.Instructions.Any(i => i.Operands.Skip(ReferenceEquals(i.Destination, value) ? 1 : 0)
                    .Any(o => ReferenceEquals(o, value) || o is MemoryOperand { Base: var mb } && ReferenceEquals(mb, value)
                        || o is AddressOf { Target: var at } && ReferenceEquals(at, value) || o is FieldReference fr && ReferenceEquals(Root(fr), value))))
                foreach (var definition in definitions.Where(d => d.OpCode == OpCode.Move)) { definition.OpCode = OpCode.Nop; definition.SetOperands(); }
            buffer.IsReturn = true;
            count++;
        }
        return count;
    }

    private static LocalVariable Root(FieldReference field)
    {
        var link = field;
        while (link.Parent != null) link = link.Parent;
        return link.Local;
    }
}
