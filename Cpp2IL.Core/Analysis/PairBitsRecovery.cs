using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) Arm64HfaRecovery unpacks a 9..16-byte struct argument from X[n] as `bits = (ulong)X[n]`. When X[n] is X0
// holding a struct a call returned (the X0-is-the-struct convention), its low 8 bytes are that struct's fields at
// offsets 0..7, packed little-endian: bits = (ulong)(uint)s.f0 | (ulong)(uint)s.f1 << 32 (refs/longs: the field itself).
public static class PairBitsRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var system = method.AppContext.SystemTypes;
        var u64 = system.SystemUInt64Type;
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        var count = 0;
        // (gap-calls r12) a closed generic struct returned in X0:X1 (X0 stays the struct value) used where the value of its
        // 8-byte field at offset 0 is wanted (a reference or a long - all of X0): stored into a field or local of exactly that
        // field's type, or passed as an argument of that type (closure.messageFile = GetShopMessageData(..), whose X0 is Item1)
        foreach (var use in graph.Instructions)
        {
            for (var k = 1; k < use.Operands.Count; k++)
            {
                if (use.Operands[k] is not LocalVariable { Type: GenericInstanceTypeAnalysisContext pairType } pair
                    || Arm64HfaRecovery.GenericReturnPairFields(pairType) is not [var lane0, ..] || lane0.Item2 != 0 || lane0.Item3 != 8) continue;
                TypeAnalysisContext? wanted = null;
                if (use.OpCode == OpCode.Move && use.Operands.Count == 2 && k == 1)
                    wanted = use.Operands[0] switch { FieldReference f => f.Field.FieldType, LocalVariable { Type: { } t } => t, _ => null };
                else if (use is { OpCode: OpCode.Call or OpCode.CallVoid, Operands: [MethodAnalysisContext target, ..] })
                {
                    var argument = k - (use.OpCode == OpCode.Call ? 2 : 1) - (target.IsStatic ? 0 : 1);
                    if (argument >= 0 && argument < target.Parameters.Count) wanted = target.Parameters[argument].ParameterType;
                }
                if (wanted == null || TrivialConstructorRecovery.SameType(wanted, pairType) || !TrivialConstructorRecovery.SameType(wanted, lane0.Item1.FieldType)) continue;
                use.SetOperand(k, new FieldReference(lane0.Item1, pair, 0));
                count++;
            }
        }
        // an 8-byte field of the argument struct stored straight from X[n] (refs, longs): the returned struct's field there
        foreach (var store in graph.Instructions)
        {
            if (store is not { OpCode: OpCode.Move, Operands: [FieldReference { Parent: null } target, LocalVariable { Type: { } holderType } holder] }
                || target.Offset >= 8 || Arm64CallingConventionResolver.PairSize(holderType) == 0
                || TrivialConstructorRecovery.SameType(holderType, target.Field.FieldType)) continue;
            var same = holderType.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0 && f.Offset == target.Offset).ToArray();
            if (same is not [var match] || !TrivialConstructorRecovery.SameType(match.FieldType, target.Field.FieldType)
                || (match.FieldType.IsValueType ? TypeSizes.UnboxedSize(match.FieldType, 8) : 8) != 8) continue;
            store.SetOperand(1, new FieldReference(match, holder, match.Offset));
            count++;
        }
        // (gap-calls r15) the struct a call returned (X0) in integer arithmetic: its low 8 bytes, the same packing (ItemInfo.set_count:
        // `and x23, x0, #0xffffffff00000000` keeps the SaveItem's bytes 4..7 under a new Count; UnionWork.SetInitNpcTalk: `and x0, x0,
        // #~0xff` before the bfxil of initNpcTalk) - only a local every definition of which is such a call
        var callResults = new HashSet<LocalVariable>();
        var otherDefinitions = new HashSet<LocalVariable>();
        foreach (var definition in graph.Instructions)
            if (definition.Destination is LocalVariable defined)
                (definition is { OpCode: OpCode.Call, Operands: [MethodAnalysisContext { ReturnType: { } returned }, ..] }
                    && defined.Type is { } definedType && TrivialConstructorRecovery.SameType(returned, definedType) ? callResults : otherDefinitions).Add(defined);
        callResults.ExceptWith(otherDefinitions);
        foreach (var block in graph.Blocks)
        foreach (var convert in block.Instructions.ToArray())
        {
            LocalVariable bits; TypeAnalysisContext structType; LocalVariable source; var operandAt = -1;
            // a pair struct: non-generic (PairSize) or a closed generic one returned in X0:X1 (its per-instantiation layout)
            bool IsPair(TypeAnalysisContext t) => Arm64CallingConventionResolver.PairSize(t) > 0 || Arm64HfaRecovery.GenericReturnPairFields(t) != null;
            if (convert is { OpCode: OpCode.NumericConvert, Operands: [LocalVariable convertedBits, TypeAnalysisContext to, TypeAnalysisContext from, LocalVariable { Type: { } convertedType } converted] }
                && to.FullName == "System.UInt64" && from.FullName == "System.UInt64" && Arm64CallingConventionResolver.PairSize(convertedType) > 0)
            { bits = convertedBits; structType = convertedType; source = converted; }
            // (gap-calls r15) the struct a call returned (X0) converted or in integer arithmetic: its low 8 bytes, the same packing
            // (ItemInfo.set_count: `and x23, x0, #0xffffffff00000000` keeps SaveItem's bytes 4..7 under a new Count; UnionWork
            // .SetInitNpcTalk: `and x0, x0, #~0xff` before the bfxil of initNpcTalk; EvCmdBirthMonthInput's lambda: `tst w0, #0xff`
            // of the (bool, string) tuple a call returned = Item1) - only a local every definition of which is such a call
            else if (convert is { OpCode: OpCode.NumericConvert, Operands: [LocalVariable, TypeAnalysisContext, TypeAnalysisContext, LocalVariable { Type: { IsValueType: true } narrowedType } narrowed] }
                && callResults.Contains(narrowed) && IsPair(narrowedType))
            { bits = (LocalVariable)convert.Operands[0]; structType = narrowedType; source = narrowed; operandAt = 3; }
            else if (convert is { OpCode: OpCode.And or OpCode.Or or OpCode.Xor or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned
                        or OpCode.CheckEqual or OpCode.CheckNotEqual, Operands.Count: 3 }
                && convert.Operands[0] is LocalVariable arithmeticResult
                && Enumerable.Range(1, 2).Where(k => convert.Operands[k] is LocalVariable { Type: { IsValueType: true } t } l && callResults.Contains(l) && IsPair(t)).ToList() is [var at])
            { bits = arithmeticResult; source = (LocalVariable)convert.Operands[at]; structType = source.Type!; operandAt = at; }
            else continue;
            (FieldAnalysisContext Field, long Offset, TypeAnalysisContext FieldType)[] fields;
            if (Arm64CallingConventionResolver.PairSize(structType) > 0)
                fields = structType.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0 && f.Offset < 8)
                    .OrderBy(f => f.Offset).Select(f => (f, (long)f.Offset, f.FieldType)).ToArray();
            else if (Arm64HfaRecovery.GenericReturnPairFields(structType) is { } genericFields)
                fields = genericFields.Where(f => f.Item2 < 8).OrderBy(f => f.Item2).Select(f => (f.Item1, f.Item2, f.Item1.FieldType)).ToArray();
            else continue;
            if (fields.Length == 0) continue;
            LocalVariable Temp(TypeAnalysisContext type) { var name = "pair_low_" + nextIndex; var l = new LocalVariable(name, new Register(null, name), type); method.Locals.Add(l); return l; }
            TypeAnalysisContext? Unsigned(int size) => size switch { 1 => system.SystemByteType, 2 => system.SystemUInt16Type, 4 => system.SystemUInt32Type, 8 => u64, _ => null };
            var prefix = new List<Instruction>();
            IOperand? accumulated = null; var ok = true;
            foreach (var field in fields)
            {
                var type = field.FieldType.IsEnumType ? field.FieldType.EnumUnderlyingType! : field.FieldType;
                var size = !type.IsValueType ? 8 : TypeSizes.IsScalarValueType(type) ? (int)TypeSizes.UnboxedSize(type, 8) : 0;
                if (Unsigned(size) is not { } unsigned || field.Offset + size > 8 || !type.IsValueType && fields.Length > 1
                    || type.FullName is "System.Single" or "System.Double") { ok = false; break; }
                var read = Temp(type);
                prefix.Add(new Instruction(nextIndex++, OpCode.Move, read, new FieldReference(field.Field, source, (int)field.Offset)));
                if (!type.IsValueType || size == 8 && fields.Length == 1) { accumulated = read; break; }
                var narrow = Temp(unsigned);
                prefix.Add(new Instruction(nextIndex++, OpCode.NumericConvert, narrow, unsigned, type.FullName == "System.Boolean" ? system.SystemByteType : type, read));
                var wide = Temp(u64);
                prefix.Add(new Instruction(nextIndex++, OpCode.NumericConvert, wide, u64, unsigned, narrow));
                IOperand part = wide;
                if (field.Offset != 0)
                {
                    var shifted = Temp(u64);
                    prefix.Add(new Instruction(nextIndex++, OpCode.ShiftLeft, shifted, wide, new Immediate((int)field.Offset * 8)));
                    part = shifted;
                }
                if (accumulated == null) { accumulated = part; continue; }
                var combined = Temp(u64);
                prefix.Add(new Instruction(nextIndex++, OpCode.Or, combined, accumulated, part));
                accumulated = combined;
            }
            if (!ok || accumulated == null) continue;
            block.Instructions.InsertRange(block.Instructions.IndexOf(convert), prefix);
            if (operandAt > 0)
            {
                if (accumulated is LocalVariable { Type: { IsValueType: false } }) { block.Instructions.RemoveRange(block.Instructions.IndexOf(prefix[0]), prefix.Count); continue; }
                convert.SetOperand(operandAt, accumulated);
                if (convert.OpCode is not (OpCode.NumericConvert or OpCode.CheckEqual or OpCode.CheckNotEqual)
                    && bits.Type is { IsValueType: true } resultType && IsPair(resultType)) bits.Type = u64;
                if (convert.OpCode == OpCode.NumericConvert) convert.SetOperand(2, u64);
            }
            else if (accumulated is LocalVariable { Type: { IsValueType: false } }) { convert.OpCode = OpCode.Move; convert.SetOperands(bits, accumulated); bits.Type = ((LocalVariable)accumulated).Type; }
            else convert.SetOperands(bits, u64, u64, accumulated);
            foreach (var branch in graph.Instructions)
            for (var slot = 0; slot < branch.Operands.Count; slot++)
                if (ReferenceEquals(branch.Operands[slot], convert)) branch.SetOperand(slot, prefix[0]);
            count++;
        }
        return count;
    }
}
