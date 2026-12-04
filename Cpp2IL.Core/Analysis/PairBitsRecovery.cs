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
                    || Arm64HfaRecovery.GenericReturnPairFields(pairType, structHalves: true) is not [var lane0, ..] || lane0.Item2 != 0 || lane0.Item3 != 8
                    // (gap-verify r4) the other half may be a whole 8-byte struct (ValueTuple<MessageTextParseDataModel, MsgShowParam>:
                    // X0 = Item1); lane 0 itself stays a reference or a scalar (not Nullable<Vector2>.value)
                    || lane0.Item4.IsValueType && !lane0.Item4.IsEnumType && !TypeSizes.IsScalarValueType(lane0.Item4)) continue;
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
        LocalVariable Temp(TypeAnalysisContext type) { var name = "pair_low_" + nextIndex; var l = new LocalVariable(name, new Register(null, name), type); method.Locals.Add(l); return l; }
        TypeAnalysisContext? Unsigned(int size) => size switch { 1 => system.SystemByteType, 2 => system.SystemUInt16Type, 4 => system.SystemUInt32Type, 8 => u64, _ => null };
        // the low 8 bytes of the struct in `source` as X0 holds them: prefix instructions + the packed value (null: not packable)
        IOperand? Pack(LocalVariable source, TypeAnalysisContext structType, List<Instruction> prefix)
        {
            // (gap-calls r15) also a closed generic struct returned in X0:X1 (ValueTuple<bool, string>): its per-instantiation layout
            (FieldAnalysisContext Field, long Offset, TypeAnalysisContext FieldType)[] fields;
            if (Arm64CallingConventionResolver.PairSize(structType) > 0)
                fields = structType.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0 && f.Offset < 8)
                    .OrderBy(f => f.Offset).Select(f => (f, (long)f.Offset, f.FieldType)).ToArray();
            else if (Arm64HfaRecovery.GenericReturnPairFields(structType) is { } genericFields)
                fields = genericFields.Where(f => f.Item2 < 8).OrderBy(f => f.Item2).Select(f => (f.Item1, f.Item2, f.Item1.FieldType)).ToArray();
            else return null;
            if (fields.Length == 0) return null;
            IOperand? accumulated = null;
            foreach (var field in fields)
            {
                var type = field.FieldType.IsEnumType ? field.FieldType.EnumUnderlyingType! : field.FieldType;
                var size = !type.IsValueType ? 8 : TypeSizes.IsScalarValueType(type) ? (int)TypeSizes.UnboxedSize(type, 8) : 0;
                if (Unsigned(size) is not { } unsigned || field.Offset + size > 8 || !type.IsValueType && fields.Length > 1
                    || type.FullName is "System.Double") return null;
                var read = Temp(type);
                prefix.Add(new Instruction(nextIndex++, OpCode.Move, read, new FieldReference(field.Field, source, (int)field.Offset)));
                if (!type.IsValueType || size == 8 && fields.Length == 1) return read;
                IOperand integer = read;
                var integerType = type.FullName == "System.Boolean" ? system.SystemByteType : type;
                // (gap-classmeta r5) a float field: its bits (UnionSaveData-like {.., float} halves)
                if (type.FullName == "System.Single")
                {
                    if (BitCastValueRecovery.SingleBits(method.AppContext) is not { } toBits) return null;
                    var asBits = Temp(system.SystemInt32Type);
                    prefix.Add(new Instruction(nextIndex++, OpCode.Call, toBits, asBits, read));
                    integer = asBits; integerType = system.SystemInt32Type;
                }
                var narrow = Temp(unsigned);
                prefix.Add(new Instruction(nextIndex++, OpCode.NumericConvert, narrow, unsigned, integerType, integer));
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
            return accumulated;
        }
        void Retarget(Instruction from, Instruction to)
        {
            foreach (var branch in graph.Instructions)
            for (var slot = 0; slot < branch.Operands.Count; slot++)
                if (ReferenceEquals(branch.Operands[slot], from)) branch.SetOperand(slot, to);
        }
        foreach (var block in graph.Blocks)
        foreach (var convert in block.Instructions.ToArray())
        {
            if (convert is not { OpCode: OpCode.NumericConvert, Operands: [LocalVariable bits, TypeAnalysisContext to, TypeAnalysisContext from, LocalVariable { Type: { } structType } source] }
                || to.FullName != "System.UInt64" || from.FullName != "System.UInt64"
                || Arm64CallingConventionResolver.PairSize(structType) == 0) continue;
            var prefix = new List<Instruction>();
            if (Pack(source, structType, prefix) is not { } accumulated) continue;
            block.Instructions.InsertRange(block.Instructions.IndexOf(convert), prefix);
            if (accumulated is LocalVariable { Type: { IsValueType: false } }) { convert.OpCode = OpCode.Move; convert.SetOperands(bits, accumulated); bits.Type = ((LocalVariable)accumulated).Type; }
            else convert.SetOperands(bits, u64, u64, accumulated);
            if (prefix.Count > 0) Retarget(convert, prefix[0]);
            count++;
        }
        // (gap-classmeta r5) integer bit arithmetic on X0 while it holds a returned pair struct (`and x0, x0, #0xffffffff` clearing
        // UnionSaveData.penartyCounter before set_unionSaveData(X0:X1)): the operand is the struct's packed low 8 bytes
        foreach (var block in graph.Blocks)
        foreach (var arithmetic in block.Instructions.ToArray())
        {
            // (gap-calls r15) also compares and narrowing conversions of it, and closed generic pairs (EvCmdBirthMonthInput's lambda /
            // SoftwareKeyboard._TextCheckCallbackImpl: `tst w0, #0xff` of the (bool, string) tuple InputCheck returned = Item1)
            var narrowing = arithmetic is { OpCode: OpCode.NumericConvert, Operands: [LocalVariable, TypeAnalysisContext, TypeAnalysisContext, LocalVariable] };
            if (!narrowing && (arithmetic.OpCode is not (OpCode.And or OpCode.Or or OpCode.Xor or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned
                    or OpCode.CheckEqual or OpCode.CheckNotEqual) || arithmetic.Operands.Count < 3)) continue;
            var prefix = new List<Instruction>();
            var replaced = new List<(int Slot, IOperand Packed)>();
            for (var slot = narrowing ? 3 : 1; slot < arithmetic.Operands.Count; slot++)
            {
                if (arithmetic.Operands[slot] is not LocalVariable { Type: { IsValueType: true } structType } source
                    || TypeSizes.IsScalarValueType(structType) || structType.IsEnumType
                    || Arm64CallingConventionResolver.PairSize(structType) == 0 && Arm64HfaRecovery.GenericReturnPairFields(structType) == null) continue;
                var own = new List<Instruction>();
                if (Pack(source, structType, own) is not LocalVariable { Type.FullName: "System.UInt64" } packed) { replaced.Clear(); break; }
                prefix.AddRange(own);
                replaced.Add((slot, packed));
            }
            if (replaced.Count == 0) continue;
            foreach (var (slot, packed) in replaced) arithmetic.SetOperand(slot, packed);
            if (narrowing) arithmetic.SetOperand(2, u64);
            block.Instructions.InsertRange(block.Instructions.IndexOf(arithmetic), prefix);
            if (!narrowing && arithmetic.OpCode is not (OpCode.CheckEqual or OpCode.CheckNotEqual)
                && arithmetic.Operands[0] is LocalVariable { Type: { IsValueType: true } destination } result && !TypeSizes.IsScalarValueType(destination))
                result.Type = u64;
            Retarget(arithmetic, prefix[0]);
            count++;
        }
        return count;
    }
}
