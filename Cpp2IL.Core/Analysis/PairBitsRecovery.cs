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
        foreach (var block in graph.Blocks)
        foreach (var convert in block.Instructions.ToArray())
        {
            if (convert is not { OpCode: OpCode.NumericConvert, Operands: [LocalVariable bits, TypeAnalysisContext to, TypeAnalysisContext from, LocalVariable { Type: { } structType } source] }
                || to.FullName != "System.UInt64" || from.FullName != "System.UInt64"
                || Arm64CallingConventionResolver.PairSize(structType) == 0) continue;
            var fields = structType.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0 && f.Offset < 8)
                .OrderBy(f => f.Offset).ToArray();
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
                prefix.Add(new Instruction(nextIndex++, OpCode.Move, read, new FieldReference(field, source, field.Offset)));
                if (!type.IsValueType || size == 8 && fields.Length == 1) { accumulated = read; break; }
                var narrow = Temp(unsigned);
                prefix.Add(new Instruction(nextIndex++, OpCode.NumericConvert, narrow, unsigned, type.FullName == "System.Boolean" ? system.SystemByteType : type, read));
                var wide = Temp(u64);
                prefix.Add(new Instruction(nextIndex++, OpCode.NumericConvert, wide, u64, unsigned, narrow));
                IOperand part = wide;
                if (field.Offset != 0)
                {
                    var shifted = Temp(u64);
                    prefix.Add(new Instruction(nextIndex++, OpCode.ShiftLeft, shifted, wide, new Immediate(field.Offset * 8)));
                    part = shifted;
                }
                if (accumulated == null) { accumulated = part; continue; }
                var combined = Temp(u64);
                prefix.Add(new Instruction(nextIndex++, OpCode.Or, combined, accumulated, part));
                accumulated = combined;
            }
            if (!ok || accumulated == null) continue;
            block.Instructions.InsertRange(block.Instructions.IndexOf(convert), prefix);
            if (accumulated is LocalVariable { Type: { IsValueType: false } }) { convert.OpCode = OpCode.Move; convert.SetOperands(bits, accumulated); bits.Type = ((LocalVariable)accumulated).Type; }
            else convert.SetOperands(bits, u64, u64, accumulated);
            foreach (var branch in graph.Instructions)
            for (var slot = 0; slot < branch.Operands.Count; slot++)
                if (ReferenceEquals(branch.Operands[slot], convert)) branch.SetOperand(slot, prefix[0]);
            count++;
        }
        return count;
    }
}
