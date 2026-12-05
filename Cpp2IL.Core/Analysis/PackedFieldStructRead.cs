using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-battlelogic r4) A raw 4/8-byte read inside a struct field of an object that covers several of the struct's leaves at once
// (MainModule.setupseq_comm_determine_server: `ldr x10, [x8, #0x38]` over Client.m_serverParam's LimitTimeCommand / msgSpeed /
// fWazaEffectEnable / isNotifiedParam + padding, then `strh w10`, `ubfx w9, w10, #16, #8`, `tst x10, #0xff000000`): the register
// value rebuilt exactly from the fields - each leaf read, zero-extended, shifted to its byte offset, or'ed - like the packed lanes
// of an array element (ArrayRecovery). Only when every leaf touching the bytes lies wholly inside them, is an integer / enum / bool,
// and there are at least two (one field alone is the field resolver's); the other bytes are padding, never observable.
public static class PackedFieldStructRead
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var system = method.AppContext.SystemTypes;
        var count = 0;
        var next = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        foreach (var block in graph.Blocks)
        foreach (var load in block.Instructions.ToArray())
        {
            if (load is not { OpCode: OpCode.Move, Operands: [LocalVariable target, MemoryOperand { Base: LocalVariable { Type: { IsValueType: false } ownerType } owner, Index: null, Addend: var at }] }
                || load.NativeReadSize is not (4 or 8) || ownerType is SzArrayTypeAnalysisContext or PointerTypeAnalysisContext or ByRefTypeAnalysisContext
                    or RuntimeClassTypeAnalysisContext or GenericParameterTypeAnalysisContext || ownerType.HasAnyGenericParameters()
                || target.Type is not (null or { FullName: "System.UInt64" or "System.Int64" or "System.UInt32" or "System.Int32" })) continue;
            var width = load.NativeReadSize;
            FieldAnalysisContext? holder = null;
            for (var t = ownerType; t != null && holder == null; t = t.BaseType)
                foreach (var f in t.Fields.Where(f => !f.IsStatic && f.Offset > 0 && f.FieldType is { IsValueType: true, IsEnumType: false } ft
                             && !TypeSizes.IsScalarValueType(ft) && ft is not GenericInstanceTypeAnalysisContext && !ft.HasAnyGenericParameters()))
                    if (at >= f.Offset && at + width <= f.Offset + TypeSizes.UnboxedSize(f.FieldType, 8)) { holder = f; break; }
            if (holder == null || ConstantStoreLaneRecovery.LeafRanges(holder.FieldType) is not { } leaves) continue;
            var inner = at - holder.Offset;
            var touching = leaves.Where(l => l.Offset < inner + width && l.Offset + l.Size > inner).OrderBy(l => l.Offset).ToList();
            if (touching.Count < 2 || touching.Any(l => l.Offset < inner || l.Offset + l.Size > inner + width)) continue;
            var wide = width == 8 ? system.SystemUInt64Type : system.SystemUInt32Type;
            var prefix = new List<Instruction>();
            IOperand? accumulated = null;
            var ok = true;
            LocalVariable Temp(TypeAnalysisContext type) { var n = "packed_field_" + next++; var l = new LocalVariable(n, new Register(null, n), type); method.Locals.Add(l); return l; }
            foreach (var (offset, size) in touching)
            {
                if (NestedFieldAccess.Find(ownerType, owner, holder.Offset + offset, (int)size, method) is not { } leaf) { ok = false; break; }
                var leafType = leaf.Field.FieldType.IsEnumType ? leaf.Field.FieldType.EnumUnderlyingType : leaf.Field.FieldType;
                TypeAnalysisContext? unsigned = leafType?.FullName switch
                {
                    "System.Boolean" or "System.Byte" or "System.SByte" => system.SystemByteType,
                    "System.Char" or "System.Int16" or "System.UInt16" => system.SystemUInt16Type,
                    "System.Int32" or "System.UInt32" => system.SystemUInt32Type,
                    "System.Int64" or "System.UInt64" => system.SystemUInt64Type,
                    _ => null,
                };
                if (leafType == null || unsigned == null) { ok = false; break; }
                var raw = Temp(leafType);
                prefix.Add(new Instruction(next++, OpCode.Move, raw, leaf));
                var narrow = Temp(unsigned);
                prefix.Add(new Instruction(next++, OpCode.NumericConvert, narrow, unsigned, leafType, raw));
                var extended = Temp(wide);
                prefix.Add(new Instruction(next++, OpCode.NumericConvert, extended, wide, unsigned, narrow));
                IOperand lane = extended;
                if (offset != inner)
                {
                    var shifted = Temp(wide);
                    prefix.Add(new Instruction(next++, OpCode.ShiftLeft, shifted, extended, new Immediate(8 * (offset - inner))));
                    lane = shifted;
                }
                if (accumulated == null) { accumulated = lane; continue; }
                var combined = Temp(wide);
                prefix.Add(new Instruction(next++, OpCode.Or, combined, accumulated, lane));
                accumulated = combined;
            }
            if (!ok || accumulated == null) continue;
            foreach (var p in prefix) p.NativeAddress = load.NativeAddress;
            block.Instructions.InsertRange(block.Instructions.IndexOf(load), prefix);
            foreach (var branch in graph.Instructions)
            for (var s = 0; s < branch.Operands.Count; s++)
                if (ReferenceEquals(branch.Operands[s], load)) branch.SetOperand(s, prefix[0]);
            target.Type ??= wide;
            load.SetOperands(target, accumulated);
            load.NativeReadSize = 0;
            count++;
        }
        return count;
    }
}
