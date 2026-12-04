using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) `obj.structField = default` / `= new S()` is a run of zero stores (str xzr, stp xzr, str q0 of a zero
// vector) over the field's bytes. Some line up with one inner field (resolved), the wide ones stay "Unmanaged memory
// store". A straight run of zero stores, with only register moves between them, whose bytes on one object cover a
// whole struct field exactly (and none of them sticks out of it) becomes one `obj.field = default(S)`.
public static class ZeroStructFieldRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var count = 0;
        foreach (var block in graph.Blocks)
        {
            var run = new List<(Instruction Store, LocalVariable Root, long Start, long Width)>();
            var others = new List<(Instruction Store, LocalVariable Root, long Start, long Width)>();
            // (BDSP fork) reads of the same object inside the run (`_objectStatus &= ~2` between the zeroing): no field whose
            // bytes they read may be folded (they would see the partly zeroed state)
            var reads = new List<(LocalVariable Root, long Start, long Width)>();
            void Flush()
            {
                if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_ZEROSTRUCT") is { } zf && method.FullName.Contains(zf) && run.Count > 0)
                    System.Console.Error.WriteLine($"zerostruct {method.FullName}: run {string.Join(" ", run.Select(r => $"{r.Start:X}+{r.Width}"))} | values {string.Join(" ", others.Select(o => $"{o.Start:X}+{o.Width}"))} | reads {string.Join(" ", reads.Select(o => $"{o.Start:X}+{o.Width}"))}");
                foreach (var group in run.GroupBy(r => r.Root))
                {
                    // a zero store that overwrites an earlier non-zero store's bytes would vanish into the default: keep it
                    var safe = group.Where(z => !others.Any(o => ReferenceEquals(o.Root, z.Root)
                        && block.Instructions.IndexOf(o.Store) < block.Instructions.IndexOf(z.Store)
                        && o.Start < z.Start + z.Width && z.Start < o.Start + o.Width)).ToList();
                    count += Collapse(method, block, safe, others.Where(o => ReferenceEquals(o.Root, group.Key)).ToList(),
                        reads.Where(r => ReferenceEquals(r.Root, group.Key)).ToList());
                }
                run.Clear(); others.Clear(); reads.Clear();
            }
            foreach (var instruction in block.Instructions.ToList())
            {
                if (ZeroStore(instruction) is { } store) { run.Add(store); continue; }
                // a value stored into a field of the same object inside the run (`_mvParam.tbl_id = id` among the zeroing):
                // it stays after the default; remembered so no later zero store over it is folded away
                // (also before the first zero store: `tbl_id = 12` may be scheduled first; a flush clears it with the run)
                if (instruction is { OpCode: OpCode.Move, Operands: [FieldReference { RequiresReceiver: true } stored, LocalVariable or Immediate or FloatLiteral] }
                    && stored.Local.Type is { IsValueType: false } && (instruction.Operands[1] is not LocalVariable || true))
                {
                    long start = 0;
                    for (var level = stored; level != null; level = level.Parent) start += level.Offset;
                    var type = stored.Field.FieldType;
                    // a field store writes exactly its field (a split packed store keeps the native width of the whole pair)
                    long width = !type.IsValueType ? 8 : TypeSizes.UnboxedSize(type.IsEnumType ? type.EnumUnderlyingType ?? type : type, 8);
                    if (width > 0) { others.Add((instruction, stored.Local, start, width)); continue; }
                }
                // (BDSP fork) a non-zero constant stored raw on a run root (an 8-byte store of two packed int fields)
                if (instruction is { OpCode: OpCode.Move, NativeWriteSize: 1 or 2 or 4 or 8 or 16,
                        Operands: [MemoryOperand { Base: LocalVariable { Type.IsValueType: false } rawRoot, Index: null, Scale: 0, Addend: > 0 } raw, Immediate] })
                { others.Add((instruction, rawRoot, raw.Addend, instruction.NativeWriteSize)); continue; }
                // a field read of a run root, and register-only arithmetic
                if (run.Count > 0 && instruction is { OpCode: OpCode.Move, Operands: [LocalVariable, FieldReference { RequiresReceiver: true } read] }
                    && run.Any(r => ReferenceEquals(r.Root, read.Local)))
                {
                    long start = 0;
                    for (var level = read; level != null; level = level.Parent) start += level.Offset;
                    var type = read.Field.FieldType;
                    long width = instruction.NativeReadSize > 0 ? instruction.NativeReadSize : !type.IsValueType ? 8 : TypeSizes.UnboxedSize(type, 8);
                    if (width > 0) { reads.Add((read.Local, start, width)); continue; }
                }
                if (run.Count > 0 && instruction is { OpCode: OpCode.And or OpCode.Or or OpCode.Xor or OpCode.Add or OpCode.Subtract
                        or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.Not, Destination: LocalVariable }
                    && instruction.Operands.All(o => o is LocalVariable or Immediate)) continue;
                if (instruction.OpCode == OpCode.Nop
                    || instruction is { OpCode: OpCode.Move, Operands: [LocalVariable, Immediate or LocalVariable or FloatLiteral or DoubleLiteral] }) continue;
                if (run.Count > 0 && System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_ZEROSTRUCT") is { } zf2 && method.FullName.Contains(zf2))
                    System.Console.Error.WriteLine($"zerostruct {method.FullName}: flush at {instruction}");
                Flush();
            }
            Flush();
        }
        if (count > 0) DeadCodeEliminator.Run(method);
        return count;
    }

    private static (Instruction, LocalVariable, long, long)? ZeroStore(Instruction instruction)
    {
        if (instruction is not { OpCode: OpCode.Move, Operands: [var target, var value] }
            || value is not (Immediate { Value: 0 } or FloatLiteral { Value: 0 } or DoubleLiteral { Value: 0 })) return null;
        switch (target)
        {
            case MemoryOperand { Base: LocalVariable { Type: { IsValueType: false } } root, Index: null, Scale: 0, Addend: > 0 } memory
                when instruction.NativeWriteSize is 1 or 2 or 4 or 8 or 16:
                return (instruction, root, memory.Addend, instruction.NativeWriteSize);
            case FieldReference field when field.RequiresReceiver && field.Local.Type is { IsValueType: false }:
            {
                long start = 0;
                for (var level = field; level != null; level = level.Parent) start += level.Offset;
                var type = field.Field.FieldType;
                long width = !type.IsValueType ? 8 : TypeSizes.UnboxedSize(type.IsEnumType ? type.EnumUnderlyingType ?? type : type, 8);
                return width > 0 ? (instruction, field.Local, start, width) : null;
            }
            default:
                return null;
        }
    }

    private static int Collapse(MethodAnalysisContext method, Block block, List<(Instruction Store, LocalVariable Root, long Start, long Width)> stores,
        List<(Instruction Store, LocalVariable Root, long Start, long Width)> values, List<(LocalVariable Root, long Start, long Width)> reads)
    {
        if (stores.Count < 2) return 0;
        var root = stores[0].Root;
        var owner = root.Type!;
        if (owner is SzArrayTypeAnalysisContext || owner.HasAnyGenericParameters() || owner is GenericInstanceTypeAnalysisContext) return 0;
        var count = 0;
        for (var type = owner; type != null; type = type.BaseType)
        foreach (var field in type.Fields)
        {
            if (field.IsStatic || (field.Attributes & System.Reflection.FieldAttributes.Literal) != 0) continue;
            var fieldType = field.FieldType;
            // (gap-memory r19, e2e boot: PlayerWork.SetWarp `transitionLocation = null`) a closed generic struct field too (Nullable<
            // LOCATION_WORK>, by its per-instantiation layout), when no constant value store lands inside it
            var closedGeneric = fieldType is GenericInstanceTypeAnalysisContext;
            if (!fieldType.IsValueType || fieldType.IsEnumType || TypeSizes.IsScalarValueType(fieldType) || fieldType.HasAnyGenericParameters()) continue;
            long start = field.Offset, size = closedGeneric ? ClosedGenericValueLayout.TryGet(fieldType, 8)?.Size ?? 0 : TypeSizes.UnboxedSize(fieldType, 8);
            if (size <= 0) continue;
            var inside = stores.Where(s => s.Start < start + size && s.Start + s.Width > start).ToList();
            if (inside.Count < 2 || inside.Any(s => s.Start < start || s.Start + s.Width > start + size)) continue;
            if (reads.Any(r => r.Start < start + size && start < r.Start + r.Width)) continue;
            // (BDSP fork) value stores inside the field cover their bytes too: the default goes before the earliest of all of
            // them, and they re-apply their values after it (a value store sticking out of the field blocks the fold)
            var valuesInside = values.Where(v => v.Start < start + size && v.Start + v.Width > start).ToList();
            if (valuesInside.Any(v => v.Start < start || v.Start + v.Width > start + size) || closedGeneric && valuesInside.Count > 0) continue;
            var covered = new bool[size];
            foreach (var s in inside.Concat(valuesInside))
                for (var b = s.Start; b < s.Start + s.Width; b++) covered[b - start] = true;
            if (covered.Any(c => !c)) continue;
            var earliest = inside.Concat(valuesInside).OrderBy(s => block.Instructions.IndexOf(s.Store)).First().Store;
            var first = inside.OrderBy(s => block.Instructions.IndexOf(s.Store)).First().Store;
            if (!ReferenceEquals(earliest, first))
            {
                // the default must come before the first value store: move the first zero store's slot there
                block.Instructions.Remove(first);
                block.Instructions.Insert(block.Instructions.IndexOf(earliest), first);
            }
            // (BDSP fork) raw constant value stores inside the field (`stp xzr, x8, [x0, #0xc8]` with x8 = 0x800000000 over two int
            // fields) become per-field stores of their lanes on the folded struct; every byte must sit in a scalar field whose
            // lane is exactly that field, else no fold
            var rawSplits = new List<(Instruction Store, List<(FieldAnalysisContext Inner, long Value)> Lanes)>();
            var rawOk = true;
            foreach (var v in valuesInside.Where(v => v.Store.Operands[0] is MemoryOperand && v.Store.Operands[1] is Immediate))
            {
                var bits = ((Immediate)v.Store.Operands[1]).Value;
                var lanes = new List<(FieldAnalysisContext, long)>();
                var covered2 = 0L;
                foreach (var inner in fieldType.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0))
                {
                    var innerStart = start + inner.Offset;
                    var innerType = inner.FieldType.IsEnumType ? inner.FieldType.EnumUnderlyingType : inner.FieldType;
                    if (innerType == null) { rawOk = false; break; }
                    var innerSize = inner.FieldType.IsValueType ? TypeSizes.UnboxedSize(innerType, 8) : 8;
                    if (innerStart + innerSize <= v.Start || innerStart >= v.Start + v.Width) continue;
                    if (innerStart < v.Start || innerStart + innerSize > v.Start + v.Width || !TypeSizes.IsScalarValueType(innerType)
                        || innerType.FullName is "System.Single" or "System.Double") { rawOk = false; break; }
                    var shift = (int)(innerStart - v.Start) * 8;
                    var lane = innerSize >= 8 ? bits : (bits >> shift) & ((1L << (int)(innerSize * 8)) - 1);
                    covered2 |= innerSize >= 8 ? -1L : ((1L << (int)(innerSize * 8)) - 1) << shift;
                    if (lane != 0) lanes.Add((inner, lane));
                }
                // padding bytes (no field) of the store must be zero
                if (!rawOk || (bits & ~covered2) != 0) { rawOk = false; break; }
                rawSplits.Add((v.Store, lanes));
            }
            if (!rawOk) continue;
            first.SetOperands(new FieldReference(field, root, (int)start), new DefaultStructValue(fieldType));
            first.NativeWriteSize = 0;
            foreach (var (raw, lanes) in rawSplits)
            {
                var at = block.Instructions.IndexOf(raw);
                block.Instructions.RemoveAt(at);
                foreach (var (inner, value) in lanes)
                    block.Instructions.Insert(at++, new Instruction(raw.Index, OpCode.Move,
                        new FieldReference(inner, root, inner.Offset) { Parent = new FieldReference(field, root, (int)start) }, new Immediate(value)));
            }
            foreach (var s in inside.Where(s => !ReferenceEquals(s.Store, first)))
            {
                s.Store.OpCode = OpCode.Nop;
                s.Store.SetOperands();
            }
            count++;
        }
        return count;
    }
}
