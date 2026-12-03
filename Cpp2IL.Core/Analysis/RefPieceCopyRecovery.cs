using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-e2e) A struct, or the run of its fields a copy keeps, moved between two references in raw pieces that cut its fields or
// carry padding: clang copies `T local = *src; local.a = 0; ...; *dst = local` as the bytes it must keep, read at any width and
// offset, through a frame copy, and stored at the same offsets (ContestWork.ResetContestData: CON_PHOTO_LANG_DATA bytes 5..0x17 -
// padding and two longs - as ldur x10,[x0,#5]; ldur x9,[x0,#0xd]; ldr w8,[x0,#0x14] ... stur x9,[x0',#5]; stur x8,[x0',#0xd];
// str w10,[x0',#0x14]; CONTEST_DATA's uint and its padding as one 8-byte ldr/str at PLAYER_DATA+0x80). Each byte of every stored
// value is traced back through copies, conversions, byte shifts, byte masks and ors of disjoint bytes to a byte of a read of the
// same offset in a base of the same type. When the raw stores to one base in one block cover whole leaves (padding aside), with
// no call and no other access to memory between them but disjoint field stores of that base, and every leaf byte comes from that
// offset of ONE source base, all its reads in one block with no call or memory write between them: each leaf is read once where
// the first read was (t = src.leaf) and written where the last store was (dst.leaf = t); the stores go. A leaf the stores cut, a
// byte of another origin, anything else between: unchanged.
// Whole copies `D = *R` read straight into the stores are ArrayElementPiecewiseCopyRecovery.FromReference's (gap-memory r11, it
// runs first); this pass takes the rest: runs of leaves, values through frame copies and byte arithmetic.
public static class RefPieceCopyRecovery
{
    // Kind: 0 unknown, 1 zero, 2 byte `Offset` of the memory at Root, read by Read
    private readonly record struct Origin(int Kind, LocalVariable? Root, long Offset, Instruction? Read)
    {
        public static readonly Origin Unknown = new(0, null, 0, null);
        public static readonly Origin Zero = new(1, null, 0, null);
    }

    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var definitions = new Dictionary<LocalVariable, Instruction?>();
        var blockOf = new Dictionary<Instruction, Block>();
        foreach (var block in graph.Blocks)
        foreach (var instruction in block.Instructions)
        {
            blockOf[instruction] = block;
            if (instruction.Destination is LocalVariable d) definitions[d] = definitions.ContainsKey(d) ? null : instruction;
        }
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        var count = 0;
        foreach (var block in graph.Blocks)
        {
            var groups = block.Instructions
                .Where(i => i is { OpCode: OpCode.Move, NativeWriteSize: >= 1 and <= 8, Operands: [MemoryOperand { Index: null, Scale: 0, Base: LocalVariable, Addend: >= 0 }, _] })
                .GroupBy(i => (LocalVariable)((MemoryOperand)i.Operands[0]).Base!).ToList();
            foreach (var group in groups)
                if (Recover(method, block, group.Key, group.ToList(), definitions, blockOf, ref nextIndex)) count++;
        }
        if (count > 0) DeadCodeEliminator.Run(graph);
        return count;
    }

    private static TypeAnalysisContext? Owner(LocalVariable root)
    {
        var type = root.Type switch
        {
            ByRefTypeAnalysisContext r => r.ElementType is { IsValueType: true } e ? e : null,
            PointerTypeAnalysisContext p => p.ElementType is { IsValueType: true } e ? e : null,
            { IsValueType: false } t and not (SzArrayTypeAnalysisContext or RuntimeClassTypeAnalysisContext
                or StaticFieldStorageTypeAnalysisContext) => t,
            _ => null,
        };
        if (type == null || type.IsEnumType || TypeSizes.IsScalarValueType(type) || type.HasAnyGenericParameters()
            || type is GenericInstanceTypeAnalysisContext || type.FullName is "System.String" or "System.Object") return null;
        return type;
    }

    private static bool Recover(MethodAnalysisContext method, Block block, LocalVariable destination, List<Instruction> stores,
        Dictionary<LocalVariable, Instruction?> definitions, Dictionary<Instruction, Block> blockOf, ref int nextIndex)
    {
        if (Owner(destination) is not { } owner || ConstantStoreLaneRecovery.LeafRanges(owner) is not { } leaves) return false;
        // the final writer of every stored byte, in block order
        var bytes = new Dictionary<long, Origin>();
        var memo = new Dictionary<LocalVariable, Origin[]>();
        foreach (var store in stores)
        {
            var at = ((MemoryOperand)store.Operands[0]).Addend;
            var value = Evaluate(store.Operands[1], store.NativeWriteSize, definitions, memo, 0);
            for (var i = 0; i < store.NativeWriteSize; i++) bytes[at + i] = value[i];
        }
        var inside = new List<(long Offset, long Size)>();
        foreach (var (o, size) in leaves.Distinct().OrderBy(l => l.Offset))
        {
            var covered = 0;
            for (var b = o; b < o + size; b++) if (bytes.ContainsKey(b)) covered++;
            if (covered == 0) continue;
            if (covered != size) return false;
            inside.Add((o, size));
        }
        if (inside.Count == 0) return false;
        // the other stored bytes must be alignment padding: a byte past a struct's last field AND its natural alignment is
        // storage the metadata does not name (a fixed buffer's elements 1..n-1: RAIDBOSS_CAPTURE_RESULT's fixed bool isThrow[5]
        // is a 5-byte struct of one bool FixedElementField) - copying only the named leaves would drop it
        foreach (var b in bytes.Keys)
            if (!inside.Any(l => b >= l.Offset && b < l.Offset + l.Size) && !Padding(owner, b, 0)) return false;
        LocalVariable? source = null;
        var reads = new HashSet<Instruction>();
        foreach (var (o, size) in inside)
            for (var b = o; b < o + size; b++)
            {
                var origin = bytes[b];
                if (origin.Kind != 2 || origin.Offset != b || origin.Root == null || source != null && !ReferenceEquals(source, origin.Root)) return false;
                source = origin.Root;
                reads.Add(origin.Read!);
            }
        if (source == null || Owner(source) is not { } sourceOwner || !TrivialConstructorRecovery.SameType(sourceOwner, owner)) return false;
        // the reads: one block, nothing written or called between the first and the last
        var readBlocks = reads.Select(r => blockOf.GetValueOrDefault(r)).Distinct().ToArray();
        if (readBlocks is not [{ } readBlock]) return false;
        var readPositions = reads.Select(r => readBlock.Instructions.IndexOf(r)).ToArray();
        if (readPositions.Any(p => p < 0)) return false;
        var firstRead = readPositions.Min();
        for (var i = firstRead; i <= readPositions.Max(); i++)
            if (readBlock.Instructions[i] is var between && (between.IsCall || WritesMemory(between))) return false;
        // the stores: nothing between them but pure arithmetic and field stores of the destination outside the copied bytes
        var storePositions = stores.Select(s => block.Instructions.IndexOf(s)).ToArray();
        var lastStore = storePositions.Max();
        for (var i = storePositions.Min(); i <= lastStore; i++)
        {
            var between = block.Instructions[i];
            if (stores.Contains(between)) continue;
            if (between.IsCall) return false;
            if (ReadsMemory(between)) return false;
            if (between.Destination is FieldReference written && ReferenceEquals(Root(written), destination)
                && Start(written) is var ws && LeafSize(written.Field.FieldType) is var wz and > 0
                && !bytes.Keys.Any(b => b >= ws && b < ws + wz)) continue;
            if (WritesMemory(between)) return false;
        }
        // the leaves as fields of both bases
        var plan = new List<(FieldReference From, FieldReference To, TypeAnalysisContext Type)>();
        foreach (var (o, size) in inside)
        {
            var from = NestedFieldAccess.FindInMemory(owner, source, o, (int)size, method);
            var to = NestedFieldAccess.FindInMemory(owner, destination, o, (int)size, method);
            if (from == null || to == null || Start(from) != o || Start(to) != o || LeafSize(from.Field.FieldType) != size) return false;
            plan.Add((from, to, from.Field.FieldType));
        }
        var readAt = readBlock.Instructions[firstRead];
        var writeAt = block.Instructions[lastStore];
        var temps = new List<LocalVariable>();
        var prefix = new List<Instruction>();
        foreach (var (from, _, type) in plan)
        {
            var name = "pieceCopy" + nextIndex;
            var temp = new LocalVariable(name, new Register(null, name), type);
            method.Locals.Add(temp);
            temps.Add(temp);
            prefix.Add(new Instruction(nextIndex++, OpCode.Move, temp, from) { NativeAddress = readAt.NativeAddress });
        }
        readBlock.Instructions.InsertRange(readBlock.Instructions.IndexOf(readAt), prefix);
        var writes = new List<Instruction>();
        for (var k = 0; k < plan.Count; k++)
            writes.Add(new Instruction(nextIndex++, OpCode.Move, plan[k].To, temps[k]) { NativeAddress = writeAt.NativeAddress });
        block.Instructions.InsertRange(block.Instructions.IndexOf(writeAt), writes);
        var values = stores.Select(st => st.Operands[1]).OfType<LocalVariable>().ToList();
        foreach (var store in stores)
        {
            store.OpCode = OpCode.Nop;
            store.SetOperands();
            store.NativeWriteSize = 0;
        }
        RemoveDeadPieces(method, values);
        return true;
    }

    // the raw reads and byte arithmetic that only fed the removed stores (shifts and conversions the general dead-code pass keeps,
    // raw reads of the source whose fields the copy now reads): gone when nothing else uses them
    private static void RemoveDeadPieces(MethodAnalysisContext method, List<LocalVariable> roots)
    {
        var graph = method.ControlFlowGraph!;
        var pending = new Stack<LocalVariable>(roots);
        var seen = new HashSet<LocalVariable>();
        while (pending.Count > 0)
        {
            var local = pending.Pop();
            if (!seen.Add(local) || method.ParameterLocals.Contains(local)) continue;
            var definitions = graph.Instructions.Where(i => ReferenceEquals(i.Destination, local)).ToList();
            if (definitions is not [var definition]) continue;
            var used = graph.Instructions.Any(i => !ReferenceEquals(i, definition)
                && Enumerable.Range(0, i.Operands.Count).Any(k => Uses(i.Operands[k], local)));
            if (used) continue;
            var pure = definition.OpCode switch
            {
                OpCode.Move => definition.Operands[1] is LocalVariable or Immediate
                    || definition.Operands[1] is MemoryOperand { Base: LocalVariable, Index: null } && definition.NativeReadSize > 0,
                OpCode.NumericConvert or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned
                    or OpCode.And or OpCode.Or or OpCode.Xor or OpCode.Add or OpCode.Subtract => true,
                _ => false,
            };
            if (!pure) continue;
            var inputs = definition.Operands.Skip(1).OfType<LocalVariable>().ToList();
            definition.OpCode = OpCode.Nop;
            definition.SetOperands();
            definition.NativeReadSize = 0;
            foreach (var input in inputs) pending.Push(input);
        }
    }

    private static bool Uses(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        MemoryOperand m => m.Base is { } b && Uses(b, local) || m.Index is { } x && Uses(x, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Uses(f.Parent, local),
        AddressOf a => Uses(a.Target, local),
        ArrayAccess a => ReferenceEquals(a.Array, local) || Uses(a.Index, local),
        ArrayLength a => ReferenceEquals(a.Array, local),
        PointerAccess p => ReferenceEquals(p.Base, local) || p.Index is { } pi && Uses(pi, local),
        _ => false,
    };

    private static IEnumerable<FieldAnalysisContext> InstanceFields(TypeAnalysisContext type)
    {
        for (var level = type; level != null; level = type.IsValueType ? null : level.BaseType)
            foreach (var field in level.Fields)
                if (!field.IsStatic && (field.Attributes & System.Reflection.FieldAttributes.Literal) == 0) yield return field;
    }

    private static long FieldSize(TypeAnalysisContext type) => LeafSize(type) is var leaf and > 0 ? leaf
        : type.IsValueType ? TypeSizes.UnboxedSize(type, 8) : 8;

    // the natural alignment of a type: its own size for a scalar, 8 for a reference, the largest of its fields' for a struct
    private static long Alignment(TypeAnalysisContext type, int depth)
    {
        if (LeafSize(type) is var leaf and > 0) return leaf;
        if (depth > 8) return 8;
        var fields = InstanceFields(type).ToList();
        return fields.Count == 0 ? 1 : fields.Max(f => Alignment(f.FieldType, depth + 1));
    }

    // whether byte `at` of `owner` belongs to no field: between fields, or past the last one but inside the struct's natural
    // (alignment-rounded) size; inside a struct field, the same question one level down
    private static bool Padding(TypeAnalysisContext owner, long at, int depth)
    {
        if (depth > 8) return false;
        var fields = InstanceFields(owner).ToList();
        foreach (var field in fields)
        {
            if (field.Offset < 0) return false;
            var size = FieldSize(field.FieldType);
            if (at < field.Offset || at >= field.Offset + size) continue;
            return LeafSize(field.FieldType) <= 0 && field.FieldType.IsValueType && Padding(field.FieldType, at - field.Offset, depth + 1);
        }
        if (!owner.IsValueType) return true;
        var end = fields.Count == 0 ? 0 : fields.Max(f => f.Offset + FieldSize(f.FieldType));
        var alignment = Alignment(owner, depth);
        var natural = alignment <= 1 ? end : (end + alignment - 1) / alignment * alignment;
        return at < natural;
    }

    private static LocalVariable? Root(FieldReference field)
    {
        var level = field;
        while (level.Parent != null) level = level.Parent;
        return level.Local;
    }

    private static long Start(FieldReference field)
    {
        long start = 0;
        for (var level = field; level != null; level = level.Parent) start += level.Offset;
        return start;
    }

    // a scalar, enum or reference leaf's size; 0 for a struct
    private static long LeafSize(TypeAnalysisContext type)
    {
        if (!type.IsValueType || type is PointerTypeAnalysisContext) return 8;
        if (type.IsEnumType) return type.EnumUnderlyingType is { } u ? TypeSizes.UnboxedSize(u, 8) : 0;
        return TypeSizes.IsScalarValueType(type) ? TypeSizes.UnboxedSize(type, 8) : 0;
    }

    private static bool IsMemory(IOperand operand) => operand is MemoryOperand or FieldReference or ArrayAccess or PointerAccess;

    private static bool WritesMemory(Instruction instruction) => instruction.Destination is { } d && IsMemory(d);

    private static bool ReadsMemory(Instruction instruction)
    {
        for (var i = instruction.Destination != null ? 1 : 0; i < instruction.Operands.Count; i++)
            if (IsMemory(instruction.Operands[i])) return true;
        return false;
    }

    // the origin of each of the low `width` bytes of a value (a 64-bit register view)
    private static Origin[] Evaluate(IOperand operand, int width, Dictionary<LocalVariable, Instruction?> definitions,
        Dictionary<LocalVariable, Origin[]> memo, int depth)
    {
        var all = Value(operand, null, definitions, memo, depth);
        return all.Take(width).ToArray();
    }

    private static Origin[] Unknowns() => Enumerable.Repeat(Origin.Unknown, 8).ToArray();

    private static Origin[] Value(IOperand operand, Instruction? reader, Dictionary<LocalVariable, Instruction?> definitions,
        Dictionary<LocalVariable, Origin[]> memo, int depth)
    {
        if (depth > 256) return Unknowns();
        switch (operand)
        {
            case Immediate immediate:
            {
                var raw = immediate.UnsignedValue;
                var result = new Origin[8];
                for (var i = 0; i < 8; i++) result[i] = ((raw >> (8 * i)) & 0xFF) == 0 ? Origin.Zero : Origin.Unknown;
                return result;
            }
            case MemoryOperand { Index: null, Scale: 0, Base: LocalVariable root, Addend: >= 0 } memory when reader is { NativeReadSize: >= 1 and <= 8 }:
            {
                var result = Unknowns();
                for (var i = 0; i < reader.NativeReadSize; i++) result[i] = new Origin(2, root, memory.Addend + i, reader);
                return result;
            }
            case FieldReference field when reader != null && Root(field) is { } fieldRoot && LeafSize(field.Field.FieldType) is var size and > 0:
            {
                var result = Unknowns();
                var start = Start(field);
                for (var i = 0; i < size && i < 8; i++) result[i] = new Origin(2, fieldRoot, start + i, reader);
                return result;
            }
            case LocalVariable local:
            {
                if (memo.TryGetValue(local, out var known)) return known;
                memo[local] = Unknowns();   // a cycle through a phi-free loop stays unknown
                var value = Definition(local, definitions, memo, depth + 1);
                memo[local] = value;
                return value;
            }
        }
        return Unknowns();
    }

    private static Origin[] Definition(LocalVariable local, Dictionary<LocalVariable, Instruction?> definitions,
        Dictionary<LocalVariable, Origin[]> memo, int depth)
    {
        if (definitions.GetValueOrDefault(local) is not { } definition) return Unknowns();
        var operands = definition.Operands;
        Origin[] result;
        switch (definition.OpCode)
        {
            case OpCode.Move when operands.Count == 2:
                result = Value(operands[1], definition, definitions, memo, depth);
                break;
            case OpCode.NumericConvert when operands is [_, TypeAnalysisContext to, TypeAnalysisContext from, var input]:
            {
                var toSize = LeafSize(to); var fromSize = LeafSize(from);
                if (toSize is <= 0 or > 8 || fromSize is <= 0 or > 8 || !to.IsValueType || !from.IsValueType) return Unknowns();
                var inner = Value(input, null, definitions, memo, depth);
                result = new Origin[8];
                for (var i = 0; i < 8; i++)
                    result[i] = i < System.Math.Min(toSize, fromSize) ? inner[i]
                        : i < toSize && Unsigned(from) ? Origin.Zero : Origin.Unknown;
                break;
            }
            case OpCode.ShiftRightUnsigned when operands is [_, var input, Immediate { Value: >= 0 and < 64 } shift] && shift.Value % 8 == 0:
            {
                var inner = Value(input, null, definitions, memo, depth);
                var by = (int)(shift.Value / 8);
                var width = Width(definition);
                result = new Origin[8];
                for (var i = 0; i < 8; i++) result[i] = i >= width ? Origin.Zero : i + by < width ? inner[i + by] : Origin.Zero;
                break;
            }
            case OpCode.ShiftLeft when operands is [_, var input, Immediate { Value: >= 0 and < 64 } shift] && shift.Value % 8 == 0:
            {
                var inner = Value(input, null, definitions, memo, depth);
                var by = (int)(shift.Value / 8);
                var width = Width(definition);
                result = new Origin[8];
                for (var i = 0; i < 8; i++) result[i] = i >= width ? Origin.Zero : i >= by ? inner[i - by] : Origin.Zero;
                break;
            }
            case OpCode.And when operands.Count == 3 && (operands[2] is Immediate || operands[1] is Immediate):
            {
                var mask = (operands[2] is Immediate right ? right : (Immediate)operands[1]).UnsignedValue;
                var inner = Value(operands[2] is Immediate ? operands[1] : operands[2], null, definitions, memo, depth);
                var width = Width(definition);
                result = new Origin[8];
                for (var i = 0; i < 8; i++)
                {
                    var m = (mask >> (8 * i)) & 0xFF;
                    result[i] = i >= width || m == 0 ? Origin.Zero : m == 0xFF ? inner[i] : Origin.Unknown;
                }
                break;
            }
            case OpCode.Or when operands.Count == 3:
            {
                var left = Value(operands[1], null, definitions, memo, depth);
                var right = Value(operands[2], null, definitions, memo, depth);
                var width = Width(definition);
                result = new Origin[8];
                for (var i = 0; i < 8; i++)
                    result[i] = i >= width ? Origin.Zero : left[i].Kind == 1 ? right[i] : right[i].Kind == 1 ? left[i] : Origin.Unknown;
                break;
            }
            default:
                return Unknowns();
        }
        return result;
    }

    // a W-register result (lifted width 4) has its upper bytes zero
    private static int Width(Instruction instruction) =>
        instruction.NativeLogicalSize == 4 || instruction.NativeArithmeticSize == 4 ? 4 : 8;

    private static bool Unsigned(TypeAnalysisContext type) => (type.IsEnumType ? type.EnumUnderlyingType?.FullName : type.FullName)
        is "System.Byte" or "System.UInt16" or "System.UInt32" or "System.UInt64" or "System.Char" or "System.Boolean";
}
