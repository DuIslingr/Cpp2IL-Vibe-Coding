using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// A by-value consumer may type an SSA value before its field load resolves.
// That hint cannot shrink the defining load's storage: stloc into a small enum
// would discard bits before another consumer performs its full-word test.
public static class ScalarFieldLoadTypeRefinement
{
    private static int Width(TypeAnalysisContext? type)
    {
        if (type?.IsEnumType == true) type = type.EnumUnderlyingType;
        return type?.FullName switch
        {
            "System.SByte" or "System.Byte" => 1,
            "System.Int16" or "System.UInt16" or "System.Char" => 2,
            "System.Int32" or "System.UInt32" => 4,
            "System.Int64" or "System.UInt64" => 8,
            _ => 0
        };
    }

    // null means an operand grammar we cannot inspect, rather than no use.
    private static bool? Mentions(IOperand? operand, LocalVariable value) => operand switch
    {
        null => false,
        LocalVariable local => ReferenceEquals(local, value),
        AddressOf address => Mentions(address.Target, value),
        MemoryOperand memory => Any(Mentions(memory.Base, value), Mentions(memory.Index, value)),
        FieldReference field => Any(ReferenceEquals(field.Local, value), Mentions(field.Parent, value)),
        ArrayAccess array => Any(ReferenceEquals(array.Array, value), Mentions(array.Index, value)),
        ArrayLength length => ReferenceEquals(length.Array, value),
        ConstantTable table => Mentions(table.Index, value),
        PointerAccess pointer => Any(ReferenceEquals(pointer.Base, value), Mentions(pointer.Index, value)),
        PinnedArrayAddress pinned => ReferenceEquals(pinned.Array, value),
        PinnedStringAddress pinned => ReferenceEquals(pinned.Text, value),
        Block => false, // A branch label selects control flow; it does not evaluate the target block's values here.
        Immediate or FloatLiteral or DoubleLiteral or StringLiteral or DefaultStructValue
            or TypeAnalysisContext or MethodAnalysisContext or MultiDimArrayMethod or Instruction or StackOffset => false,
        _ => null
    };

    private static bool? Any(bool? a, bool? b) => a == true || b == true ? true : a == null || b == null ? null : false;

    private static bool SafeUse(Instruction instruction, int slot, int width, MethodAnalysisContext owner)
    {
        bool Scalar(IOperand operand) => operand is Immediate || operand is LocalVariable local && Width(local.Type) > 0;
        switch (instruction.OpCode)
        {
            case OpCode.Call or OpCode.CallVoid:
                if (instruction.Operands[0] is not MethodAnalysisContext target) return false;
                var first = (target.IsStatic ? 1 : 2) + (instruction.OpCode == OpCode.Call ? 1 : 0);
                var parameter = slot - first;
                // This excludes instance receivers, hidden arguments, byrefs,
                // generic/object/Enum consumers (including implicit boxing).
                return parameter >= 0 && parameter < target.Parameters.Count
                    && Width(target.Parameters[parameter].ParameterType) is var argumentWidth
                    && argumentWidth > 0 && argumentWidth <= width;
            case OpCode.Move:
                return slot == 1 && (instruction.Operands[0] switch
                {
                    LocalVariable destination => Width(destination.Type) == width
                        && instruction.NativeReadSize == 0 && instruction.NativeWriteSize == 0 && instruction.NativeRegisterCopySize == 0,
                    FieldReference field => Width(field.Field.FieldType) is var stored && stored > 0 && stored <= width
                        && (instruction.NativeWriteSize == 0 || instruction.NativeWriteSize == stored),
                    _ => false
                });
            case OpCode.CheckEqual or OpCode.CheckNotEqual or OpCode.CheckLess or OpCode.CheckGreater
                or OpCode.CheckLessOrEqual or OpCode.CheckGreaterOrEqual:
                return slot > 0 && instruction.Operands.Count == 3
                    && instruction.NativeComparisonSize is 4 or 8 && instruction.NativeComparisonSize <= width
                    && instruction.Operands.Skip(1).All(Scalar);
            case OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide or OpCode.Modulo:
                return slot > 0 && instruction.Operands.Count == 3 && instruction.NativeFloatingPointSize == 0
                    && instruction.NativeArithmeticSize is 4 or 8 && instruction.NativeArithmeticSize <= width
                    && instruction.Operands.Skip(1).All(Scalar);
            case OpCode.And or OpCode.Or or OpCode.Xor or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned:
                var logicalWidth = instruction.NativeLogicalSize != 0 ? instruction.NativeLogicalSize : instruction.NativeArithmeticSize;
                return slot > 0 && instruction.Operands.Count == 3 && instruction.NativeFloatingPointSize == 0
                    && logicalWidth is 4 or 8 && logicalWidth <= width && instruction.Operands.Skip(1).All(Scalar);
            case OpCode.NumericConvert:
                // Preserve explicit conversions as distinct values. A native
                // integer source view may widen then mask a W value back down.
                return slot == 3 && instruction.Operands is [_, TypeAnalysisContext to, TypeAnalysisContext from, _]
                    && Width(to) > 0 && Width(from) >= width
                    && (Width(from) == width || instruction.NativeIntegerSourceView && Width(to) <= width);
            case OpCode.Return:
                return slot == 0 && Width(owner.ReturnType) == width;
            default:
                return false;
        }
    }

    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        // Most methods have no conflicting field-load hint. Avoid definition
        // maps and dominance work until a proven storage-width conflict exists.
        var loads = graph.Instructions.Where(i => i is { OpCode: OpCode.Move,
                Operands: [LocalVariable local, FieldReference field] }
            && Width(local.Type) is var current && current > 0 && Width(field.Field.FieldType) is var produced && produced is 4 or 8
            && current < produced && i.NativeReadSize == produced).ToArray();
        if (loads.Length == 0) return 0;
        var instructions = graph.Instructions.ToArray();
        var wanted = loads.Select(i => (LocalVariable)i.Destination!).ToHashSet();
        var candidates = instructions.Where(i => i.Destination is LocalVariable local && wanted.Contains(local))
            .GroupBy(i => (LocalVariable)i.Destination!).Where(g => g.Count() == 1)
            .Select(g => (Local: g.Key, Definition: g.Single())).ToArray();
        if (candidates.Length == 0) return 0;
        var homes = graph.Blocks.SelectMany(b => b.Instructions.Select((i, n) => (i, b, n)))
            .GroupBy(x => x.i).Where(g => g.Count() == 1).ToDictionary(g => g.Key, g => g.Single());
        var dominance = new DominatorInfo(graph);
        var count = 0;
        foreach (var (local, definition) in candidates)
        {
            var produced = ((FieldReference)definition.Operands[1]).Field.FieldType;
            var width = Width(produced);
            if (width is not (4 or 8) || Width(local.Type) >= width || definition.NativeReadSize != width
                || definition.NativeWriteSize != 0 || definition.NativeFloatingPointSize != 0 || definition.NativeRegisterCopySize != 0
                || local.ParameterIndex >= 0 || local.IsThis || local.IsMethodInfo
                || local.IsReturnBuffer || method.ParameterLocals.Contains(local)
                || !homes.TryGetValue(definition, out var defined)
                || instructions.Any(i => i.ImplicitDefinition is { } d
                    && d.Number == local.Register.Number && d.Name == local.Register.Name)) continue;
            var safe = true; var used = false;
            foreach (var instruction in instructions)
            {
                for (var slot = 0; slot < instruction.Operands.Count; slot++)
                {
                    if (ReferenceEquals(instruction, definition) && slot == 0) continue;
                    var operand = instruction.Operands[slot];
                    var mentions = Mentions(operand, local);
                    if (mentions == false) continue;
                    if (mentions == null || !ReferenceEquals(operand, local)
                        || !homes.TryGetValue(instruction, out var use)
                        || (ReferenceEquals(defined.b, use.b) ? defined.n >= use.n : !dominance.Dominates(defined.b, use.b))
                        || !SafeUse(instruction, slot, width, method)) { safe = false; break; }
                    used = true;
                }
                if (!safe) break;
            }
            if (!safe || !used) continue;
            // Keep the producer's signedness and nominal type. Callee/store
            // contracts still narrow their own argument/value at the boundary.
            local.Type = produced;
            count++;
        }
        return count;
    }
}
