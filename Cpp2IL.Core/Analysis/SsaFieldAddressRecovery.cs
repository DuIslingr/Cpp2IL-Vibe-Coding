using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Analysis;

// Normalize an exact pointer-width ADD with single-definition pointer AND root.
// The same local proofs are required after coalescing; arbitrary merged values
// are not accepted merely because they have a plausible type annotation.
// Does not move the memory operation, infer a pointer type, or guess a field.
// The existing metadata resolver owns the resulting [object+offset] access.
public static class SsaFieldAddressRecovery
{
    // (gap-rejects r10) receiversOnly: only loads of an object whose class header is read ([value + 0]: a vtable / class
    // lookup of a virtual call on it) - the early run before the typed stage, which must leave everything else to the run
    // after copy propagation as before
    public static int Run(MethodAnalysisContext method, bool receiversOnly = false)
    {
        if (method.ControlFlowGraph is not { } cfg || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var headerRead = receiversOnly
            ? cfg.Instructions.Where(i => i.OpCode == OpCode.Move && i.Operands.Count == 2 && i.Operands[1] is MemoryOperand { Base: LocalVariable, Index: null, Addend: 0 })
                .Select(i => (LocalVariable)((MemoryOperand)i.Operands[1]).Base!).ToHashSet()
            : null;
        if (!cfg.Instructions.Any(i => i.OpCode == OpCode.Add && i.NativeArithmeticSize == 8)) return 0;
        var definitions = cfg.Instructions.Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!).Where(g => g.Count() == 1)
            .ToDictionary(g => g.Key, g => g.Single());
        var dominance = new DominatorInfo(cfg); var changed = 0;
        var trace = System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_FIELD_ADDRESS_RVA") == method.UnderlyingPointer.ToString("X");
        foreach (var block in cfg.Blocks)
        foreach (var instruction in block.Instructions)
        {
            if (instruction.OpCode != OpCode.Move || instruction.Operands.Count != 2) continue;
            for (var n = 0; n < 2; n++)
            {
                if (headerRead != null && (n != 1 || instruction.Operands[0] is not LocalVariable loaded || !headerRead.Contains(loaded))) continue;
                var width = n == 0 ? instruction.NativeWriteSize : instruction.NativeReadSize;
                if (trace && instruction.Operands[n] is MemoryOperand { Base: LocalVariable probePointer }
                    && definitions.TryGetValue(probePointer, out var probeAddress) && probeAddress.OpCode == OpCode.Add)
                    System.Console.Error.WriteLine("FIELD_ADDRESS index=" + instruction.Index + " width=" + width
                        + " address=" + probeAddress + " native_width=" + probeAddress.NativeArithmeticSize
                        + " source_type=" + (probeAddress.Operands[1] as LocalVariable)?.Type?.Type
                        + " source_writes=" + cfg.Instructions.Count(i => ReferenceEquals(i.Destination, probeAddress.Operands[1])));
                if (width <= 0 || instruction.Operands[n] is not MemoryOperand
                    { Base: LocalVariable pointer, Index: null, Scale: 0 } memory
                    || !definitions.TryGetValue(pointer, out var address)
                    || Flatten(address, definitions) is not { OpCode: OpCode.Add, NativeArithmeticSize: 8,
                        Operands: [_, LocalVariable { Type: { } type } root, Immediate { Value: >= 0 } offset] } flat
                    // (an interior base this+0x80 reaches earlier fields at negative
                    // displacements, [x20,#-0x1c]: only the combined offset must be a field)
                    || offset.Value + memory.Addend < 0 || offset.Value + memory.Addend > int.MaxValue) continue;
                var byrefOwner = type is ByRefTypeAnalysisContext { ElementType: { IsValueType: true } element }
                    && !element.HasAnyGenericParameters() ? element : null;
                // (gap-typetail) a struct method's own `this` is a reference to the struct, typed as the struct itself
                // (SaveBoxData.Clear: p = this + 8 hoisted out of the loop, [p] = this.teamName)
                if (byrefOwner == null && root.IsThis && type.IsValueType && !type.IsEnumType && !TypeSizes.IsScalarValueType(type)
                    && !type.HasAnyGenericParameters() && method.ParameterLocals.Contains(root)) byrefOwner = type;
                if (byrefOwner == null && (type.IsValueType || type.Type is not
                    (Il2CppTypeEnum.IL2CPP_TYPE_CLASS or Il2CppTypeEnum.IL2CPP_TYPE_GENERICINST or Il2CppTypeEnum.IL2CPP_TYPE_STRING))) continue;
                if (cfg.Instructions.Any(i => i.ImplicitDefinition != null
                    && (Equals(i.ImplicitDefinition, pointer.Register) || Equals(i.ImplicitDefinition, root.Register)))) continue;
                var addressOwner = cfg.Blocks.Single(b => b.Instructions.Contains(address));
                bool Before(Instruction definition, Block home, Instruction consumer, Block use)
                    => ReferenceEquals(home, use) ? home.Instructions.IndexOf(definition) < home.Instructions.IndexOf(consumer)
                        : dominance.Dominates(home, use);
                if (!Before(address, addressOwner, instruction, block)) continue;
                var rootWrites = cfg.Instructions.Where(i => ReferenceEquals(i.Destination, root)).ToArray();
                if (!(method.ParameterLocals.Contains(root) && rootWrites.Length == 0))
                {
                    if (rootWrites.Length != 1) continue;
                    var rootOwner = cfg.Blocks.Single(b => b.Instructions.Contains(rootWrites[0]));
                    if (!Before(rootWrites[0], rootOwner, address, addressOwner)) continue;
                }
                var combinedOffset = offset.Value + memory.Addend;
                if (byrefOwner != null)
                {
                    // The pointer phi has already been split by PhiMemoryLoadRecovery.
                    // Replace each original dereference in place; do not hoist loads,
                    // narrow a shared address local, or interpret an address as a value.
                    // An exact, unique metadata field and complete native byte width
                    // are mandatory. In particular no legacy offset-only fallback for
                    // padding, overlapping fields, partial reference reads or open types.
                    var field = NestedFieldAccess.Find(byrefOwner, root, combinedOffset, width, method);
                    if (field == null) continue;
                    instruction.SetOperand(n, field);
                }
                else instruction.SetOperand(n, new MemoryOperand(root, addend: combinedOffset));
                changed++;
            }
        }
        return receiversOnly ? changed : changed + ByRefFieldArgumentRecovery.Run(method);
    }

    // (BDSP fork) `p = this + 0x18; q = p + 8` (an stp xzr, xzr pair, or an inner field of a struct reached through a base
    // pointer): an add of an untyped single-definition add chain is one add of the chain's root and the summed constant.
    // Returns a synthetic Add (never inserted) or the definition itself.
    internal static Instruction Flatten(Instruction address, System.Collections.Generic.IReadOnlyDictionary<LocalVariable, Instruction> definitions)
    {
        // (gap-typetail) a step may be negative (`p = this + 0x18; q = p - 8`: this.m_writePtr at 0x10) when the chain's total
        // is not: the sum of exact 64-bit adds is the same address
        // (gap-dispatch r5) a step may be a SUBTRACT of a constant, and an intermediate base may carry a struct value type
        // (`p = this + 0x70` typed SixAxisSensorState, then `p - 0x50` passed to Vector3.Set: SensorState.Update) - a struct
        // made by 64-bit pointer arithmetic on a reference is that struct's address, the chain goes on to the reference root
        // (gap-memory r13, F6) an intermediate typed as a managed address (Byte&) made by such a step is an address too: a
        // pre-indexed store's writeback (`strb w8, [x19, #0x13]!` = &this.body_type) then `add x0, x19, #1` = &this.hat
        // (MYSTATUS_COMM.SetupFromPlayerWork passed this + 19 + 1 as raw pointer arithmetic)
        bool Intermediate(LocalVariable local) => local.Type == null || AddressTypedAsStruct(local, definitions)
            || local.Type is ByRefTypeAnalysisContext && definitions.TryGetValue(local, out var made) && Step(made).Inner != null;
        if (Step(address) is not ({ } inner, var outer) || !Intermediate(inner))
            return address;
        long total = outer;
        var current = inner;
        for (var depth = 0; depth < 4; depth++)
        {
            if (!definitions.TryGetValue(current, out var definition)
                || Step(definition) is not ({ } next, var step)
                || total > int.MaxValue - step) return address;
            total += step;
            if (!Intermediate(next))
                return total < 0 ? address
                    : new Instruction(address.Index, OpCode.Add, address.Operands[0], next, new Immediate(total)) { NativeArithmeticSize = 8 };
            current = next;
        }
        return address;
    }

    private static (LocalVariable? Inner, long Step) Step(Instruction instruction) => instruction switch
    {
        { OpCode: OpCode.Add, NativeArithmeticSize: 8, Operands: [_, LocalVariable inner, Immediate { Value: > -0x10000 and < int.MaxValue } step] } => (inner, step.Value),
        { OpCode: OpCode.Subtract, NativeArithmeticSize: 8, Operands: [_, LocalVariable inner, Immediate { Value: >= 0 and < 0x10000 } step] } => (inner, -step.Value),
        _ => (null, 0),
    };

    // a local typed as a (non-scalar) struct VALUE whose only definition is 64-bit constant arithmetic on a reference or
    // another such address: no struct value is ever made by an add
    private static bool AddressTypedAsStruct(LocalVariable local, System.Collections.Generic.IReadOnlyDictionary<LocalVariable, Instruction> definitions, int depth = 0)
        => depth < 4 && local.Type is { IsValueType: true, IsEnumType: false } type && !TypeSizes.IsScalarValueType(type)
           && definitions.TryGetValue(local, out var definition) && Step(definition) is ({ } from, _) && !ReferenceEquals(from, local)
           && (from.Type == null || from.Type is ByRefTypeAnalysisContext || from.IsThis
               || from.Type is { IsValueType: false } and not PointerTypeAnalysisContext
               || AddressTypedAsStruct(from, definitions, depth + 1));
}
