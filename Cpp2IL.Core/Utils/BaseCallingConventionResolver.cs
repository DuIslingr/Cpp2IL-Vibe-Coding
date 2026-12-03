using System.Collections.Generic;
using System.Runtime.CompilerServices;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Utils;

public abstract class BaseCallingConventionResolver
{
    public static bool IsFloatingPoint(TypeAnalysisContext type)
        => type == type.AppContext.SystemTypes.SystemSingleType || type == type.AppContext.SystemTypes.SystemDoubleType;

    protected static bool IsFloatingPoint(ParameterAnalysisContext par) => IsFloatingPoint(par.ParameterType);

    // (gap-eh round 5) the float argument lanes a remap took from raw V registers, per call: (the instruction holding the lane
    // value, its operand slot, the V register number). LateHfaReturnRecovery.RepairArgumentLanes checks each against the calls
    // before it (an earlier virtual call's float/HFA return is not modelled in V0..V3)
    public static readonly ConditionalWeakTable<Instruction, List<(Instruction Holder, int Slot, int Lane)>> FloatArgumentLanes = new();

    public abstract Register ReturnRegister(MethodAnalysisContext ctx);

    public abstract bool ReturnsViaHiddenBuffer(MethodAnalysisContext ctx);

    public abstract Register? HiddenReturnBufferRegister(MethodAnalysisContext ctx);

    public abstract IOperand[] ResolveForManaged(MethodAnalysisContext ctx);

    protected abstract (string[] Integer, string[] Float) RawRegisters(ApplicationAnalysisContext app);

    // MSVC style: argument slot n is integer register n or float register n, not both
    protected virtual bool UsesShadowedArgumentSlots(ApplicationAnalysisContext app) => false;

    // false when the return buffer pointer lives outside the argument registers (e.g. arm64 uses x8)
    protected virtual bool HiddenBufferConsumesArgumentSlot => true;

    public IOperand[] ResolveForUnmanaged(ApplicationAnalysisContext app, ulong target)
    {
        // We don't know the callee's signature, so preserve every argument register.

        var (integerRegisters, floatRegisters) = RawRegisters(app);
        return integerRegisters.Concat(floatRegisters).Select(name => (IOperand)new Register(null, name)).ToArray();
    }

    public bool HasRawArgumentLayout(Instruction call, ApplicationAnalysisContext app)
    {
        var (integerRegisters, floatRegisters) = RawRegisters(app);
        var argBase = ArgBase(call);

        if (call.Operands.Count != argBase + integerRegisters.Length + floatRegisters.Length)
            return false;

        for (var i = 0; i < integerRegisters.Length; i++)
            if (RegisterName(call.Operands[argBase + i]) != integerRegisters[i])
                return false;

        for (var i = 0; i < floatRegisters.Length; i++)
            if (RegisterName(call.Operands[argBase + integerRegisters.Length + i]) != floatRegisters[i])
                return false;

        return true;
    }

    // TODO Fix handling of params on the stack here
    // (BDSP 2026-12-01) caller: the method holding `call`. An HFA parameter (Vector3, Color: V lanes) or a 9..16-byte struct
    // (two X registers) is assembled into a typed temp inserted before the call; without a caller such calls are left raw
    // (they used to be mapped to ONE integer register each, shifting every later argument: Graphic.set_color got X1).
    // (gap-dispatch) stackArgument: the value written to the call's outgoing stack slot [sp + offset] of a width (null: unknown),
    // for the parameters AAPCS64 passes on the stack; without it such calls stay raw (as before)
    // (gap-rejects r10) physicalLayout: the caller proved the operands are still the lifted X0..X7 / V0..V7 slots in order
    // (Instruction.HasArm64IndirectArgumentSnapshot before its opcode changed) though SSA copy propagation renamed them - a
    // virtual call resolved after the copies (UIManager.Awake: img.color = new Color(c.r, c.g, c.b, 0f) - X0 became X21, the
    // name check failed and the call kept its raw list: set_color got the MethodInfo in X1 as its Color)
    public void RemapRawArguments(Instruction call, MethodAnalysisContext resolved, MethodAnalysisContext? caller = null,
        System.Func<long, int, IOperand?>? stackArgument = null, bool physicalLayout = false)
    {
        var app = resolved.AppContext;

        if (!(physicalLayout && call.Operands.Count == ArgBase(call) + RawRegisters(app).Integer.Length + RawRegisters(app).Float.Length)
            && !HasRawArgumentLayout(call, app))
            return;

        var (integerRegisters, floatRegisters) = RawRegisters(app);
        var argBase = ArgBase(call);

        var aggregates = resolved.Parameters.Select(p => Aggregate(p.ParameterType)).ToArray();
        if (aggregates.Any(a => a != AggregateKind.None) && (UsesShadowedArgumentSlots(app) || caller?.ControlFlowGraph == null
            || caller.ControlFlowGraph.Blocks.FirstOrDefault(b => b.Instructions.Contains(call)) == null))
            return;
        var slots = new List<(bool IsFloat, bool Emit)>();
        if (ReturnsViaHiddenBuffer(resolved) && HiddenBufferConsumesArgumentSlot)
            slots.Add((false, false));
        if (!resolved.IsStatic)
            slots.Add((false, true));
        foreach (var parameter in resolved.Parameters)
            slots.Add((IsFloatingPoint(parameter), true));
        slots.Add((false, true)); // the MethodInfo argument
        if (aggregates.Any(a => a != AggregateKind.None))
        {
            RemapWithAggregates(call, resolved, caller!, integerRegisters.Length, argBase, stackArgument);
            return;
        }

        var operands = new List<IOperand>(argBase + slots.Count);
        for (var i = 0; i < argBase; i++)
            operands.Add(call.Operands[i]);

        if (UsesShadowedArgumentSlots(app))
        {
            for (var slot = 0; slot < slots.Count && slot < integerRegisters.Length; slot++)
                if (slots[slot].Emit)
                    operands.Add(call.Operands[argBase + (slots[slot].IsFloat ? integerRegisters.Length + slot : slot)]);
        }
        else
        {
            // independent integer/float counters
            var (integer, floating) = (0, 0);
            var recorded = caller != null ? Lanes(call) : null;

            foreach (var (isFloat, emit) in slots)
            {
                if (isFloat ? floating >= floatRegisters.Length : integer >= integerRegisters.Length)
                    break;

                var lane = floating;
                var operand = call.Operands[argBase + (isFloat ? integerRegisters.Length + floating++ : integer++)];
                if (emit)
                {
                    if (isFloat) recorded?.Add((call, operands.Count, lane));
                    operands.Add(operand);
                }
            }
        }

        call.SetOperands(operands);
    }

    private static List<(Instruction Holder, int Slot, int Lane)> Lanes(Instruction call)
    {
        var list = FloatArgumentLanes.GetOrCreateValue(call);
        list.Clear();
        return list;
    }

    protected static int ArgBase(Instruction call) => call.OpCode is OpCode.CallVoid ? 1 : 2;

    private static string? RegisterName(IOperand operand) => operand switch
    {
        Register register => register.Name,
        LocalVariable { Register.Name: var name } => name,
        _ => null
    };

    private enum AggregateKind { None, Hfa, Pair }

    private static AggregateKind Aggregate(TypeAnalysisContext type)
    {
        if (!type.IsValueType || type.IsEnumType || IsFloatingPoint(type) || TypeSizes.IsScalarValueType(type)) return AggregateKind.None;
        if (Arm64HfaLayout.Fields(type) != null) return AggregateKind.Hfa;
        if (type is GenericInstanceTypeAnalysisContext || type.HasAnyGenericParameters()) return AggregateKind.None;
        return TypeSizes.UnboxedSize(type, 8) is >= 9 and <= 16 ? AggregateKind.Pair : AggregateKind.None;
    }

    // AAPCS64 with independent counters: an HFA of k lanes takes V[f..f+k) when they fit, a 9..16-byte struct X[n], X[n+1]
    // when both fit (else it is on the stack, and so is everything after it: not remapped). Each aggregate becomes a typed
    // temp assembled before the call from those raw operands.
    private void RemapWithAggregates(Instruction call, MethodAnalysisContext resolved, MethodAnalysisContext caller, int integerCount, int argBase,
        System.Func<long, int, IOperand?>? stackArgument = null)
    {
        long stack = 0;   // AAPCS64 NSAA: each stack argument in 8-byte units (an HFA: its lanes packed, rounded up to 8)
        var app = resolved.AppContext;
        var system = app.SystemTypes;
        var graph = caller.ControlFlowGraph!;
        var block = graph.Blocks.First(b => b.Instructions.Contains(call));
        var prefix = new List<Instruction>();
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        LocalVariable Temp(string stem, TypeAnalysisContext type)
        {
            var name = stem + nextIndex;
            var local = new LocalVariable(name, new Register(null, name), type);
            caller.Locals.Add(local);
            return local;
        }
        IOperand Raw(bool isFloat, int index) => call.Operands[argBase + (isFloat ? integerCount + index : index)];
        var laneUses = new List<(Instruction Holder, int Slot, int Lane)>();
        var operands = new List<IOperand>();
        for (var i = 0; i < argBase; i++) operands.Add(call.Operands[i]);
        var (integer, floating) = (0, 0);
        if (ReturnsViaHiddenBuffer(resolved) && HiddenBufferConsumesArgumentSlot) integer++;
        if (!resolved.IsStatic) operands.Add(Raw(false, integer++));
        foreach (var parameter in resolved.Parameters)
        {
            var type = parameter.ParameterType;
            switch (Aggregate(type))
            {
                case AggregateKind.Hfa:
                {
                    var lanes = Arm64HfaLayout.Fields(type)!;
                    var onStack = floating + lanes.Length > 8;
                    if (onStack && stackArgument == null) return;
                    if (onStack) floating = 8;
                    var value = Temp("hfa_argument_", type);
                    // (gap-classmeta r7) every lane read from one frame region right before the call: the whole slot value
                    if (!onStack && Cpp2IL.Core.Analysis.FrameSlotAggregateArgument.WholeHfa(graph, block, call,
                            lanes.Select((lane, k) => (Raw(true, floating + k), (long)lane.Offset)).ToList(), TypeSizes.UnboxedSize(type, 8)) is { } wholeSlot)
                    {
                        var whole = new Instruction(nextIndex++, OpCode.Move, value, wholeSlot);
                        Cpp2IL.Core.Analysis.FrameSlotAggregateArgument.Register(whole, type);
                        prefix.Add(whole);
                        floating += lanes.Length;
                        operands.Add(value);
                        break;
                    }
                    prefix.Add(new Instruction(nextIndex++, OpCode.Move, value, new DefaultStructValue(type)));
                    var laneEnd = 0L;
                    foreach (var lane in lanes)
                    {
                        var width = lane.FieldType == system.SystemSingleType ? 4 : 8;
                        if (Cpp2IL.Core.Analysis.NestedFieldAccess.Find(type, value, lane.Offset, width, caller) is not { } field) return;
                        if (onStack)
                        {
                            if (stackArgument!(stack + lane.Offset, width) is not { } slotValue) return;
                            prefix.Add(new Instruction(nextIndex++, OpCode.Move, field, slotValue));
                            laneEnd = System.Math.Max(laneEnd, lane.Offset + width);
                            continue;
                        }
                        var laneMove = new Instruction(nextIndex++, OpCode.Move, field, Raw(true, floating));
                        laneUses.Add((laneMove, 1, floating++));
                        prefix.Add(laneMove);
                    }
                    if (onStack) stack += (laneEnd + 7) & ~7L;
                    operands.Add(value);
                    break;
                }
                case AggregateKind.Pair:
                {
                    if (integer + 2 > 8) return;
                    var low = Raw(false, integer++); var high = Raw(false, integer++);
                    var value = Temp("pair_argument_", type);
                    prefix.Add(new Instruction(nextIndex++, OpCode.Move, value, new DefaultStructValue(type)));
                    foreach (var field in type.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0))
                    {
                        var fieldType = field.FieldType.IsEnumType ? field.FieldType.EnumUnderlyingType! : field.FieldType;
                        var size = !fieldType.IsValueType ? 8 : TypeSizes.UnboxedSize(fieldType, 8);
                        var offset = field.Offset;
                        // a field must sit inside one register; floats inside an integer register are not modelled
                        if (size is not (1 or 2 or 4 or 8) || offset / 8 != (offset + size - 1) / 8 || IsFloatingPoint(fieldType)
                            || fieldType.IsValueType && !TypeSizes.IsScalarValueType(fieldType)) return;
                        var source = offset < 8 ? low : high;
                        var reference = new FieldReference(field, value, offset);
                        if (size == 8) { prefix.Add(new Instruction(nextIndex++, OpCode.Move, reference, source)); continue; }
                        var bits = Temp("pair_bits_", system.SystemUInt64Type);
                        prefix.Add(new Instruction(nextIndex++, OpCode.Move, bits, source));
                        IOperand shifted = bits;
                        if (offset % 8 != 0)
                        {
                            var moved = Temp("pair_shifted_", system.SystemUInt64Type);
                            prefix.Add(new Instruction(nextIndex++, OpCode.ShiftRightUnsigned, moved, bits, new Immediate(offset % 8 * 8)));
                            shifted = moved;
                        }
                        var narrow = Temp("pair_lane_", fieldType);
                        prefix.Add(new Instruction(nextIndex++, OpCode.NumericConvert, narrow, fieldType, system.SystemUInt64Type, shifted));
                        prefix.Add(new Instruction(nextIndex++, OpCode.Move, reference, narrow));
                    }
                    operands.Add(value);
                    break;
                }
                default:
                    if (IsFloatingPoint(type) ? floating >= 8 : integer >= 8)
                    {
                        // a scalar on the stack: its own 8-byte slot, the value in its low bytes
                        var width = !type.IsValueType ? 8 : type.IsEnumType ? TypeSizes.UnboxedSize(type.EnumUnderlyingType!, 8) : TypeSizes.UnboxedSize(type, 8);
                        if (stackArgument == null || width is not (1 or 2 or 4 or 8) || stackArgument(stack, (int)width) is not { } slotValue) return;
                        operands.Add(slotValue);
                        stack += 8;
                        if (!IsFloatingPoint(type)) integer = 8;
                        break;
                    }
                    if (IsFloatingPoint(type)) { laneUses.Add((call, operands.Count, floating)); operands.Add(Raw(true, floating++)); }
                    else operands.Add(Raw(false, integer++));
                    break;
            }
        }
        if (integer >= 8) return;
        operands.Add(Raw(false, integer)); // the MethodInfo argument
        block.Instructions.InsertRange(block.Instructions.IndexOf(call), prefix);
        foreach (var branch in graph.Instructions)
        for (var slot = 0; slot < branch.Operands.Count; slot++)
            if (ReferenceEquals(branch.Operands[slot], call)) branch.SetOperand(slot, prefix[0]);
        call.SetOperands(operands);
        Lanes(call).AddRange(laneUses);
    }
}
