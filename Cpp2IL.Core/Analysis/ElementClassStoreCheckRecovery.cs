using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// (BDSP gap-classmeta) IL2CPP's stelem.ref: ArrayElementTypeCheck(array, value) - `value != null &&
/// !IsInst(value, array->klass->element_class)` throws ArrayTypeMismatchException - then SetAt(index, value). The check is
/// exactly the one the CLI's stelem performs, so it can be dropped when the stelem itself was recovered: on the only way
/// on from the check, before anything observable happens, the same value is stored into the same array.
///
/// CovariantArrayStoreRecovery proves this with a fixed shape of the success path (one recognised bounds check whose
/// index must match the store's). This pass is the general form it leaves behind: the success path may hold any pure
/// local computation (copies of the array or the value, the element address clang computes for the write barrier, an
/// induction-variable index, re-read lengths, flag arithmetic) and any number of conditional exits to a plain
/// IndexOutOfRangeException throw (whatever their condition: IL2CPP puts only SetAt's bounds check between the two, and
/// stelem checks the bounds itself). The element type check does not depend on the index, so the index is not compared.
/// Refused: a call, a store, a memory read (other than the array's own length), a division that can fault, a phi, a return
/// or another throw on the way; the array or the value redefined after they were tested; the test's result used
/// anywhere but its own branch; a failure edge that is not a plain ArrayTypeMismatchException throw.
/// </summary>
public static class ElementClassStoreCheckRecovery
{
    private const int MaxPathBlocks = 12;

    public static int Run(MethodAnalysisContext method)
    {
        var app = method.AppContext;
        if (app.Binary.PointerSizeBytes != 8 || !RuntimeMetadataLayout.IsVerifiedProfile(app.UnityVersion)
            || method.ControlFlowGraph is not { } cfg) return 0;
        try { if (app.GetOrCreateKeyFunctionAddresses().il2cpp_vm_object_is_inst == 0) return 0; }
        catch (System.Exception) { return 0; }
        List<Block>? guards = null;
        foreach (var block in cfg.Blocks)
            if (block.Instructions.Any(IsTypeCheck)) (guards ??= []).Add(block);
        if (guards == null) return 0;
        var uses = Uses(cfg);
        TraceName = method.FullName;
        var changes = 0;
        foreach (var guard in guards)
            if (TryRecover(cfg, guard, uses)) changes++;
        if (changes == 0) return 0;
        cfg.RemoveUnreachableBlocks();
        DeadCodeEliminator.Run(method);
        return changes;
    }

    private static bool IsTypeCheck(Instruction i) => i is { OpCode: OpCode.Call,
        Operands: [StringLiteral { Value: "il2cpp_vm_object_is_inst" }, LocalVariable, _, LocalVariable, ..] };

    // every reachable instruction reading each local (not as its plain destination)
    private static Dictionary<LocalVariable, List<Instruction>> Uses(ISILControlFlowGraph cfg)
    {
        var map = new Dictionary<LocalVariable, List<Instruction>>(ReferenceEqualityComparer.Instance);
        var found = new List<LocalVariable>();
        foreach (var instruction in cfg.Instructions)
        {
            found.Clear();
            foreach (var operand in instruction.Operands)
                if (!(operand is LocalVariable && ReferenceEquals(operand, instruction.Destination))) Locals(operand, found);
            foreach (var local in found)
            {
                if (!map.TryGetValue(local, out var list)) map[local] = list = [];
                if (!list.Contains(instruction)) list.Add(instruction);
            }
        }
        return map;
    }

    private static void Locals(IOperand? operand, List<LocalVariable> into)
    {
        switch (operand)
        {
            case LocalVariable local: into.Add(local); break;
            case MemoryOperand memory: Locals(memory.Base, into); Locals(memory.Index, into); break;
            case ArrayAccess access: into.Add(access.Array); Locals(access.Index, into); break;
            case ArrayLength length: into.Add(length.Array); break;
            case FieldReference field: into.Add(field.Local); Locals(field.Parent, into); break;
            case AddressOf address: Locals(address.Target, into); break;
            case PointerAccess pointer: into.Add(pointer.Base); Locals(pointer.Index, into); break;
            case PinnedArrayAddress pinned: into.Add(pinned.Array); break;
            case PinnedStringAddress pinnedString: into.Add(pinnedString.Text); break;
            case ConstantTable table: Locals(table.Index, into); break;
        }
    }

    private static bool TryRecover(ISILControlFlowGraph cfg, Block guard, Dictionary<LocalVariable, List<Instruction>> uses)
    {
        var instructions = guard.Instructions;
        var calls = instructions.Where(i => i.IsCall || i.OpCode == OpCode.IndirectCall).ToArray();
        if (calls is not [{ Operands: [StringLiteral { Value: "il2cpp_vm_object_is_inst" }, LocalVariable result,
                var valueOperand, LocalVariable handle, ..] } call]
            || valueOperand is not (LocalVariable or StringLiteral)) return Fail(93);
        var value = valueOperand as LocalVariable;
        var literal = valueOperand as StringLiteral?;
        var callAt = instructions.IndexOf(call);
        // handle = [klass + 0x40] (element_class) and klass = [array + 0] (the object's class), both read in this block
        // before the call
        var handleAt = LastDefinition(instructions, handle, callAt);
        if (handleAt < 0 || instructions[handleAt] is not { OpCode: OpCode.Move, NativeReadSize: 8,
                Operands: [_, MemoryOperand { Base: LocalVariable klass, Index: null, Addend: 0x40 }] }) return Fail(99);
        var klassAt = LastDefinition(instructions, klass, handleAt);
        if (klassAt < 0 || instructions[klassAt] is not { OpCode: OpCode.Move, NativeReadSize: 8,
                Operands: [_, MemoryOperand { Base: LocalVariable array, Index: null, Addend: 0 }] }) return Fail(102);
        if (array.Type is not SzArrayTypeAnalysisContext arrayType || arrayType.ElementType.IsValueType
            || arrayType.ElementType is ByRefTypeAnalysisContext
            || value?.Type is { IsValueType: true } or ByRefTypeAnalysisContext
            || klass.Type != null && (klass.Type is not RuntimeClassTypeAnalysisContext known
                || !TrivialConstructorRecovery.SameType(known.RepresentedType, arrayType))) return Fail(107);
        // nothing between the class read and the block's end may redefine the array, and nothing after the call the value
        for (var n = klassAt + 1; n < instructions.Count; n++)
            if (ReferenceEquals(instructions[n].Destination, array)
                || n > callAt && value != null && ReferenceEquals(instructions[n].Destination, value)
                || n < callAt && n != handleAt && ReferenceEquals(instructions[n].Destination, handle)) return Fail(112);
        // the rest of the block stays as it is (it runs before the branch either way); only the result must not reach it
        if (instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump, Operands: [Block target, LocalVariable condition] } jump
            || guard.Successors.Count != 2 || !guard.Successors.Contains(target)) return Fail(118);
        var dependent = new HashSet<LocalVariable>(ReferenceEqualityComparer.Instance) { result };
        Instruction? test = null;
        for (var n = callAt + 1; n < instructions.Count - 1; n++)
        {
            var i = instructions[n];
            var read = new List<LocalVariable>();
            foreach (var operand in i.Operands)
                if (!(operand is LocalVariable && ReferenceEquals(operand, i.Destination))) Locals(operand, read);
            if (!read.Any(dependent.Contains)) continue;
            if (i.Destination is not LocalVariable d) return Fail(125);
            if (i is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, LocalVariable left, Immediate { Value: 0 }] }
                && ReferenceEquals(left, result) && test == null) test = i;
            else if (i is not { OpCode: OpCode.Not, Operands: [_, LocalVariable] }) return Fail(128);
            dependent.Add(d);
        }
        if (test == null || !dependent.Contains(condition)) return Fail(131);
        foreach (var local in dependent)
            if (uses.TryGetValue(local, out var readers) && readers.Any(r => !instructions.Contains(r))) return Fail(133);
        // which way is "is an instance": the condition is the test, negated by each Not in its chain
        var invert = false;
        IOperand cursor = condition;
        for (var depth = 0; depth < 8 && !ReferenceEquals(cursor, test.Destination); depth++)
        {
            var definition = instructions.Take(instructions.Count - 1).LastOrDefault(i => ReferenceEquals(i.Destination, cursor));
            if (definition is not { OpCode: OpCode.Not, Operands: [_, LocalVariable inner] }) return Fail(140);
            invert = !invert; cursor = inner;
        }
        if (!ReferenceEquals(cursor, test.Destination)) return Fail(143);
        var jumpsWhenInstance = (test.OpCode == OpCode.CheckNotEqual) != invert;
        var success = jumpsWhenInstance ? target : guard.Successors.Single(b => !ReferenceEquals(b, target));
        var failure = guard.Successors.Single(b => !ReferenceEquals(b, success));
        if (ReferenceEquals(success, failure) || !PlainThrow(cfg, failure, "System.ArrayTypeMismatchException")) return Fail(147);
        // copies of the array (after its class was read) or of the value (after the call) made in the guard block itself
        var arrays = new HashSet<LocalVariable>(ReferenceEqualityComparer.Instance) { array };
        var values = new HashSet<LocalVariable>(ReferenceEqualityComparer.Instance);
        if (value != null) values.Add(value);
        for (var n = klassAt + 1; n < instructions.Count; n++)
        {
            if (instructions[n].Destination is not LocalVariable written) continue;
            arrays.Remove(written); values.Remove(written);
            if (instructions[n] is { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] })
            {
                if (arrays.Contains(copied)) arrays.Add(written);
                else if (n > callAt && values.Contains(copied)) values.Add(written);
            }
            else if (n > callAt && literal != null && instructions[n] is { OpCode: OpCode.Move, Operands: [_, StringLiteral same] }
                && same.Value == literal.Value.Value) values.Add(written);
        }
        if (!arrays.Contains(array) || value != null && !values.Contains(value)) return Fail(148);
        if (!StoreFollows(cfg, success, arrays, values, literal)) return Fail(148);

        call.OpCode = OpCode.Nop; call.SetOperands();
        jump.OpCode = OpCode.Jump; jump.SetOperands(success);
        cfg.RemoveEdge(guard, failure);
        guard.CalculateBlockType();
        return true;
    }

    [System.ThreadStatic] internal static string? TraceName;
    // CPP2IL_TRACE_ELEMENT_CHECK=<substring of the method's full name>: the line of each refusal
    private static bool Fail(int line)
    {
        if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_ELEMENT_CHECK") is { } filter && TraceName?.Contains(filter) == true)
            System.Console.Error.WriteLine("element check refused L" + line + " " + TraceName);
        return false;
    }

    private static int LastDefinition(List<Instruction> instructions, LocalVariable local, int before)
    {
        for (var n = before - 1; n >= 0; n--)
            if (ReferenceEquals(instructions[n].Destination, local)) return n;
        return -1;
    }

    // From the guard's success edge: pure local computation and exits to plain IndexOutOfRange throws until a store of the
    // value (or a copy made on the way) into the array (or a copy) - on every path that does not throw (clang may branch on
    // an unrelated pure test, e.g. the next store's null check, before this store; each way on must reach it).
    private static bool StoreFollows(ISILControlFlowGraph cfg, Block success, HashSet<LocalVariable> arrays, HashSet<LocalVariable> values,
        StringLiteral? literal)
    {
        var budget = MaxPathBlocks;
        return Reaches(success, arrays, values, []);

        bool Reaches(Block current, HashSet<LocalVariable> arrays, HashSet<LocalVariable> values, HashSet<Block> onPath)
        {
            if (--budget < 0 || !onPath.Add(current) || ReferenceEquals(current, cfg.ExitBlock)) return Fail(201);
            if (current.Instructions.Any(i => i.OpCode == OpCode.Phi)) return Fail(202);
            foreach (var instruction in current.Instructions)
            {
                if (instruction is { OpCode: OpCode.Move, Operands: [ArrayAccess access, var stored] })
                    return arrays.Contains(access.Array)
                        && (stored is LocalVariable s && values.Contains(s) || stored is StringLiteral l && l.Value == literal?.Value)
                        && PureOperand(access.Index, arrays) || Fail(206);
                if (instruction.OpCode is OpCode.Nop or OpCode.Jump or OpCode.ConditionalJump) continue;
                if (!Pure(instruction, arrays))
                {
                    if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_ELEMENT_CHECK") is { } f && TraceName?.Contains(f) == true)
                        System.Console.Error.WriteLine("  impure: " + instruction);
                    return Fail(213);
                }
                var destination = (LocalVariable)instruction.Destination!;
                if (instruction is { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] }
                    && !arrays.Contains(destination) && !values.Contains(destination))
                {
                    if (arrays.Contains(copied)) { arrays.Add(destination); continue; }
                    if (values.Contains(copied)) { values.Add(destination); continue; }
                }
                if (instruction is { OpCode: OpCode.Move, Operands: [_, StringLiteral copiedLiteral] } && literal != null
                    && copiedLiteral.Value == literal.Value.Value && !arrays.Contains(destination) && !values.Contains(destination))
                { values.Add(destination); continue; }
                // a redefinition of the array or the value (or a copy of either) ends the proof
                if (arrays.Contains(destination) || values.Contains(destination)) return Fail(228);
            }
            if (current.Successors.Count > 1 && current.Instructions.LastOrDefault()?.OpCode != OpCode.ConditionalJump) return Fail(230);
            var next = current.Successors.Where(b => !PlainThrow(cfg, b, "System.IndexOutOfRangeException")).ToArray();
            if (next.Length == 0) return Fail(232);
            foreach (var block in next)
                if (!Reaches(block, next.Length == 1 ? arrays : new(arrays, ReferenceEqualityComparer.Instance),
                        next.Length == 1 ? values : new(values, ReferenceEqualityComparer.Instance),
                        next.Length == 1 ? onPath : new(onPath))) return false;
            return true;
        }
    }

    // a local computation that cannot fault and has no effect but its own destination
    private static bool Pure(Instruction instruction, HashSet<LocalVariable> arrays)
    {
        if (instruction.Destination is not LocalVariable || instruction.NativeWriteSize != 0) return false;
        switch (instruction.OpCode)
        {
            case OpCode.Move: case OpCode.Add: case OpCode.Subtract: case OpCode.Multiply: case OpCode.And: case OpCode.Or:
            case OpCode.Xor: case OpCode.Not: case OpCode.Negate: case OpCode.ShiftLeft: case OpCode.ShiftRight:
            case OpCode.ShiftRightUnsigned: case OpCode.NumericConvert:
            case >= OpCode.CheckEqual and <= OpCode.CheckLessOrEqual:
                break;
            case OpCode.Divide: case OpCode.Modulo:
                if (instruction.Operands is not [_, _, Immediate { Value: not 0 and not -1 }]) return false;
                break;
            default: return false;
        }
        // a read of memory is pure only as the array's own length (the array is not null: its class was read)
        if (instruction.NativeReadSize != 0 && instruction.Operands is not [_, ArrayLength]) return false;
        for (var n = 1; n < instruction.Operands.Count; n++)
            if (!PureOperand(instruction.Operands[n], arrays)) return false;
        return true;
    }

    private static bool PureOperand(IOperand operand, HashSet<LocalVariable> arrays) => operand switch
    {
        LocalVariable or Immediate or FloatLiteral or DoubleLiteral or StringLiteral or TypeAnalysisContext => true,
        ArrayLength length => arrays.Contains(length.Array),
        _ => false,
    };

    private static bool PlainThrow(ISILControlFlowGraph cfg, Block block, string type)
    {
        for (var hops = 0; hops < 4 && block.Successors.Count == 1 && !ReferenceEquals(block.Successors[0], cfg.ExitBlock)
            && block.Instructions.All(i => i.OpCode is OpCode.Nop or OpCode.Jump); hops++)
            block = block.Successors[0];
        var instructions = block.Instructions.Where(i => i.OpCode != OpCode.Nop).ToArray();
        return block.Successors.Count == 1 && ReferenceEquals(block.Successors[0], cfg.ExitBlock)
            && instructions is [{ OpCode: OpCode.Newobj, Operands: [LocalVariable exception, TypeAnalysisContext owner] },
                { OpCode: OpCode.Throw, Operands: [var thrown] }]
            && owner.FullName == type && ReferenceEquals(exception, thrown);
    }
}
