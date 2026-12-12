using System.Collections.Generic;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Removes pure instructions whose result is never used. This eliminates, among other things, the
/// dead flag/temporary computations the x86 lifter emits eagerly for every comparison - a single
/// <c>cmp</c>/<c>test</c> produces all of CF/OF/SF/ZF/PF plus scratch temporaries, but the branch
/// that follows only consumes one of them.
///
/// Must run while the graph is still in SSA form (every local is assigned exactly once), so that a
/// global use count of zero is sufficient to prove a definition dead. Instructions are turned into
/// nops rather than spliced out; the structural cleanup happens later, out of SSA, where it is safe
/// for phi nodes.
/// </summary>
public static class DeadCodeEliminator
{
    public static void Run(MethodAnalysisContext method) => Run(method.ControlFlowGraph!);

    public static void Run(ISILControlFlowGraph cfg)
    {
        // Removing a dead definition can make its operands dead in turn, so iterate to a fixpoint.
        // This is monotonic (each pass only nops instructions) and therefore always terminates.
        var changed = true;
        while (changed)
        {
            changed = false;

            var useCounts = CountUses(cfg);

            foreach (var block in cfg.Blocks)
            {
                foreach (var instruction in block.Instructions)
                {
                    // (2026-12-04 gap-boot) MixedWidthStackLoadRecovery's own down-shift of a straddling frame read (mixed_down_N) is
                    // as pure as its up-shift and or: dead, it went with them (GetLocationWork's dead frame-shuffle lanes kept their
                    // heap loads alive). Other logical right shifts stay roots here: array recovery reads some of them
                    // (BallDecoWork.CopyCapsuleData lost its element access when every dead one went)
                    if (!IsRemovable(instruction.OpCode)
                        && !(instruction is { OpCode: OpCode.ShiftRightUnsigned, Destination: LocalVariable { Register.Name: var shifted } }
                             && shifted.StartsWith("mixed_down_", System.StringComparison.Ordinal)))
                        continue;
                    if (HasManagedReadOrArithmeticEffect(instruction))
                        continue;
                    // (gap-dispatch) an indirect call's outgoing stack argument, held until interface recovery has read it
                    if (StackAnalyzer.IsHeldOutgoingStore(instruction))
                        continue;

                    // Only definitions of a register local are candidates. Stores have a memory or
                    // field destination (Destination is not a local) and are never dead.
                    if (instruction.Destination is not LocalVariable destination)
                        continue;

                    if (useCounts.TryGetValue(destination, out var count) && count > 0)
                        continue;

                    instruction.OpCode = OpCode.Nop;
                    instruction.SetOperands();
                    changed = true;
                }
            }
        }
        RemoveUnobservableCycles(cfg);
    }

    // An unused VALUE does not imply an unused OPERATION: managed reads may
    // throw (or trigger a static initializer), and integer division can throw.
    // Synthetic IL2CPP runtime metadata fields are not managed application
    // fields; their separate positively identified guard cleanup still works.
    internal static bool HasManagedReadOrArithmeticEffect(Instruction instruction)
    {
        if(instruction.OpCode is OpCode.Divide or OpCode.Modulo)return true;
        // (gap-classmeta r7) a numeric conversion (never checked: conv.*, not conv.ovf.*) reads its source like a move
        IOperand source;
        if(instruction is {OpCode:OpCode.Move,Operands:[_,var moved]})source=moved;
        else if(instruction is {OpCode:OpCode.NumericConvert,Operands:[_,_,_,var converted]})source=converted;
        else return false;
        // (gap-classmeta r7) an instance field of a struct VALUE local (ldloca; ldfld) cannot throw: the packed halves of a
        // returned pair (Guid._d.._k of NewGuid() / get_Guid()) left dead once the pair is used whole - reads of BCL private
        // fields the player without access checks rejects
        if(source is FieldReference {Field.IsStatic:false,Local.Type:{IsValueType:true} valueType}
            && valueType is not (ByRefTypeAnalysisContext or PointerTypeAnalysisContext))return false;
        if(source is ArrayLength or ArrayAccess or AddressOf {Target:ArrayAccess})return true;
        if(source is AddressOf {Target:FieldReference addressField}
            && (addressField.Field.BackingData!=null || addressField.Field.DeclaringType is InjectedTypeAnalysisContext))return true;
        return source is FieldReference field
            && (field.Field.BackingData!=null || field.Field.DeclaringType is InjectedTypeAnalysisContext)
            && (field.Field.IsStatic || field.Local.Type is not (RuntimeClassTypeAnalysisContext or RuntimeMethodInfoAnalysisContext));
    }

    // Reference counts alone keep an unused loop-carried Phi/copy cycle alive.
    // Mark backwards from observable/possibly-throwing instructions instead.
    // This second pass is deliberately narrower than the legacy removable set:
    // memory/field reads, division, allocation and unknown operands remain roots.
    private static void RemoveUnobservableCycles(ISILControlFlowGraph cfg)
    {
        // (BDSP 2026-12-02) a local's producers as one instruction or (rarely, after SSA) a list, and the used locals through a
        // reused buffer: the same marking with far fewer allocations (dead-code elimination ran ~10 times per method and was
        // ~10% of the generator's allocations)
        var producers = new Dictionary<LocalVariable, object>();
        var instructions = cfg.Instructions;
        foreach (var instruction in instructions)
            if (instruction.Destination is LocalVariable local)
            {
                if (!producers.TryGetValue(local, out var definitions)) producers[local] = instruction;
                else if (definitions is List<Instruction> list) list.Add(instruction);
                else producers[local] = new List<Instruction> { (Instruction)definitions, instruction };
            }
        // Instruction deliberately uses object identity, not structural equality.
        var live = new HashSet<Instruction>();
        var pending = new Queue<Instruction>();
        foreach (var instruction in instructions)
            if (!IsCyclePure(instruction) && live.Add(instruction)) pending.Enqueue(instruction);
        var used = UsedBuffer;
        while (pending.Count > 0)
        {
            used.Clear();
            CollectUsedLocals(pending.Dequeue(), used);
            foreach (var local in used)
                if (producers.TryGetValue(local, out var definitions))
                {
                    if (definitions is List<Instruction> list)
                    {
                        foreach (var definition in list)
                            if (live.Add(definition)) pending.Enqueue(definition);
                    }
                    else if (live.Add((Instruction)definitions)) pending.Enqueue((Instruction)definitions);
                }
        }
        used.Clear();   // (gen-mem) the thread's buffer must not keep this method's locals (and through their types the model) alive
        foreach (var instruction in instructions)
            if (IsCyclePure(instruction) && !live.Contains(instruction))
            {
                instruction.OpCode = OpCode.Nop;
                instruction.SetOperands();
            }
    }

    private static bool IsCyclePure(Instruction instruction)
    {
        if (instruction.Destination is not LocalVariable || !IsRemovable(instruction.OpCode) || StackAnalyzer.IsHeldOutgoingStore(instruction)
            || instruction.OpCode is OpCode.Divide or OpCode.Modulo) return false;
        foreach (var operand in instruction.Operands)
            if (operand is not (LocalVariable or Immediate or FloatLiteral or DoubleLiteral or StringLiteral)) return false;
        return true;
    }

    private static Dictionary<LocalVariable, int> CountUses(ISILControlFlowGraph cfg)
    {
        var counts = new Dictionary<LocalVariable, int>();

        var buffer = UsedBuffer;
        foreach (var block in cfg.Blocks)
            foreach (var instruction in block.Instructions)
            {
                buffer.Clear();
                CollectUsedLocals(instruction, buffer);
                foreach (var used in buffer)
                    counts[used] = counts.TryGetValue(used, out var c) ? c + 1 : 1;
            }
        buffer.Clear();   // (gen-mem) see above

        return counts;
    }

    /// <summary>
    /// Every local read by the instruction. The single write position - a plain local destination -
    /// is excluded. Memory and field operands always contribute their address/object locals as
    /// reads, even when they are the destination of a store.
    /// </summary>
    private static IEnumerable<LocalVariable> UsedLocals(Instruction instruction)
    {
        var destination = instruction.Destination as LocalVariable;

        foreach (var operand in instruction.Operands)
        {
            switch (operand)
            {
                case LocalVariable local when !ReferenceEquals(local, destination):
                    yield return local;
                    break;
                case MemoryOperand memory:
                    if (memory.Base is LocalVariable baseLocal)
                        yield return baseLocal;
                    if (memory.Index is LocalVariable indexLocal)
                        yield return indexLocal;
                    break;
                // A static field access doesn't read the storage pointer it was resolved from, so that
                // pointer (and the class load feeding it) is free to die.
                case FieldReference { RequiresReceiver: true, Local: { } fieldLocal }:
                    yield return fieldLocal;
                    break;
                // Handing out a slot's address is a read of it as far as we can tell, whatever the callee then does with it.
                case AddressOf { Target: LocalVariable addressed }:
                    yield return addressed;
                    break;
                case AddressOf { Target: FieldReference fieldAddress } when fieldAddress.RequiresReceiver:
                    yield return fieldAddress.Local;
                    break;
                case AddressOf { Target: ArrayAccess addressedElement }:
                    foreach (var used in ArrayAccessLocals(addressedElement))
                        yield return used;
                    break;
                case ArrayAccess access:
                    foreach (var used in ArrayAccessLocals(access))
                        yield return used;
                    break;
                case ArrayLength { Array: { } lengthArray }:
                    yield return lengthArray;
                    break;
                // (BDSP fork) the composite operands of the late passes read their parts
                case PointerAccess pointerAccess:
                    yield return pointerAccess.Base;
                    if (pointerAccess.Index is LocalVariable pointerIndex) yield return pointerIndex;
                    break;
                case ConstantTable { Index: LocalVariable tableIndex }:
                    yield return tableIndex;
                    break;
            }
        }
    }

    [System.ThreadStatic] private static List<LocalVariable>? _usedBuffer;
    private static List<LocalVariable> UsedBuffer => _usedBuffer ??= new List<LocalVariable>(8);
    // (gen-mem) the buffer is emptied after each use; one that grew for a huge method is not kept on the thread
    internal static void ResetThread()
    {
        if (_usedBuffer is { Capacity: > 1024 }) _usedBuffer = null;
    }

    /// <summary>UsedLocals(instruction), in the same order, into a list (no iterator per instruction).</summary>
    private static void CollectUsedLocals(Instruction instruction, List<LocalVariable> into)
    {
        var destination = instruction.Destination as LocalVariable;
        foreach (var operand in instruction.Operands)
        {
            switch (operand)
            {
                case LocalVariable local when !ReferenceEquals(local, destination):
                    into.Add(local);
                    break;
                case MemoryOperand memory:
                    if (memory.Base is LocalVariable baseLocal) into.Add(baseLocal);
                    if (memory.Index is LocalVariable indexLocal) into.Add(indexLocal);
                    break;
                case FieldReference { RequiresReceiver: true, Local: { } fieldLocal }:
                    into.Add(fieldLocal);
                    break;
                case AddressOf { Target: LocalVariable addressed }:
                    into.Add(addressed);
                    break;
                case AddressOf { Target: FieldReference fieldAddress } when fieldAddress.RequiresReceiver:
                    into.Add(fieldAddress.Local);
                    break;
                case AddressOf { Target: ArrayAccess addressedElement }:
                    into.Add(addressedElement.Array);
                    if (addressedElement.Index is LocalVariable addressedIndex) into.Add(addressedIndex);
                    break;
                case ArrayAccess access:
                    into.Add(access.Array);
                    if (access.Index is LocalVariable accessIndex) into.Add(accessIndex);
                    break;
                case ArrayLength { Array: { } lengthArray }:
                    into.Add(lengthArray);
                    break;
                case PointerAccess pointerAccess:
                    into.Add(pointerAccess.Base);
                    if (pointerAccess.Index is LocalVariable pointerIndex) into.Add(pointerIndex);
                    break;
                case ConstantTable { Index: LocalVariable tableIndex }:
                    into.Add(tableIndex);
                    break;
            }
        }
    }

    private static IEnumerable<LocalVariable> ArrayAccessLocals(ArrayAccess access)
    {
        yield return access.Array;

        if (access.Index is LocalVariable index)
            yield return index;
    }

    /// <summary>
    /// Opcodes with no side effects, so removing a never-read result is safe. Calls, stores,
    /// returns and branches are intentionally excluded.
    /// </summary>
    private static bool IsRemovable(OpCode opCode) =>
        opCode switch
        {
            OpCode.Move or OpCode.Phi
                or OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide or OpCode.Modulo
                or OpCode.ShiftLeft or OpCode.ShiftRight
                or OpCode.And or OpCode.Or or OpCode.Xor
                or OpCode.Not or OpCode.Negate or OpCode.Absolute
                or OpCode.NumericConvert => true,
            >= OpCode.CheckEqual and <= OpCode.CheckLessOrEqual => true,
            _ => false
        };
}
