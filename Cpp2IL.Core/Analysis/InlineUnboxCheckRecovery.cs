using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// (BDSP gap-classmeta) IL2CPP's unbox of a value type T inlines its type test: `if (obj->klass->element_class !=
/// T_class->element_class) RaiseInvalidCastException(); p = Object::Unbox(obj)` (obj + 0x10). That test is exactly the one the
/// CLI's `unbox T` performs (element_class is T itself, or for an enum its underlying type, so a boxed enum and its
/// underlying integer unbox into each other in both), so the guard is dropped and the helper call becomes `unbox T`, typed
/// `ref T` - its reads through the pointer then resolve to T's fields.
/// Taken only when: the helper call is the unbox block's first real instruction, its one predecessor ends in the test of
/// [[obj + 0] + 0x40] against [K + 0x40] with K the class handed to the helper (T, a non-nullable value type), the unequal
/// edge is a plain InvalidCastException throw, and obj is the same value in the test and the call. Null stays the
/// method's own explicit check (and `unbox` throws NullReferenceException for it as well).
/// </summary>
public static class InlineUnboxCheckRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8
            || !RuntimeMetadataLayout.IsVerifiedProfile(method.AppContext.UnityVersion)) return 0;
        var changes = 0;
        foreach (var block in graph.Blocks.ToArray())
            if (TryRecover(method, graph, block)) changes++;
        if (changes == 0) return 0;
        graph.RemoveUnreachableBlocks();
        DeadCodeEliminator.Run(method);
        MetadataResolver.ResolveFieldOffsets(method);
        return changes;
    }

    private static TypeAnalysisContext? ClassOf(IOperand operand) => operand switch
    {
        RuntimeClassTypeAnalysisContext klass => klass.RepresentedType,
        LocalVariable { Type: RuntimeClassTypeAnalysisContext klass } => klass.RepresentedType,
        TypeAnalysisContext type and not (RuntimeClassTypeAnalysisContext or RuntimeMethodInfoAnalysisContext
            or RuntimeFieldInfoAnalysisContext or StaticFieldStorageTypeAnalysisContext) => type,
        _ => null,
    };

    private static bool TryRecover(MethodAnalysisContext method, ISILControlFlowGraph graph, Block unboxBlock)
    {
        var call = unboxBlock.Instructions.FirstOrDefault(i => i.OpCode != OpCode.Nop);
        // (gap-memory r23) clang may schedule other reads above the helper call (a lambda's closure loads: Viewer
        // .<AddInstanceItem>b__28): Object::Unbox is pure (obj + 0x10), so it moves first when nothing before it writes one of its
        // operands and those instructions are copies or reads through `this` only (nothing that can throw or call) - `unbox`
        // then makes the type test where the guard made it, before anything else in the block
        if (call is not { OpCode: OpCode.Call, Operands: [StringLiteral { Value: "il2cpp_vm_object_unbox" }, ..] }
            && unboxBlock.Instructions.FirstOrDefault(i => i is { OpCode: OpCode.Call, Operands: [StringLiteral { Value: "il2cpp_vm_object_unbox" }, LocalVariable, ..] }) is { } later)
        {
            var at = unboxBlock.Instructions.IndexOf(later);
            var operands = later.Operands.Skip(1).OfType<LocalVariable>().ToHashSet();
            // (a read through `this` or through a local this block loaded from such a read: a closure chain)
            var derived = new System.Collections.Generic.HashSet<LocalVariable>();
            bool ThisRead(IOperand o) => o is FieldReference { Parent: null } f && (f.Local.IsThis || derived.Contains(f.Local)) || o is FieldReference { Parent: { } p } && ThisRead(p);
            bool Allowed(Instruction i)
            {
                if (i.OpCode == OpCode.Nop) return true;
                if (i is not { OpCode: OpCode.Move, Operands: [LocalVariable to, var from] } || operands.Contains(to)) return false;
                if (ThisRead(from)) { derived.Add(to); return true; }
                // (gap-memory r27) or a field read through any local, which may fault (ComparerKinomi.Compare's `(x as
                // SheetData).ItemNo` scheduled after the guard of y's unbox): the type test stays where the guard made it, before
                // the read, and Object::Unbox itself cannot throw - the native order of the two exceptions is kept
                if (from is FieldReference { Local: not null }) return true;
                return from is LocalVariable or Immediate;
            }
            if (unboxBlock.Instructions.Take(at).All(Allowed))
            {
                unboxBlock.Instructions.RemoveAt(at);
                unboxBlock.Instructions.Insert(0, later);
                call = later;
            }
        }
        if (call is not { OpCode: OpCode.Call, Operands: [StringLiteral { Value: "il2cpp_vm_object_unbox" }, LocalVariable result,
                LocalVariable boxed, var classOperand, ..] }
            || unboxBlock.Predecessors is not [var guard] || guard.Successors.Count != 2) return false;
        var instructions = guard.Instructions;
        if (instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump, Operands: [Block target, LocalVariable flag] } jump) return false;
        var flagAt = instructions.FindLastIndex(i => ReferenceEquals(i.Destination, flag));
        if (flagAt < 0 || instructions[flagAt] is not { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual,
                Operands: [_, LocalVariable left, LocalVariable right] } test) return false;
        var type = ClassOf(classOperand);
        // (gap-misc r2) the helper's X1 is no class (Object::Unbox takes the object only: LoadBytes<SaveData> left the Type of
        // PtrToStructure there): the class the guard tests against - a generic parameter of this method's own context that is one
        // value type in every instantiation at this body (SharedGenericContext.ValueBinding); the CLI's `unbox T` then makes the
        // same exact-type test for that instantiation
        if (type is not { IsValueType: true })
            type = new[] { left, right }.Select(side => GuardClass(instructions, flagAt, side))
                .FirstOrDefault(t => t is GenericParameterTypeAnalysisContext && SharedGenericContext.ValueBinding(method, t) != null);
        if (type == null || type is not GenericParameterTypeAnalysisContext && !type.IsValueType || type.IsEnumType && type.EnumUnderlyingType == null
            || type is ByRefTypeAnalysisContext or PointerTypeAnalysisContext || type.FullName.StartsWith("System.Nullable`1")) return false;
        // which side is the object's element class and which the target's (either order)
        if (!(ObjectElementClass(instructions, flagAt, left, boxed) && TargetElementClass(instructions, flagAt, right, classOperand, type)
              || ObjectElementClass(instructions, flagAt, right, boxed) && TargetElementClass(instructions, flagAt, left, classOperand, type)))
            return false;
        var equalBlock = test.OpCode == OpCode.CheckEqual ? target : guard.Successors.Single(b => !ReferenceEquals(b, target));
        var unequalBlock = guard.Successors.Single(b => !ReferenceEquals(b, equalBlock));
        if (!ReferenceEquals(equalBlock, unboxBlock) || ReferenceEquals(unequalBlock, unboxBlock)
            || !PlainThrow(graph, unequalBlock, "System.InvalidCastException")) return false;
        // the boxed object is not redefined between its class read (in the guard) and the call
        if (instructions.Skip(flagAt).Any(i => ReferenceEquals(i.Destination, boxed))) return false;

        jump.OpCode = OpCode.Jump;
        jump.SetOperands(unboxBlock);
        graph.RemoveEdge(guard, unequalBlock);
        guard.CalculateBlockType();
        call.OpCode = OpCode.Unbox;
        call.SetOperands(result, type, boxed);
        result.Type = new ByRefTypeAnalysisContext(type);
        return true;
    }

    // value = [[boxed + 0] + 0x40], both reads in the guard before the test
    private static bool ObjectElementClass(System.Collections.Generic.List<Instruction> instructions, int before, LocalVariable value, LocalVariable boxed)
    {
        if (before <= 0) return false;
        var at = instructions.FindLastIndex(before - 1, before, i => ReferenceEquals(i.Destination, value));
        if (at < 0 || instructions[at] is not { OpCode: OpCode.Move, NativeReadSize: 8,
                Operands: [_, MemoryOperand { Base: LocalVariable klass, Index: null, Addend: 0x40 }] } || at == 0) return false;
        var klassAt = instructions.FindLastIndex(at - 1, at, i => ReferenceEquals(i.Destination, klass));
        return klassAt >= 0 && instructions[klassAt] is { OpCode: OpCode.Move, NativeReadSize: 8,
                   Operands: [_, MemoryOperand { Base: LocalVariable source, Index: null, Addend: 0 }] }
               && ReferenceEquals(source, boxed)
               && !instructions.Skip(klassAt).Take(before - klassAt).Any(i => ReferenceEquals(i.Destination, boxed));
    }

    // value = [K + 0x40] where K is the class the unbox helper receives (the same local, or a handle of the same type)
    private static bool TargetElementClass(System.Collections.Generic.List<Instruction> instructions, int before, LocalVariable value,
        IOperand classOperand, TypeAnalysisContext type)
    {
        if (before <= 0) return false;
        var at = instructions.FindLastIndex(before - 1, before, i => ReferenceEquals(i.Destination, value));
        if (at < 0 || instructions[at] is not { OpCode: OpCode.Move, NativeReadSize: 8,
                Operands: [_, MemoryOperand { Base: LocalVariable handle, Index: null, Addend: 0x40 }] }) return false;
        if (ReferenceEquals(handle, classOperand)) return true;
        if (ClassOf(handle) is { } typed) return TrivialConstructorRecovery.SameType(typed, type);
        if (at == 0) return false;
        var handleAt = instructions.FindLastIndex(at - 1, at, i => ReferenceEquals(i.Destination, handle));
        return handleAt >= 0 && instructions[handleAt] is { OpCode: OpCode.Move, Operands: [_, var loaded] }
               && ClassOf(loaded) is { } loadedType && TrivialConstructorRecovery.SameType(loadedType, type);
    }

    // the class whose element class `value` is: value = [K + 0x40] in the guard, K's class
    private static TypeAnalysisContext? GuardClass(System.Collections.Generic.List<Instruction> instructions, int before, LocalVariable value)
    {
        if (before <= 0) return null;
        var at = instructions.FindLastIndex(before - 1, before, i => ReferenceEquals(i.Destination, value));
        return at >= 0 && instructions[at] is { OpCode: OpCode.Move, NativeReadSize: 8,
            Operands: [_, MemoryOperand { Base: LocalVariable handle, Index: null, Addend: 0x40 }] } ? ClassOf(handle) : null;
    }

    private static bool PlainThrow(ISILControlFlowGraph cfg, Block block, string type)
    {
        for (var hops = 0; hops < 4 && block.Successors.Count == 1 && !ReferenceEquals(block.Successors[0], cfg.ExitBlock)
            && block.Instructions.All(i => i.OpCode is OpCode.Nop or OpCode.Jump); hops++)
            block = block.Successors[0];
        var instructions = block.Instructions.Where(i => i.OpCode != OpCode.Nop).ToArray();
        return block.Successors.Count == 1 && ReferenceEquals(block.Successors[0], cfg.ExitBlock)
            && (instructions is [{ OpCode: OpCode.Throw, Operands: [TypeAnalysisContext thrownType] }] && thrownType.FullName == type
                || instructions is [{ OpCode: OpCode.Newobj, Operands: [LocalVariable exception, TypeAnalysisContext owner] },
                    { OpCode: OpCode.Throw, Operands: [var thrown] }] && owner.FullName == type && ReferenceEquals(exception, thrown));
    }
}
