using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) `fixed (byte* p = m_pCoreData)` lifts as P = array + 0x20 into a POINTER-typed local (the element data):
// object + int, which no verifier accepts. Rewritten to the pinned address of array[0] (PinnedArrayAddress; the IL yields
// null for a null or empty array, as the native add is only kept when the surrounding code saw a non-empty array).
public static class FixedArrayPointerRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var count = 0;
        // (BDSP fork) `((CoreDataHeader*)p)->fuseiTamagoFlag`: the pinned address became the receiver of a struct method, so the
        // call typed it as the STRUCT. A local defined as array + 0x20 is an address, never a struct value: it (and every local
        // copy-connected to it whose definitions are copies of the set or a null) is a pointer to that struct.
        // (BDSP fork 2026-12-02) the seed itself may still be untyped and only a COPY of it typed as the struct (header = p
        // after a null/empty test: `p = arr + 0x20; header = len != 0 ? p : default`), and the null arm may have become
        // default(Struct) (an initobj) once the struct type was known: both are the same pointer set
        foreach (var add in graph.Instructions.ToArray())
        {
            if (add is not { OpCode: OpCode.Add, Operands: [LocalVariable seed, LocalVariable { Type: SzArrayTypeAnalysisContext }, Immediate { Value: 0x20 }] }
                || seed.Type is not (null or { IsValueType: true, IsEnumType: false })) continue;
            var set = new System.Collections.Generic.HashSet<LocalVariable> { seed };
            static bool Member(LocalVariable l) => l.Type is null or { IsValueType: true, IsEnumType: false };
            for (var grew = true; grew;)
            {
                grew = false;
                foreach (var copy in graph.Instructions)
                    if (copy is { OpCode: OpCode.Move, Operands: [LocalVariable to, LocalVariable from] }
                        && Member(to) && Member(from) && (set.Contains(from) || set.Contains(to)) && (set.Add(to) | set.Add(from))) grew = true;
            }
            var structTypes = set.Where(l => l.Type != null).Select(l => l.Type!).ToList();
            if (structTypes.Count == 0 || structTypes.Any(t => !TrivialConstructorRecovery.SameType(t, structTypes[0]))) continue;
            var structType = structTypes[0];
            if (TypeSizes.IsScalarValueType(structType) || structType.HasAnyGenericParameters()) continue;
            // every definition of a member: an array + 0x20 add, a copy of a member, or a null (0 / default(Struct))
            var definitions = set.SelectMany(l => graph.Instructions.Where(i => ReferenceEquals(i.Destination, l))).ToList();
            if (!definitions.All(d => d is { OpCode: OpCode.Add, Operands: [_, LocalVariable { Type: SzArrayTypeAnalysisContext }, Immediate { Value: 0x20 }] }
                    || d is { OpCode: OpCode.Move, Operands: [_, LocalVariable src] } && set.Contains(src)
                    || d is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 }] }
                    || d is { OpCode: OpCode.Move, Operands: [_, DefaultStructValue zero] } && TrivialConstructorRecovery.SameType(zero.Type, structType))) continue;
            // (the new shapes only - an untyped member or a default(Struct) null:) no member may be a struct VALUE elsewhere:
            // copied to/from another struct local, stored as a field, passed by value; only a receiver of the struct's own method
            var novel = set.Any(l => l.Type == null) || definitions.Any(d => d is { Operands: [_, DefaultStructValue] });
            if (novel && graph.Instructions.Any(i => i.Operands.Skip(i.Destination != null ? 1 : 0).Any(o => o is LocalVariable l && set.Contains(l))
                    && !(i is { OpCode: OpCode.Move, Operands: [LocalVariable to2, LocalVariable] } && set.Contains(to2))
                    // pointer arithmetic from it (byte* blocks = p + CoreDataHeader.SIZE)
                    && !(i is { OpCode: OpCode.Add or OpCode.Subtract, Operands: [LocalVariable { Type: PointerTypeAnalysisContext }, LocalVariable, Immediate] })
                    && !(i.IsCall && i.Operands.Skip(i.OpCode == OpCode.CallVoid ? 1 : 2).FirstOrDefault() is LocalVariable receiver && set.Contains(receiver)
                        && i.Operands.Skip(i.OpCode == OpCode.CallVoid ? 2 : 3).All(o => o is not LocalVariable other || !set.Contains(other))
                        && i.Operands[0] is MethodAnalysisContext { IsStatic: false } callee && TrivialConstructorRecovery.SameType(callee.DeclaringType, structType)))) continue;
            var pointerType = structType.MakePointerType();
            foreach (var l in set) l.Type = pointerType;
            foreach (var d in definitions.Where(d => d is { Operands: [_, DefaultStructValue] }))
                d.SetOperand(1, new Immediate(0));
        }
        // ... and an UNTYPED array + 0x20 over a scalar-element array is the element data: element* (single definition)
        foreach (var add in graph.Instructions)
            if (add is { OpCode: OpCode.Add, Operands: [LocalVariable { Type: null } untyped, LocalVariable { Type: SzArrayTypeAnalysisContext { ElementType: { IsValueType: true } untypedElement } }, Immediate { Value: 0x20 }] }
                && TypeSizes.IsScalarValueType(untypedElement.IsEnumType ? untypedElement.EnumUnderlyingType ?? untypedElement : untypedElement)
                && graph.Instructions.Count(i => ReferenceEquals(i.Destination, untyped)) == 1)
                untyped.Type = untypedElement.MakePointerType();
        // (BDSP fork 2026-12-02) a pointer merged with a null on another arm (`p = len != 0 ? &arr[0] : null`, then [p]): an untyped
        // local every definition of which is 0 or a copy of the same pointer type is that pointer (GetPersonalRnd's return [p])
        // (BDSP 2026-12-02) each local's definitions from one index (only types change in this loop, never an instruction):
        // a scan of the graph per untyped local was quadratic on huge methods
        var definitionsOf = new System.Collections.Generic.Dictionary<LocalVariable, System.Collections.Generic.List<Instruction>>(
            System.Collections.Generic.ReferenceEqualityComparer.Instance);
        foreach (var instruction in graph.Instructions)
            if (instruction.Destination is LocalVariable defined)
            {
                if (!definitionsOf.TryGetValue(defined, out var list)) definitionsOf[defined] = list = [];
                list.Add(instruction);
            }
        for (var grew = true; grew;)
        {
            grew = false;
            foreach (var local in graph.Instructions.Select(i => i.Destination).OfType<LocalVariable>().Where(l => l.Type == null).Distinct().ToList())
            {
                var defs = definitionsOf[local];
                if (!defs.All(d => d is { OpCode: OpCode.Move, Operands: [_, LocalVariable { Type: PointerTypeAnalysisContext }] }
                        or { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 }] })) continue;
                var typed = defs.Select(d => d.Operands[1]).OfType<LocalVariable>().Select(src => src.Type).ToList();
                if (typed.Count == 0) continue;
                if (typed.Any(t => !SamePointer(t!, typed[0]!))) continue;
                local.Type = typed[0];
                grew = true;
            }
        }
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        foreach (var block in graph.Blocks)
        foreach (var instruction in block.Instructions.ToArray())
        {
            // (gap-dispatch r5) `fixed (int* p = args) f(p + 1)`: array + 0x20 + k*size folded into one add (add x3, x20, #0x24 -
            // BTL_CLIENT.scProc_MSG_Std): the pinned address of array[0], then + k*size as pointer arithmetic
            if (instruction is { OpCode: OpCode.Add, Operands: [LocalVariable { Type: PointerTypeAnalysisContext beyondPointer } beyondTarget,
                    LocalVariable { Type: SzArrayTypeAnalysisContext { ElementType: { IsValueType: true } beyondElement } } beyondArray,
                    Immediate { Value: > 0x20 and < 0x10000 } beyond] }
                && (beyondElement.IsEnumType ? beyondElement.EnumUnderlyingType : beyondElement) is { } beyondScalar
                && TypeSizes.IsScalarValueType(beyondScalar) && TrivialConstructorRecovery.SameType(beyondPointer.ElementType, beyondElement)
                && TypeSizes.UnboxedSize(beyondScalar, 8) is > 0 and var elementSize && (beyond.Value - 0x20) % elementSize == 0)
            {
                var name = "pinned_base_" + nextIndex;
                var pinnedBase = new LocalVariable(name, new Register(null, name), beyondPointer);
                method.Locals.Add(pinnedBase);
                block.Instructions.Insert(block.Instructions.IndexOf(instruction),
                    new Instruction(nextIndex++, OpCode.Move, pinnedBase, new PinnedArrayAddress(beyondArray, beyondElement)));
                instruction.SetOperands(beyondTarget, pinnedBase, new Immediate(beyond.Value - 0x20));
                count++;
                continue;
            }
            if (instruction is not { OpCode: OpCode.Add, Operands: [LocalVariable { Type: PointerTypeAnalysisContext pointer } target,
                    LocalVariable { Type: SzArrayTypeAnalysisContext arrayType } array, Immediate { Value: 0x20 }] }) continue;
            var element = arrayType.ElementType;
            var scalar = element.IsEnumType ? element.EnumUnderlyingType : element;
            // (gap-dispatch r5) or a struct element when the pointer is to exactly that struct (`fixed (BTL_ACTION_PARAM* p = arr)`:
            // calcSendData_RECORD_ACTION) - ldelema of a value-type element has no covariance check, the pin is the same
            if (scalar == null || !element.IsValueType) continue;
            if (!TypeSizes.IsScalarValueType(scalar) && (element.HasAnyGenericParameters() || element is GenericInstanceTypeAnalysisContext
                    || !TrivialConstructorRecovery.SameType(pointer.ElementType, element)
                    // ... only a pointer the code hands on as a POINTER (a T* parameter): a struct element address used as a
                    // receiver / ref stays the managed &array[0] the later passes make of it
                    || !PassedAsPointer(graph, target))) continue;
            instruction.OpCode = OpCode.Move;
            instruction.SetOperands(target, new PinnedArrayAddress(array, element));
            instruction.NativeArithmeticSize = 0;
            count++;
        }
        return count;
    }

    // the local, or a copy of it, is an argument of a call whose parameter there is a pointer type
    private static bool PassedAsPointer(Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, LocalVariable local)
    {
        var set = new System.Collections.Generic.HashSet<LocalVariable> { local };
        for (var grew = true; grew;)
        {
            grew = false;
            foreach (var copy in graph.Instructions)
                if (copy is { OpCode: OpCode.Move, Operands: [LocalVariable to, LocalVariable from] } && set.Contains(from) && set.Add(to)) grew = true;
        }
        foreach (var call in graph.Instructions)
        {
            if (!call.IsCall || call.Operands.FirstOrDefault() is not MethodAnalysisContext callee) continue;
            var first = (call.OpCode == OpCode.CallVoid ? 1 : 2) + (callee.IsStatic ? 0 : 1);
            for (var p = 0; p < callee.Parameters.Count && first + p < call.Operands.Count; p++)
                if (call.Operands[first + p] is LocalVariable argument && set.Contains(argument)
                    && callee.Parameters[p].ParameterType is PointerTypeAnalysisContext) return true;
        }
        return false;
    }

    private static bool SamePointer(TypeAnalysisContext a, TypeAnalysisContext b)
        => a is PointerTypeAnalysisContext { ElementType: var ea } && b is PointerTypeAnalysisContext { ElementType: var eb }
           && (ReferenceEquals(ea, eb) || TrivialConstructorRecovery.SameType(ea, eb));
}
