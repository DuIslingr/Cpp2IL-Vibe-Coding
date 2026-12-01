using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) IL2CPP's constrained call on a value type (`"x" + enumValue`): box the value, read the box's klass, call
// through its vtable (ldp x9, x1, [klass, #0x160]; blr x9). The klass of a box of T is T's class: type the klass load
// Il2CppClass<T> and let the ordinary vtable resolution bind the slot - then keep it only where the implementation is
// declared on a reference type (Enum/ValueType/Object: callvirt on the box is valid; a struct's own override would need
// the value, not the box).
public static class BoxedVirtualCallRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var defs = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .Where(g => g.Count() == 1).ToDictionary(g => g.Key, g => g.Single());
        TypeAnalysisContext? BoxedType(LocalVariable l, int depth = 0)
        {
            if (depth > 6 || !defs.TryGetValue(l, out var d)) return null;
            return d switch
            {
                { OpCode: OpCode.Box, Operands: [_, TypeAnalysisContext { IsValueType: true } t, _] } => t,
                { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] } => BoxedType(copied, depth + 1),
                _ => null,
            };
        }
        var typed = 0;
        foreach (var load in graph.Instructions)
            if (load is { OpCode: OpCode.Move, NativeReadSize: 8 or 0, Operands: [LocalVariable { Type: null } klass, MemoryOperand { Base: LocalVariable box, Index: null, Addend: 0 }] }
                && BoxedType(box) is { } boxed)
            {
                klass.Type = new RuntimeClassTypeAnalysisContext(boxed, boxed.DeclaringAssembly);
                typed++;
            }
        if (typed == 0) return 0;
        var calls = graph.Instructions.Where(i => i.OpCode == OpCode.IndirectCall).ToHashSet();
        if (!MetadataResolver.ResolveVirtualCalls(method)) return 0;
        var count = 0;
        foreach (var call in calls)
        {
            if (call.OpCode == OpCode.IndirectCall || call.Operands.Count == 0 || call.Operands[0] is not MethodAnalysisContext resolved) continue;
            if (resolved.DeclaringType is { IsValueType: true })
            {
                // the box cannot be `this` of a value type's own method: undo to the unresolved dispatch is not possible here,
                // so mark the body as unrecovered rather than emit an invalid call
                call.OpCode = OpCode.NotImplemented;
                call.SetOperands(new StringLiteral("Boxed call to a value type's own override"));
                continue;
            }
            count++;
        }
        return count;
    }
}
