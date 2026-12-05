using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-memory r23) A local typed by a USE as an interface its value implements (or System.Object / System.Array) while every
// definition copies a value of one concrete type S: `IEnumerable<T> v = this.table` (a T[]) because v is also passed to
// Enumerable.FirstOrDefault, `IEnumerable<T> v = this.PokeWalkers` (a List<T>) passed to Enumerable.Count. The native code then
// reads S's own storage through it ([v + 0x18]: the array's Length, the list's _size; [v + 0x20]: element 0), which no member of the
// declared type names. The local takes S: every use that wanted the declared type still gets a value assignable to it (S
// implements it), and the raw reads resolve against S. Only when the local is read raw, never a parameter / this, and every
// definition is a plain copy of a field, a typed local or a call result of exactly S.
public static class WidenedLocalNarrowing
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var definitions = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.ToList());
        var count = 0;
        foreach (var (local, defs) in definitions)
        {
            if (local.Type is not { IsValueType: false } declared || method.ParameterLocals.Contains(local) || local.IsThis
                || !(declared.IsInterface || declared.FullName is "System.Object" or "System.Array")) continue;
            TypeAnalysisContext? held = null;
            foreach (var d in defs)
            {
                var source = d switch
                {
                    { OpCode: OpCode.Move, Operands: [_, FieldReference f] } => f.Field.FieldType,
                    { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, LocalVariable l] } when !ReferenceEquals(l, local) => l.Type,
                    { OpCode: OpCode.Call, Operands: [MethodAnalysisContext callee, ..] } => callee.ReturnType,
                    _ => null
                };
                if (source is null or { IsValueType: true } or ByRefTypeAnalysisContext or PointerTypeAnalysisContext or GenericParameterTypeAnalysisContext
                    || source.HasAnyGenericParameters() || source.IsInterface || held != null && !TrivialConstructorRecovery.SameType(held, source))
                { held = null; break; }
                held = source;
            }
            if (held == null || TrivialConstructorRecovery.SameType(held, declared) || !Implements(held, declared)
                || !graph.Instructions.Any(i => i.Operands.Any(o => o is MemoryOperand { Base: LocalVariable b } && ReferenceEquals(b, local)))) continue;
            local.Type = held;
            count++;
        }
        return count;
    }

    private static bool Implements(TypeAnalysisContext type, TypeAnalysisContext wanted)
    {
        if (wanted.FullName == "System.Object") return true;
        if (type is SzArrayTypeAnalysisContext array)
            return wanted.FullName == "System.Array" || ArrayRecovery.ArrayImplements(array, wanted);
        if (!wanted.IsInterface) return false;
        var wantedGeneric = wanted as GenericInstanceTypeAnalysisContext;
        for (var level = type; level != null; level = level.BaseType)
        {
            var generic = level as GenericInstanceTypeAnalysisContext;
            var definition = generic?.GenericType ?? level;
            foreach (var iface in definition.InterfaceContexts)
            {
                if (iface == null) continue;
                if (wantedGeneric == null)
                {
                    if (iface is not GenericInstanceTypeAnalysisContext && iface.FullName == wanted.FullName) return true;
                    continue;
                }
                if (iface is not GenericInstanceTypeAnalysisContext gi || gi.GenericType.FullName != wantedGeneric.GenericType.FullName
                    || gi.GenericArguments.Count != wantedGeneric.GenericArguments.Count) continue;
                // the interface over closed arguments, or over the level's own parameters in order (List<T> : IEnumerable<T>)
                if (gi.GenericArguments.Zip(wantedGeneric.GenericArguments).All(p => !p.First.HasAnyGenericParameters() && TrivialConstructorRecovery.SameType(p.First, p.Second)))
                    return true;
                if (generic != null && generic.GenericArguments.Count == wantedGeneric.GenericArguments.Count
                    && gi.GenericArguments.Select((a, n) => a is GenericParameterTypeAnalysisContext gp && gp.Index == n).All(x => x)
                    && generic.GenericArguments.Zip(wantedGeneric.GenericArguments).All(p => TrivialConstructorRecovery.SameType(p.First, p.Second)))
                    return true;
            }
        }
        return false;
    }
}
