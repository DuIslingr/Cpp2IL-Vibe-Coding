using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (gap-battleui r2) a local every write of which is one array T[] (a field read of this._targetButtons) but that took the type of
// an interface it is passed as (SelectButton(ICollection<BUITargetButton>, ..): BUITargetSelect.Initialize): its element reads
// [arr + 0x20 + i * 8] / [arr + 0x18] (Length) were not array accesses of an ICollection<T>. When every write has the same
// array type, the local is an array used where an interface / base it implements is wanted - retyped T[] before the array passes.
public static class ArrayDefinitionRetype
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } cfg) return 0;
        var bases = cfg.Instructions.SelectMany(i => i.Operands).OfType<MemoryOperand>().Select(m => m.Base).OfType<LocalVariable>().ToHashSet();
        if (bases.Count == 0) return 0;
        var count = 0;
        foreach (var group in cfg.Instructions.Where(i => i.Destination is LocalVariable l && bases.Contains(l)).GroupBy(i => (LocalVariable)i.Destination!))
        {
            var local = group.Key;
            // (r3) or untyped: a late field resolution named the array the local holds after the typing pass ran
            // (BattleSequenceSystem.SEQ_CAMERA_FUNC_DEF_CameraNearFarFovSet: macro.enableElem of a Macro narrowed by `is`)
            if (local.Type is SzArrayTypeAnalysisContext || local.IsThis || method.ParameterLocals.Contains(local)) continue;
            SzArrayTypeAnalysisContext? array = null;
            var ok = true;
            foreach (var write in group)
            {
                var source = write is { OpCode: OpCode.Move, Operands: [_, var s] } ? s : null;
                var type = source switch
                {
                    FieldReference f => f.Field.FieldType,
                    LocalVariable l => l.Type,
                    _ => null,
                };
                if (type is not SzArrayTypeAnalysisContext found || array != null && found.FullName != array.FullName) { ok = false; break; }
                array = found;
            }
            if (!ok || array == null || local.Type != null && !Implements(array, local.Type)) continue;
            local.Type = array;
            count++;
        }
        return count;
    }

    // T[] is usable where the local's type is wanted: object, Array, the non-generic collection interfaces, or the generic ones
    // over T itself
    private static bool Implements(SzArrayTypeAnalysisContext array, TypeAnalysisContext wanted)
    {
        if (wanted.FullName is "System.Object" or "System.Array" or "System.Collections.ICollection" or "System.Collections.IList"
            or "System.Collections.IEnumerable") return true;
        return wanted is GenericInstanceTypeAnalysisContext { GenericArguments: [var element] } generic
               && generic.GenericType.FullName is "System.Collections.Generic.ICollection`1" or "System.Collections.Generic.IList`1"
                   or "System.Collections.Generic.IEnumerable`1" or "System.Collections.Generic.IReadOnlyList`1"
                   or "System.Collections.Generic.IReadOnlyCollection`1"
               && element.FullName == array.ElementType.FullName;
    }
}
