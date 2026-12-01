using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (BDSP 2026-11-30) IL2CPP inlines small framework generics into game code. Array.Empty<T>() becomes a read of mscorlib's
// internal EmptyArray<T>.Value (after the class-init guard): correct, but the game assembly may not name an internal type -
// the runtime rejects the method (FieldAccessException / TypeAccessException at JIT time). Read it back through the public
// accessor it came from: x = EmptyArray<T>.Value  ->  x = Array.Empty<T>().
public static class FrameworkInternalStaticRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } cfg) return 0;
        MethodAnalysisContext? empty = null;
        var changes = 0;
        foreach (var block in cfg.Blocks)
            foreach (var i in block.Instructions)
            {
                if (i is not { OpCode: OpCode.Move, Operands: [LocalVariable to, FieldReference { Field: { IsStatic: true, Name: "Value" } field, Parent: null }] }
                    || field.DeclaringType is not GenericInstanceTypeAnalysisContext { GenericType.FullName: "System.EmptyArray`1", GenericArguments: [var element] })
                    continue;
                empty ??= method.AppContext.SystemTypes.SystemObjectType.DeclaringAssembly.GetTypeByFullName("System.Array")?
                    .Methods.FirstOrDefault(m => m is { Name: "Empty", IsStatic: true, Parameters.Count: 0 } && m.GenericParameters.Count == 1);
                if (empty == null) return changes;
                i.OpCode = OpCode.Call;
                i.SetOperands(empty.MakeGenericInstanceMethod(element), to);
                changes++;
            }
        return changes;
    }
}
