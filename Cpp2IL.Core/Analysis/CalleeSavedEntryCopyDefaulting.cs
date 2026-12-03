using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (gap-eh r4, 2026-12-03) A phi input that is a callee-saved register's ENTRY value (x19..x28 as the caller left it): the method
// never wrote the register on that path, so the value is the caller's - nothing a managed method can mean (BTL_CLIENT.selact_Item:
// `V_22 = V_1` with V_1 an IntPtr no instruction writes, graft diffscan "unassigned"). Natively that copy carries garbage that no
// later read on that path can depend on, so the copied value is the type's zero. Only plain copies of a never-written,
// never-addressed local living in a callee-saved register, of a scalar / pointer-sized / reference type.
public static class CalleeSavedEntryCopyDefaulting
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.InstructionSet is not InstructionSets.NewArmV8InstructionSet) return 0;
        var instructions = graph.Instructions.ToList();
        var written = instructions.Select(i => i.Destination).OfType<LocalVariable>().ToHashSet();
        var count = 0;
        foreach (var local in method.Locals.ToList())
        {
            if (written.Contains(local)) continue;
            // (b) the hidden MethodInfo argument's register (x2 of selact_Item(ref int)) carried by a phi into a scalar local: the
            // method's own MethodInfo pointer is never a value of a number, an enum or a managed reference
            var methodInfo = local.IsMethodInfo;
            if (!methodInfo && (local.IsThis || local.IsReturn || local.IsReturnBuffer || method.ParameterLocals.Contains(local) || local.Type is not { } type
                || !(type.IsEnumType || !type.IsValueType || Utils.TypeSizes.IsScalarValueType(type) || type.FullName is "System.IntPtr" or "System.UIntPtr")
                || type is ByRefTypeAnalysisContext)) continue;
            var register = local.Register.Name?.Split('_')[0];
            if (!methodInfo && register is not ("X19" or "X20" or "X21" or "X22" or "X23" or "X24" or "X25" or "X26" or "X27" or "X28")) continue;
            var copies = instructions.Where(i => i.Operands.Any(o => Mentions(o, local))).Where(i => i is { OpCode: OpCode.Move, Operands: [LocalVariable to, LocalVariable from] }
                    && ReferenceEquals(from, local) && !ReferenceEquals(to, local) && i.NativeReadSize == 0 && i.NativeWriteSize == 0
                    // a phi's copy on an incoming edge (no native instruction of its own), never an explicit move
                    && i.Index == -1
                    && (!methodInfo || to.Type is { } t && !to.IsMethodInfo && (t.IsEnumType || Utils.TypeSizes.IsScalarValueType(t) && t.FullName is not ("System.IntPtr" or "System.UIntPtr" or "System.Int64" or "System.UInt64")
                        || !t.IsValueType))).ToList();
            // every read of the entry value is such a copy (the MethodInfo itself may also be passed on: only its scalar copies go)
            if (copies.Count == 0 || !methodInfo && copies.Count != instructions.Count(i => i.Operands.Any(o => Mentions(o, local)))) continue;
            foreach (var use in copies) use.SetOperand(1, new Immediate(0));
            count += copies.Count;
        }
        return count;
    }

    private static bool Mentions(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        MemoryOperand m => m.Base is { } b && Mentions(b, local) || m.Index is { } x && Mentions(x, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Mentions(f.Parent, local),
        AddressOf a => Mentions(a.Target, local),
        ArrayAccess a => ReferenceEquals(a.Array, local) || Mentions(a.Index, local),
        ArrayLength a => ReferenceEquals(a.Array, local),
        _ => false
    };
}
