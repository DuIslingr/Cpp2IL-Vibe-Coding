using System;
using System.Collections.Generic;
using System.Linq;
using System.Text.RegularExpressions;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (gap-misc) A call argument the native code never computed: the register's value at method entry (no instruction of the
// method writes it, it is no parameter of the method), handed on in an argument register the callee does not read
// (FieldObjectMoveCode.MVCodeStop: `mov w1, wzr; bl MoveCodeUpdateAfter` with S0 left as the caller left it - uDPR passes 0f,
// "time is never read"; FieldPlayerEntity.ChangeForm -> ChangeAnime). C# definite assignment means the original source passed
// some value the callee ignores; the generated body read an unassigned local (diffscan "unassigned"). It becomes the type's
// zero - but only when the register is provably garbage at the use: every call on a path from entry to the use is a resolved
// managed call (or a void runtime helper) that cannot return a value in that register (V0-V3: no float/double/struct return;
// X0/X1: no integer/reference/struct return), and nothing in the method is an unlifted instruction. A value the lifter failed
// to model (an HFA result in V1, the second half of a pair return in X1) is refused, so diffscan still sees it.
public static class UndefinedArgumentRecovery
{
    private static readonly Regex EntryRegister = new(@"^([XV])([0-7])$", RegexOptions.Compiled);

    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var instructions = graph.Instructions.ToList();
        if (instructions.Any(i => i.OpCode is OpCode.Invalid or OpCode.NotImplemented or OpCode.IndirectCall)) return 0;
        var defined = new HashSet<LocalVariable>(ReferenceEqualityComparer.Instance);
        foreach (var i in instructions)
        {
            if (i.Destination is LocalVariable d) defined.Add(d);
            foreach (var o in i.Operands)
                if (o is AddressOf { Target: LocalVariable a }) defined.Add(a);
                else if (o is AddressOf { Target: FieldReference { Local: { } f } }) defined.Add(f);
                else if (o is FieldReference { Local: { } g } && ReferenceEquals(i.Destination, o)) defined.Add(g);
        }
        foreach (var p in method.ParameterLocals) defined.Add(p);
        var keys = method.AppContext.GetOrCreateKeyFunctionAddresses();
        var voidHelpers = new HashSet<ulong> { keys.il2cpp_codegen_write_barrier, keys.il2cpp_codegen_initialize_method,
            keys.il2cpp_codegen_runtime_class_init, keys.il2cpp_runtime_class_init_actual };
        voidHelpers.Remove(0);
        var count = 0;
        foreach (var block in graph.Blocks)
        for (var index = 0; index < block.Instructions.Count; index++)
        {
            var call = block.Instructions[index];
            if (!call.IsCall || call.Operands.Count == 0 || call.Operands[0] is not MethodAnalysisContext) continue;
            var first = call.OpCode == OpCode.Call ? 2 : 1;
            for (var k = first; k < call.Operands.Count; k++)
            {
                if (call.Operands[k] is not LocalVariable { IsThis: false, IsMethodInfo: false, IsReturnBuffer: false } local
                    || defined.Contains(local) || local.Type is not { } type || Zero(type) is not { } zero
                    || EntryRegister.Match(local.Register.Name) is not { Success: true } register) continue;
                if (instructions.Any(i => !ReferenceEquals(i, call) && i.Operands.Any(o => Mentions(o, local)))) continue;
                if (!Garbage(graph, block, index, register.Groups[1].Value == "V", int.Parse(register.Groups[2].Value), voidHelpers)) continue;
                call.SetOperand(k, zero);
                count++;
            }
        }
        return count;
    }

    private static IOperand? Zero(TypeAnalysisContext type)
    {
        if (type.IsEnumType) return new Immediate(0);
        return type.FullName switch
        {
            "System.Single" => new FloatLiteral(0),
            "System.Double" => new DoubleLiteral(0),
            "System.Boolean" or "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16" or "System.Char"
                or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" => new Immediate(0),
            _ => null,
        };
    }

    // every call that can run between entry and the use cannot leave a result in the register
    private static bool Garbage(ISILControlFlowGraph graph, Block block, int index, bool vector, int number, HashSet<ulong> voidHelpers)
    {
        var ancestors = new HashSet<Block>();
        var work = new Stack<Block>(block.Predecessors);
        while (work.Count > 0)
        {
            var b = work.Pop();
            if (!ancestors.Add(b)) continue;
            foreach (var p in b.Predecessors) work.Push(p);
        }
        var calls = ancestors.SelectMany(b => b.Instructions).Concat(block.Instructions.Take(index)).Where(i => i.IsCall);
        if (ancestors.Contains(block)) calls = calls.Concat(block.Instructions.Skip(index + 1).Where(i => i.IsCall));
        foreach (var call in calls)
        {
            if (call.Operands.Count == 0) return false;
            if (call.Operands[0] is Immediate helper) { if (!voidHelpers.Contains(helper.UnsignedValue)) return false; continue; }
            if (call.Operands[0] is not MethodAnalysisContext callee) return false;
            var returned = callee.ReturnType;
            var isVoid = returned.FullName == "System.Void";
            var isFloat = returned.FullName is "System.Single" or "System.Double";
            var isStruct = returned.IsValueType && !returned.IsEnumType && !isFloat && !TypeSizesIsScalar(returned);
            if (vector ? number <= 3 && (isFloat || isStruct) : number <= 1 && !isVoid && !isFloat) return false;
        }
        return true;
    }

    private static bool TypeSizesIsScalar(TypeAnalysisContext type) => Cpp2IL.Core.Utils.TypeSizes.IsScalarValueType(type);

    private static bool Mentions(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        MemoryOperand m => m.Base is LocalVariable b && ReferenceEquals(b, local) || m.Index is LocalVariable x && ReferenceEquals(x, local),
        FieldReference f => ReferenceEquals(f.Local, local),
        AddressOf { Target: LocalVariable t } => ReferenceEquals(t, local),
        _ => false,
    };
}
