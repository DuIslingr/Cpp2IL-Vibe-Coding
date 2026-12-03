using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-rejects r9) An optimized direct callee can ignore one of its incoming argument registers entirely (LTO dropped the
// computation of the argument): BattleAiCommand.CMDFUNC_IF_WAZA_HINSHI calls check_current_waza_hinsi(handle, (int)args[0])
// with the bounds check kept but X1 left holding `args` - the callee never reads W1. The lifted call then passes the array
// where an int is wanted (invalid IL). When the callee's raw code provably never reads that entry register and the leftover
// operand is of another kind than the parameter (reference / integer / float), pass the parameter type's zero instead: the
// callee cannot observe the difference. Only scalar and reference parameters whose register is fixed by the ones before it.
public static class DeadArgumentRecovery
{
    private static readonly ConditionalWeakTable<MethodAnalysisContext, Dictionary<string, bool>> Proofs = new();

    public static bool EntryRegisterUnused(ISILControlFlowGraph graph, string register, ISet<ulong>? oneArgumentHelpers = null)
    {
        var pending = new Queue<Block>(); var visited = new HashSet<Block>();
        pending.Enqueue(graph.EntryBlock);
        while (pending.Count > 0)
        {
            var block = pending.Dequeue(); if (!visited.Add(block)) continue;
            var killed = false;
            foreach (var instruction in block.Instructions)
            {
                if (instruction.OpCode is OpCode.Invalid or OpCode.IndirectJump) return false;
                var destinationIndex = instruction.OpCode is OpCode.Call or OpCode.IndirectCall ? 1 : 0;
                // the runtime's method/class initialisers take W0 only: the lifter lists every argument register on them
                var readable = instruction.OpCode is OpCode.Call or OpCode.CallVoid && oneArgumentHelpers != null
                    && oneArgumentHelpers.Contains(instruction.NativeDirectCallTarget) ? destinationIndex + 2 : instruction.Operands.Count;
                for (var i = 0; i < System.Math.Min(readable, instruction.Operands.Count); i++)
                {
                    if (i == destinationIndex && instruction.Destination is Register && instruction.Operands[i] is Register) continue;
                    if (Reads(instruction.Operands[i], register)) return false;
                }
                if (instruction.Destination is Register { } written && written.Name == register
                    || instruction.ImplicitDefinition is { } implicitDefinition && implicitDefinition.Name == register)
                { killed = true; break; }
            }
            if (!killed) foreach (var successor in block.Successors) pending.Enqueue(successor);
        }
        return true;
    }

    private static bool Reads(IOperand? operand, string register) => operand switch
    {
        Register r => r.Name == register,
        MemoryOperand memory => Reads(memory.Base, register) || Reads(memory.Index, register),
        AddressOf address => Reads(address.Target, register),
        _ => false
    };

    private static bool Unused(MethodAnalysisContext target, string register)
    {
        var proofs = Proofs.GetValue(target, _ => new Dictionary<string, bool>());
        lock (proofs)
        {
            if (proofs.TryGetValue(register, out var known)) return known;
            var result = false;
            try
            {
                if (target.UnderlyingPointer != 0 && target.AppContext.InstructionSet is NewArmV8InstructionSet
                    && target.AppContext.Binary.PointerSizeBytes == 8)
                {
                    // raw lifted registers, before SSA, typing, copy folding or argument trimming: every read rejects
                    var raw = target.AppContext.InstructionSet.GetIsilFromMethod(target);
                    var keys = target.AppContext.GetOrCreateKeyFunctionAddresses();
                    var helpers = new HashSet<ulong> { keys.il2cpp_codegen_initialize_method, keys.il2cpp_codegen_initialize_runtime_metadata,
                        keys.il2cpp_codegen_initialize_runtime_metadata_inline, keys.il2cpp_codegen_runtime_class_init, keys.il2cpp_runtime_class_init_actual };
                    helpers.Remove(0);
                    result = raw.Count > 0 && EntryRegisterUnused(new ISILControlFlowGraph(raw), register, helpers);
                }
            }
            catch (Exception) { result = false; }
            proofs[register] = result;
            return result;
        }
    }

    // 'O' reference, 'I' integer-like (enum, bool, char, native int), 'F' float, 'P' managed/unmanaged pointer (one general
    // register), 'V' other value type, null unknown
    private static char? Kind(TypeAnalysisContext? type)
    {
        if (type == null || type is GenericParameterTypeAnalysisContext) return null;
        if (type is ByRefTypeAnalysisContext or PointerTypeAnalysisContext) return 'P';
        if (!type.IsValueType) return 'O';
        if (type.IsEnumType) return 'I';
        return type.FullName switch
        {
            "System.Boolean" or "System.Char" or "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16" or "System.Int32"
                or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr" => 'I',
            "System.Single" or "System.Double" => 'F',
            _ => 'V'
        };
    }

    public static int Run(MethodAnalysisContext caller)
    {
        if (caller.ControlFlowGraph is not { } graph) return 0;
        var count = 0;
        foreach (var call in graph.Instructions)
        {
            if (!call.IsCall || call.NativeVirtualDispatch || call.Operands[0] is not MethodAnalysisContext target
                || target.IsVirtual && !target.IsStatic || target.GenericParameters.Count != 0 || target.DeclaringType?.HasAnyGenericParameters() != false)
                continue;
            var first = (call.OpCode == OpCode.CallVoid ? 1 : 2) + (target.IsStatic ? 0 : 1);
            var gp = target.IsStatic ? 0 : 1;
            for (var p = 0; p < target.Parameters.Count && first + p < call.Operands.Count; p++)
            {
                var parameterKind = Kind(target.Parameters[p].ParameterType);
                if (parameterKind is null or 'V') break;   // the registers of the parameters after a struct are not fixed here
                if (parameterKind == 'F') continue;
                var register = "X" + gp++;
                if (gp > 8) break;
                if (parameterKind == 'P') continue;   // a managed pointer's zero is not a valid stand-in
                if (call.Operands[first + p] is not LocalVariable leftover || Kind(leftover.Type) is not { } operandKind
                    || operandKind == parameterKind || !Unused(target, register)) continue;
                call.SetOperand(first + p, new Immediate(0));
                count++;
            }
        }
        if (count > 0) DeadCodeEliminator.Run(caller);
        return count;
    }
}
