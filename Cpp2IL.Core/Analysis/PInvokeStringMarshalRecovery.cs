using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Il2CppApiFunctions;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) P/Invoke wrappers that marshal string arguments. IL2CPP's wrapper for `extern R E(..., string s, ...)` is
//     p = il2cpp_codegen_marshal_string(s); r = N(..., p, ...); il2cpp_codegen_marshal_free(p); return r;
// and clang inlines it into E's managed callers, which then call the native function N directly ("Method not found @N",
// "@marshal_string"). This maps N back to E when E's own wrapper is exactly that shape - proven by simulating the wrapper's
// register flow: every argument reaches N in its own register, a string argument as its marshalled copy, every copy is freed,
// and N's result is returned unchanged (only moved through a callee-saved register). The pass-through wrappers without any
// marshalling are NewArmV8InstructionSet.GetPInvokeForwardTarget's. Parameters are restricted to strings, integer scalars /
// enums / pointers and by-ref (passed as the address itself): a float, struct, bool, char, array, delegate or other object
// parameter is marshalled differently or not at all in registers we track, so such a wrapper is not taken.
// In a caller, Run folds `p = marshal_string(s)` into `p = s` and drops `marshal_free(p)` when p is used by nothing else than
// the call of E and those frees; otherwise the key-function calls stay and the body keeps its marker.
public static class PInvokeStringMarshalRecovery
{
    public sealed record Wrapper(MethodAnalysisContext Method, int[] StringParameters);

    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, Lazy<Dictionary<ulong, Wrapper>>> Tables = new();

    // The P/Invoke a call to the native function `target` stands for, or null.
    public static Wrapper? For(ApplicationAnalysisContext app, ulong target)
        => Tables.GetValue(app, a => new Lazy<Dictionary<ulong, Wrapper>>(() => Build(a))).Value.TryGetValue(target, out var wrapper) ? wrapper : null;

    private static Dictionary<ulong, Wrapper> Build(ApplicationAnalysisContext app)
    {
        var result = new Dictionary<ulong, Wrapper>();
        if (app.Binary.PointerSizeBytes != 8 || app.InstructionSet is not InstructionSets.NewArmV8InstructionSet) return result;
        var keys = app.GetOrCreateKeyFunctionAddresses();
        if (keys.il2cpp_codegen_marshal_string == 0 || keys.il2cpp_codegen_marshal_free == 0) return result;
        var byTarget = new Dictionary<ulong, List<Wrapper>>();
        foreach (var method in app.Assemblies.SelectMany(a => a.Types).SelectMany(t => t.Methods))
        {
            if ((method.Attributes & MethodAttributes.PinvokeImpl) == 0 || method.UnderlyingPointer == 0) continue;
            Wrapper? wrapper;
            ulong target;
            try
            {
                (wrapper, target) = Simulate(app, method, keys);
            }
            catch (Exception e)
            {
                if (Environment.GetEnvironmentVariable("CPP2IL_PINVOKE_DEBUG") is { Length: > 0 } names && names.Split(',').Contains(method.Name))
                    Console.Error.WriteLine($"PINVOKE_THROW {method.Name}: {e.Message}");
                continue;
            }
            if (Environment.GetEnvironmentVariable("CPP2IL_PINVOKE_DEBUG") is { Length: > 0 } debugNames && debugNames.Split(',').Contains(method.Name))
                Console.Error.WriteLine($"PINVOKE_RESULT {method.Name}: {(wrapper == null ? "none" : "wrapper")} 0x{target:X} known={app.MethodsByAddress.ContainsKey(target)}");
            if (wrapper == null || target == 0 || app.MethodsByAddress.ContainsKey(target) || keys.IsKeyFunctionAddress(target)) continue;
            if (!byTarget.TryGetValue(target, out var list)) byTarget[target] = list = [];
            list.Add(wrapper);
        }
        foreach (var (target, wrappers) in byTarget)
            if (wrappers.Count == 1)
                result[target] = wrappers[0];
        Logging.Logger.InfoNewline($"P/Invoke string-marshalling wrappers: {result.Count} native functions named", "PInvoke");
        return result;
    }

    private static bool Allowed(TypeAnalysisContext type, ApplicationAnalysisContext app)
    {
        var types = app.SystemTypes;
        if (type == types.SystemStringType) return true;
        if (type is ByRefTypeAnalysisContext) return true;
        if (type == types.SystemBooleanType || type == types.SystemCharType || BaseCallingConventionResolver.IsFloatingPoint(type)) return false;
        if (type.IsEnumType) return true;
        return type.FullName is "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16" or "System.Int32" or "System.UInt32"
            or "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr";
    }

    private enum Kind { Unknown, Argument, Marshalled, Result }
    private readonly record struct Value(Kind Kind, int Index);

    private static (Wrapper?, ulong) Simulate(ApplicationAnalysisContext app, MethodAnalysisContext method, BaseKeyFunctionAddresses keys)
    {
        if (!method.IsStatic || method.Parameters.Count == 0 || method.Parameters.Count > 8) return Fail(83);
        if (method.Parameters.Any(p => !Allowed(p.ParameterType, app))) return Fail(84);
        var strings = method.Parameters.Where(p => p.ParameterType == app.SystemTypes.SystemStringType).Select(p => p.ParameterIndex).ToArray();
        if (strings.Length == 0) return Fail(86);
        var returnsValue = !method.IsVoid;
        // the native result is returned as it is: an integer scalar / enum / pointer (a bool or string result is converted)
        if (returnsValue && (method.ReturnType == app.SystemTypes.SystemStringType || method.ReturnType is ByRefTypeAnalysisContext
                             || !Allowed(method.ReturnType, app)))
            return Fail(91);

        var binary = app.Binary;
        if (!binary.TryMapVirtualAddressToRaw(method.UnderlyingPointer, out var raw) || raw < 0 || raw > binary.RawLength - 256) return Fail(94);
        var registers = new Value[31];
        for (var i = 0; i < 8; i++) registers[i] = i < method.Parameters.Count ? new Value(Kind.Argument, i) : new Value(Kind.Unknown, -1);
        var marshalled = new int[method.Parameters.Count];
        var freed = new int[method.Parameters.Count];
        ulong native = 0;
        Value[]? nativeArguments = null;

        static int Index(Arm64Register register) => register switch
        {
            >= Arm64Register.X0 and <= Arm64Register.X30 => register - Arm64Register.X0,
            >= Arm64Register.W0 and <= Arm64Register.W30 => register - Arm64Register.W0,
            _ => -1,
        };
        static bool IsFrame(Arm64Register register) => register is Arm64Register.X29 or Arm64Register.X30 or Arm64Register.X31 or Arm64Register.W31
            || register is >= Arm64Register.X19 and <= Arm64Register.X28;
        void Clobber()
        {
            for (var i = 1; i <= 18; i++) registers[i] = new Value(Kind.Unknown, -1);
        }

        // one instruction at a time: the bytes after the wrapper may not decode
        IEnumerable<Arm64Instruction> Body()
        {
            for (var offset = 0; offset < 256; offset += 4)
            {
                Arm64Instruction? decoded = null;
                try
                {
                    foreach (var one in Disassembler.Disassemble(binary.GetRawBinaryContent().Slice((int)raw + offset, 4), method.UnderlyingPointer + (ulong)offset, new(true, true, false)))
                    {
                        decoded = one;
                        break;
                    }
                }
                catch (Exception)
                {
                    yield break;
                }
                if (decoded is not { } instruction) yield break;
                yield return instruction;
            }
        }
        foreach (var instruction in Body())
        {
            switch (instruction.Mnemonic)
            {
                case Arm64Mnemonic.STP or Arm64Mnemonic.STR when IsFrame(instruction.MemBase)
                    && (instruction.MemBase is Arm64Register.X31 or Arm64Register.X29):
                    // saving callee-saved registers / the frame (the values are not tracked through memory)
                    if (!IsFrame(instruction.Op0Reg) || instruction.Mnemonic == Arm64Mnemonic.STP && !IsFrame(instruction.Op1Reg)) return Fail(122);
                    continue;
                case Arm64Mnemonic.LDP or Arm64Mnemonic.LDR when instruction.MemBase is Arm64Register.X31 or Arm64Register.X29:
                    if (!IsFrame(instruction.Op0Reg) || instruction.Mnemonic == Arm64Mnemonic.LDP && !IsFrame(instruction.Op1Reg)) return Fail(125);
                    if (Index(instruction.Op0Reg) is >= 0 and var load0) registers[load0] = new Value(Kind.Unknown, -1);
                    if (instruction.Mnemonic == Arm64Mnemonic.LDP && Index(instruction.Op1Reg) is >= 0 and var load1) registers[load1] = new Value(Kind.Unknown, -1);
                    continue;
                case Arm64Mnemonic.ADD or Arm64Mnemonic.SUB when instruction.Op0Reg is Arm64Register.X29 or Arm64Register.X31
                                                              && instruction.Op1Reg is Arm64Register.X31 or Arm64Register.X29:
                    continue;
                case Arm64Mnemonic.MOV when instruction.Op0Reg == Arm64Register.X29 && instruction.Op1Kind == Arm64OperandKind.Register
                                             && instruction.Op1Reg is Arm64Register.X31:
                    continue;   // mov x29, sp
                case Arm64Mnemonic.MOV when instruction.Op0Kind == Arm64OperandKind.Register && instruction.Op1Kind == Arm64OperandKind.Register:
                {
                    var to = Index(instruction.Op0Reg);
                    var from = Index(instruction.Op1Reg);
                    if (to < 0 || from < 0 || to > 28) return Fail(139);
                    var wide = instruction.Op0Reg is >= Arm64Register.X0 and <= Arm64Register.X30;
                    if (wide != instruction.Op1Reg is >= Arm64Register.X0 and <= Arm64Register.X30) return Fail(141);
                    var moved = registers[from];
                    // a 32-bit move keeps only a value that is itself (at most) 32 bits: an integer argument of that width or the
                    // native result of a 32-bit return
                    if (!wide && moved.Kind == Kind.Marshalled) return Fail(145);
                    if (!wide && moved.Kind == Kind.Argument && TypeSizes.UnboxedSize(method.Parameters[moved.Index].ParameterType, 8) is not (1 or 2 or 4)
                        && !method.Parameters[moved.Index].ParameterType.IsEnumType) return Fail(147);
                    if (!wide && moved.Kind == Kind.Result && (!returnsValue || TypeSizes.UnboxedSize(method.ReturnType, 8) is not (1 or 2 or 4))) return Fail(148);
                    registers[to] = moved;
                    continue;
                }
                case Arm64Mnemonic.BL:
                {
                    var target = instruction.BranchTarget;
                    if (target == keys.il2cpp_codegen_marshal_string)
                    {
                        if (registers[0] is not { Kind: Kind.Argument, Index: var s } || !strings.Contains(s) || marshalled[s]++ > 0) return Fail(157);
                        Clobber();
                        registers[0] = new Value(Kind.Marshalled, s);
                    }
                    else if (target == keys.il2cpp_codegen_marshal_free)
                    {
                        if (registers[0] is not { Kind: Kind.Marshalled, Index: var s } || freed[s]++ > 0 || nativeArguments == null) return Fail(163);
                        Clobber();
                        registers[0] = new Value(Kind.Unknown, -1);
                    }
                    else
                    {
                        if (native != 0 || keys.IsKeyFunctionAddress(target) || app.MethodsByAddress.ContainsKey(target)) return Fail(169);
                        native = target;
                        nativeArguments = registers.Take(8).ToArray();
                        Clobber();
                        registers[0] = new Value(Kind.Result, 0);
                    }
                    continue;
                }
                case Arm64Mnemonic.B when instruction.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL:
                    // tail call of the free: a void wrapper
                    if (returnsValue || instruction.BranchTarget != keys.il2cpp_codegen_marshal_free
                        || registers[0] is not { Kind: Kind.Marshalled, Index: var tailFreed } || freed[tailFreed]++ > 0) return Fail(180);
                    return Accept();
                case Arm64Mnemonic.RET:
                    if (returnsValue && registers[0] is not { Kind: Kind.Result }) return Fail(183);
                    return Accept();
                default:
                    return Fail(186);
            }
        }
        return Fail(189);

        (Wrapper?, ulong) Fail(int line)
        {
            if (Environment.GetEnvironmentVariable("CPP2IL_PINVOKE_DEBUG") is { Length: > 0 } names && names.Split(',').Contains(method.Name))
                Console.Error.WriteLine($"PINVOKE_REJECT {method.DeclaringType?.FullName}::{method.Name} line {line}");
            return (null, 0);
        }

        (Wrapper?, ulong) Accept()
        {
            if (native == 0 || nativeArguments == null) return Fail(193);
            for (var i = 0; i < method.Parameters.Count; i++)
            {
                var isString = strings.Contains(i);
                if (isString && (marshalled[i] != 1 || freed[i] != 1 || nativeArguments[i] is not { Kind: Kind.Marshalled } m || m.Index != i)) return Fail(197);
                if (!isString && nativeArguments[i] is not { Kind: Kind.Argument } a || !isString && nativeArguments[i].Index != i) return Fail(198);
            }
            return (new Wrapper(method, strings), native);
        }
    }

    private static readonly HashSet<string> SingleArgumentHelpers =
    [
        nameof(BaseKeyFunctionAddresses.il2cpp_codegen_marshal_string), nameof(BaseKeyFunctionAddresses.il2cpp_codegen_marshal_free),
        nameof(BaseKeyFunctionAddresses.il2cpp_codegen_initialize_method), nameof(BaseKeyFunctionAddresses.il2cpp_codegen_initialize_runtime_metadata),
        nameof(BaseKeyFunctionAddresses.il2cpp_codegen_runtime_class_init), nameof(BaseKeyFunctionAddresses.il2cpp_runtime_class_init_actual),
    ];

    // Caller side: fold the inlined marshalling around calls of a string-marshalling P/Invoke. Runs in SSA form after the
    // key-function calls are named.
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var keys = method.AppContext.GetOrCreateKeyFunctionAddresses();
        if (keys.il2cpp_codegen_marshal_string == 0) return 0;
        var instructions = graph.Instructions;
        var definitions = new Dictionary<LocalVariable, Instruction>();
        foreach (var instruction in instructions)
            if (instruction.Destination is LocalVariable defined)
                definitions[defined] = instruction;
        const string marshal = nameof(BaseKeyFunctionAddresses.il2cpp_codegen_marshal_string);
        const string free = nameof(BaseKeyFunctionAddresses.il2cpp_codegen_marshal_free);
        var changed = 0;
        foreach (var call in instructions.ToArray())
        {
            if (!call.IsCall || call.Operands.Count == 0 || call.Operands[0] is not MethodAnalysisContext target
                || (target.Attributes & MethodAttributes.PinvokeImpl) == 0) continue;
            var first = call.OpCode == OpCode.Call ? 2 : 1;
            foreach (var parameter in target.Parameters)
            {
                if (parameter.ParameterType != method.AppContext.SystemTypes.SystemStringType) continue;
                if (first + parameter.ParameterIndex >= call.Operands.Count || call.Operands[first + parameter.ParameterIndex] is not LocalVariable pointer) continue;
                // the marshalled copy, through register copies
                var copies = new HashSet<LocalVariable> { pointer };
                var current = pointer;
                Instruction? producer = null;
                for (var depth = 0; depth < 8 && definitions.TryGetValue(current, out var definition); depth++)
                {
                    if (definition is { OpCode: OpCode.Move, Operands: [_, LocalVariable source] }) { current = source; copies.Add(source); continue; }
                    if (definition is { OpCode: OpCode.Call, Operands: [StringLiteral { Value: marshal }, _, var _, ..] }) producer = definition;
                    break;
                }
                if (producer == null || producer.Operands[2] is not LocalVariable managed || producer.Operands[1] is not LocalVariable marshalledCopy) continue;
                // every register copy of the marshalled pointer (forward from its definition)
                copies = [marshalledCopy];
                for (var grown = true; grown;)
                {
                    grown = false;
                    foreach (var instruction in instructions)
                        if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable to, LocalVariable from] } && copies.Contains(from) && copies.Add(to))
                            grown = true;
                }
                if (!copies.Contains(pointer)) continue;
                // every use of the copy: this call, a free, or a copy of it
                var frees = new List<Instruction>();
                var valid = true;
                foreach (var instruction in instructions)
                {
                    if (ReferenceEquals(instruction, producer)) continue;
                    var uses = instruction.Operands.Select((o, k) => (o, k)).Where(x => x.o is LocalVariable l && copies.Contains(l)
                        || x.o is MemoryOperand mem && (mem.Base is LocalVariable b && copies.Contains(b) || mem.Index is LocalVariable ix && copies.Contains(ix))).ToList();
                    if (uses.Count == 0) continue;
                    if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable to, LocalVariable _] } && copies.Contains(to)) continue;
                    if (ReferenceEquals(instruction, call) && uses.All(u => u.k == first + parameter.ParameterIndex)) continue;
                    // runtime helpers that take one argument (X0): the lifted call keeps every argument register, and X1.. may still
                    // hold a copy, which is no use
                    var single = instruction.OpCode == OpCode.Call ? 2 : 1;
                    if (instruction.IsCall && instruction.Operands[0] is StringLiteral { Value: var helper } && SingleArgumentHelpers.Contains(helper)
                        && uses.All(u => u.k > single))
                        continue;
                    if (instruction.IsCall && instruction.Operands[0] is StringLiteral { Value: free }
                        && uses.All(u => u.k >= single)
                        && instruction.Operands.Count > single
                        && instruction.Operands[single] is LocalVariable released && copies.Contains(released)
                        && (instruction.OpCode == OpCode.CallVoid || instruction.Operands[1] is not LocalVariable freeResult
                            || !instructions.Any(i => i.Operands.Any(o => ReferenceEquals(o, freeResult)) && !ReferenceEquals(i, instruction))))
                    {
                        frees.Add(instruction);
                        continue;
                    }
                    valid = false;
                    break;
                }
                if (!valid || frees.Count == 0) continue;
                producer.OpCode = OpCode.Move;
                producer.SetOperands(producer.Operands[1], managed);
                foreach (var release in frees)
                {
                    release.OpCode = OpCode.Nop;
                    release.SetOperands();
                }
                changed++;
            }
        }
        if (changed > 0)
            foreach (var block in graph.Blocks)
                block.CalculateBlockType();
        return changed;
    }
}
