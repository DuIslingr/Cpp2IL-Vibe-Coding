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
// (gap-calls round 2) Also taken: float/double parameters (in their own V register, untouched or moved through callee-saved
// V8-V15), bool parameters (passed as is or masked `and wD, wS, #1` - IL2CPP's int32 BOOL), and blittable arrays of a
// primitive / enum element, pinned as `add xT, xA, #0x20; cmp xA, #0; csel xD, xzr, xT, eq` (null for null, else &a[0]);
// a wrapper that only marshals arrays tail-calls N (`b N`). In a caller the inlined pinning - a phi of 0 on the a == 0 edge
// and a + 0x20 on the other - becomes the array itself.
// (gap-calls r8) Also taken: delegate parameters, passed as il2cpp_codegen_marshal_delegate(d) (the reverse wrapper's function
// pointer; nothing to free): AkSoundEngine.SetErrorLogger's CSharp_SetErrorLogger__SWIG_0. In a caller `p = marshal_delegate(d)`
// becomes `p = d` when p is used by nothing else than the call of E.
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
        {
            if (wrappers.Count == 1)
                result[target] = wrappers[0];
            else if (Environment.GetEnvironmentVariable("CPP2IL_PINVOKE_DEBUG") is { Length: > 0 })
                Console.Error.WriteLine($"PINVOKE_AMBIGUOUS 0x{target:X}: {string.Join(", ", wrappers.Select(w => w.Method.DeclaringType?.FullName + "::" + w.Method.Name))}");
        }
        Logging.Logger.InfoNewline($"P/Invoke string-marshalling wrappers: {result.Count} native functions named", "PInvoke");
        return result;
    }

    // (gap-calls) a parameter: what Allowed takes, and floats, bools and blittable primitive / enum arrays
    private static bool ParameterAllowed(TypeAnalysisContext type, ApplicationAnalysisContext app)
        => Allowed(type, app) || type == app.SystemTypes.SystemBooleanType || BaseCallingConventionResolver.IsFloatingPoint(type)
           || BlittableArray(type, app) || IsMarshalledDelegate(type, app);

    // (gap-calls r8) a delegate type marshalled as a function pointer (needs the key function)
    private static bool IsMarshalledDelegate(TypeAnalysisContext type, ApplicationAnalysisContext app)
        => type.IsDelegate && !type.HasAnyGenericParameters() && app.GetOrCreateKeyFunctionAddresses().il2cpp_codegen_marshal_delegate != 0;

    private static bool BlittableArray(TypeAnalysisContext type, ApplicationAnalysisContext app)
        => type is SzArrayTypeAnalysisContext { ElementType: var element } && element is not ByRefTypeAnalysisContext
           && element != app.SystemTypes.SystemStringType
           && (BaseCallingConventionResolver.IsFloatingPoint(element) || element.IsEnumType
               || element.FullName is "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16" or "System.Int32" or "System.UInt32"
                   or "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr");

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

    private enum Kind { Unknown, Argument, Marshalled, Result, ArrayData, Pinned, Bool, MarshalledDelegate }
    private readonly record struct Value(Kind Kind, int Index);

    private static (Wrapper?, ulong) Simulate(ApplicationAnalysisContext app, MethodAnalysisContext method, BaseKeyFunctionAddresses keys)
    {
        if (!method.IsStatic || method.Parameters.Count == 0 || method.Parameters.Count > 8) return Fail(83);
        if (method.Parameters.Any(p => !ParameterAllowed(p.ParameterType, app))) return Fail(84);
        var strings = method.Parameters.Where(p => p.ParameterType == app.SystemTypes.SystemStringType).Select(p => p.ParameterIndex).ToArray();
        var arrays = method.Parameters.Where(p => BlittableArray(p.ParameterType, app)).Select(p => p.ParameterIndex).ToArray();
        var delegates = method.Parameters.Where(p => IsMarshalledDelegate(p.ParameterType, app)).Select(p => p.ParameterIndex).ToArray();
        if (strings.Length == 0 && arrays.Length == 0 && delegates.Length == 0) return Fail(86);
        // the argument register of each parameter: integer class in X0.., floating point in V0..
        var slot = new (bool Vector, int Register)[method.Parameters.Count];
        {
            int nextX = 0, nextV = 0;
            for (var i = 0; i < method.Parameters.Count; i++)
            {
                var vector = BaseCallingConventionResolver.IsFloatingPoint(method.Parameters[i].ParameterType);
                slot[i] = (vector, vector ? nextV++ : nextX++);
                if (nextX > 8 || nextV > 8) return Fail(87);
            }
        }
        bool IsBool(int i) => method.Parameters[i].ParameterType == app.SystemTypes.SystemBooleanType;
        var returnsValue = !method.IsVoid;
        // the native result is returned as it is: an integer scalar / enum / pointer (a bool or string result is converted)
        if (returnsValue && (method.ReturnType == app.SystemTypes.SystemStringType || method.ReturnType is ByRefTypeAnalysisContext
                             || !Allowed(method.ReturnType, app)))
            return Fail(91);

        var binary = app.Binary;
        if (!binary.TryMapVirtualAddressToRaw(method.UnderlyingPointer, out var raw) || raw < 0 || raw > binary.RawLength - 256) return Fail(94);
        var registers = new Value[31];
        var vectors = new Value[32];
        for (var i = 0; i < 31; i++) registers[i] = new Value(Kind.Unknown, -1);
        for (var i = 0; i < 32; i++) vectors[i] = new Value(Kind.Unknown, -1);
        for (var i = 0; i < method.Parameters.Count; i++)
            if (slot[i].Vector) vectors[slot[i].Register] = new Value(Kind.Argument, i);
            else registers[slot[i].Register] = new Value(Kind.Argument, i);
        var flags = new Value(Kind.Unknown, -1);   // what the last `cmp xN, #0` compared
        Value[]? nativeVectors = null;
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
            || register is >= Arm64Register.X19 and <= Arm64Register.X28
            // (gap-calls) callee-saved FP registers (str d8, [sp, #-0x40]!)
            || register is >= Arm64Register.D8 and <= Arm64Register.D15;
        static int VectorIndex(Arm64Register register) => register switch
        {
            >= Arm64Register.V0 and <= Arm64Register.V31 => register - Arm64Register.V0,
            >= Arm64Register.D0 and <= Arm64Register.D31 => register - Arm64Register.D0,
            >= Arm64Register.S0 and <= Arm64Register.S31 => register - Arm64Register.S0,
            _ => -1,
        };
        void Clobber()
        {
            for (var i = 1; i <= 18; i++) registers[i] = new Value(Kind.Unknown, -1);
            for (var i = 0; i < 32; i++) if (i is < 8 or > 15) vectors[i] = new Value(Kind.Unknown, -1);
            flags = new Value(Kind.Unknown, -1);
        }
        void NativeCall(ulong target)
        {
            native = target;
            nativeArguments = registers.Take(8).ToArray();
            nativeVectors = vectors.Take(8).ToArray();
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
                    if (VectorIndex(instruction.Op0Reg) is >= 0 and var vload0) vectors[vload0] = new Value(Kind.Unknown, -1);
                    if (instruction.Mnemonic == Arm64Mnemonic.LDP && VectorIndex(instruction.Op1Reg) is >= 0 and var vload1) vectors[vload1] = new Value(Kind.Unknown, -1);
                    if (instruction.Mnemonic == Arm64Mnemonic.LDP && Index(instruction.Op1Reg) is >= 0 and var load1) registers[load1] = new Value(Kind.Unknown, -1);
                    continue;
                case Arm64Mnemonic.ADD or Arm64Mnemonic.SUB when instruction.Op0Reg is Arm64Register.X29 or Arm64Register.X31
                                                              && instruction.Op1Reg is Arm64Register.X31 or Arm64Register.X29:
                    continue;
                case Arm64Mnemonic.MOV when instruction.Op0Reg == Arm64Register.X29 && instruction.Op1Kind == Arm64OperandKind.Register
                                             && instruction.Op1Reg is Arm64Register.X31:
                    continue;   // mov x29, sp
                // (gap-calls) a whole SIMD/FP register copy (mov v8.16b, v0.16b) or a scalar one between the same widths (fmov s0, s8)
                case Arm64Mnemonic.MOV or Arm64Mnemonic.FMOV when instruction.Op0Kind == Arm64OperandKind.Register && instruction.Op1Kind == Arm64OperandKind.Register
                                                               && VectorIndex(instruction.Op0Reg) >= 0 && VectorIndex(instruction.Op1Reg) >= 0:
                {
                    var sameWidth = instruction.Op0Reg is >= Arm64Register.V0 and <= Arm64Register.V31 && instruction.Op1Reg is >= Arm64Register.V0 and <= Arm64Register.V31
                        || instruction.Op0Reg is >= Arm64Register.D0 and <= Arm64Register.D31 && instruction.Op1Reg is >= Arm64Register.D0 and <= Arm64Register.D31
                        || instruction.Op0Reg is >= Arm64Register.S0 and <= Arm64Register.S31 && instruction.Op1Reg is >= Arm64Register.S0 and <= Arm64Register.S31;
                    if (!sameWidth) return Fail(140);
                    var movedVector = vectors[VectorIndex(instruction.Op1Reg)];
                    // a single-precision copy keeps only a float
                    if (instruction.Op0Reg is >= Arm64Register.S0 and <= Arm64Register.S31 && movedVector.Kind == Kind.Argument
                        && method.Parameters[movedVector.Index].ParameterType != app.SystemTypes.SystemSingleType) return Fail(142);
                    vectors[VectorIndex(instruction.Op0Reg)] = movedVector;
                    continue;
                }
                // (gap-calls) bool marshalling: and wD, wS, #1 of a bool argument
                case Arm64Mnemonic.AND when instruction.Op0Reg is >= Arm64Register.W0 and <= Arm64Register.W30
                                            && instruction.Op1Kind == Arm64OperandKind.Register && instruction.Op2Kind == Arm64OperandKind.Immediate
                                            && instruction.Op2Imm == 1:
                {
                    if (Index(instruction.Op1Reg) is not (>= 0 and var from) || registers[from] is not { Kind: Kind.Argument, Index: var b } || !IsBool(b)
                        || Index(instruction.Op0Reg) > 28) return Fail(143);
                    registers[Index(instruction.Op0Reg)] = new Value(Kind.Bool, b);
                    continue;
                }
                // (gap-calls) array pinning: add xT, xA, #0x20 (&a[0]); cmp xA, #0; csel xD, xzr, xT, eq
                case Arm64Mnemonic.ADD when instruction.Op0Reg is >= Arm64Register.X0 and <= Arm64Register.X28
                                            && instruction.Op1Kind == Arm64OperandKind.Register && instruction.Op2Kind == Arm64OperandKind.Immediate
                                            && instruction.Op2Imm == 0x20 && instruction.Op3Kind != Arm64OperandKind.Immediate:
                {
                    if (Index(instruction.Op1Reg) is not (>= 0 and var from) || registers[from] is not { Kind: Kind.Argument, Index: var a } || !arrays.Contains(a))
                        return Fail(144);
                    registers[Index(instruction.Op0Reg)] = new Value(Kind.ArrayData, a);
                    continue;
                }
                case Arm64Mnemonic.CMP when instruction.Op0Reg is >= Arm64Register.X0 and <= Arm64Register.X30
                                            && instruction.Op1Kind == Arm64OperandKind.Immediate && instruction.Op1Imm == 0:
                    flags = registers[Index(instruction.Op0Reg)];
                    continue;
                case Arm64Mnemonic.CSEL when instruction.Op0Reg is >= Arm64Register.X0 and <= Arm64Register.X28:
                {
                    var zero1 = instruction.Op1Reg is Arm64Register.X31;
                    var zero2 = instruction.Op2Reg is Arm64Register.X31;
                    var data = zero1 ? Index(instruction.Op2Reg) : zero2 ? Index(instruction.Op1Reg) : -1;
                    if (data < 0 || flags is not { Kind: Kind.Argument, Index: var a } || !arrays.Contains(a)
                        || registers[data] is not { Kind: Kind.ArrayData } d || d.Index != a
                        || instruction.FinalOpConditionCode != (zero1 ? Arm64ConditionCode.EQ : Arm64ConditionCode.NE)) return Fail(146);
                    registers[Index(instruction.Op0Reg)] = new Value(Kind.Pinned, a);
                    continue;
                }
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
                    if (!wide && moved.Kind is Kind.Marshalled or Kind.ArrayData or Kind.Pinned or Kind.MarshalledDelegate) return Fail(145);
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
                    else if (target == keys.il2cpp_codegen_marshal_delegate && keys.il2cpp_codegen_marshal_delegate != 0)
                    {
                        if (registers[0] is not { Kind: Kind.Argument, Index: var d } || !delegates.Contains(d) || marshalled[d]++ > 0) return Fail(160);
                        Clobber();
                        registers[0] = new Value(Kind.MarshalledDelegate, d);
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
                        NativeCall(target);
                        Clobber();
                        registers[0] = new Value(Kind.Result, 0);
                    }
                    continue;
                }
                case Arm64Mnemonic.B when instruction.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL:
                    // (gap-calls) tail call of the native function itself: nothing to free (arrays are pinned in place), its result is ours
                    if (native == 0 && strings.Length == 0 && instruction.BranchTarget != keys.il2cpp_codegen_marshal_free)
                    {
                        if (keys.IsKeyFunctionAddress(instruction.BranchTarget) || app.MethodsByAddress.ContainsKey(instruction.BranchTarget)) return Fail(178);
                        NativeCall(instruction.BranchTarget);
                        registers[0] = new Value(Kind.Result, 0);
                        return Accept();
                    }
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
            if (native == 0 || nativeArguments == null || nativeVectors == null) return Fail(193);
            for (var i = 0; i < method.Parameters.Count; i++)
            {
                var arrived = slot[i].Vector ? nativeVectors[slot[i].Register] : nativeArguments[slot[i].Register];
                if (arrived.Index != i) return Fail(196);
                if (strings.Contains(i))
                {
                    if (marshalled[i] != 1 || freed[i] != 1 || arrived.Kind != Kind.Marshalled) return Fail(197);
                }
                else if (arrays.Contains(i))
                {
                    if (arrived.Kind != Kind.Pinned) return Fail(198);
                }
                else if (delegates.Contains(i))
                {
                    if (marshalled[i] != 1 || arrived.Kind != Kind.MarshalledDelegate) return Fail(200);
                }
                else if (!(arrived.Kind == Kind.Argument || arrived.Kind == Kind.Bool && IsBool(i))) return Fail(199);
            }
            return (new Wrapper(method, strings), native);
        }
    }

    private static readonly HashSet<string> SingleArgumentHelpers =
    [
        nameof(BaseKeyFunctionAddresses.il2cpp_codegen_marshal_string), nameof(BaseKeyFunctionAddresses.il2cpp_codegen_marshal_free),
        nameof(BaseKeyFunctionAddresses.il2cpp_codegen_marshal_delegate),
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
        const string marshalDelegate = nameof(BaseKeyFunctionAddresses.il2cpp_codegen_marshal_delegate);
        var changed = 0;
        foreach (var call in instructions.ToArray())
        {
            if (!call.IsCall || call.Operands.Count == 0 || call.Operands[0] is not MethodAnalysisContext target
                || (target.Attributes & MethodAttributes.PinvokeImpl) == 0) continue;
            var first = call.OpCode == OpCode.Call ? 2 : 1;
            foreach (var parameter in target.Parameters)
            {
                if (BlittableArray(parameter.ParameterType, method.AppContext))
                {
                    if (first + parameter.ParameterIndex < call.Operands.Count
                        && PinnedArray(graph, definitions, call.Operands[first + parameter.ParameterIndex]) is { } array)
                    {
                        call.SetOperand(first + parameter.ParameterIndex, array);
                        changed++;
                    }
                    continue;
                }
                if (IsMarshalledDelegate(parameter.ParameterType, method.AppContext))
                {
                    if (first + parameter.ParameterIndex < call.Operands.Count
                        && MarshalledDelegate(instructions, definitions, call, first + parameter.ParameterIndex, marshalDelegate) is { } producerCall)
                    {
                        producerCall.OpCode = OpCode.Move;
                        producerCall.SetOperands(producerCall.Operands[1], producerCall.Operands[2]);
                        changed++;
                    }
                    continue;
                }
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
                        // (2026-12-04 gap-boot) a phi of nothing but copies (the register still holding the pointer across a class-init
                        // guard's join: PlayReportManager.SaveRecordDataEvent) is a copy too
                        else if (instruction is { OpCode: OpCode.Phi, Operands: [LocalVariable phiTo, _, ..] } && !copies.Contains(phiTo)
                                 && instruction.Operands.Skip(1).All(o => o is LocalVariable l && copies.Contains(l)) && copies.Add(phiTo))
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
                    // (2026-12-04 gap-boot) a phi that is a copy, or whose result nothing reads (a stale register merged at a join)
                    if (instruction is { OpCode: OpCode.Phi, Operands: [LocalVariable merged, ..] }
                        && (copies.Contains(merged) || !instructions.Any(i => !ReferenceEquals(i, instruction) && i.Operands.Skip(i.Destination != null ? 1 : 0)
                            .Any(o => ReferenceEquals(o, merged) || o is MemoryOperand mo && (ReferenceEquals(mo.Base, merged) || ReferenceEquals(mo.Index, merged))))))
                        continue;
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

    // (gap-calls r8) the call `p = marshal_delegate(d)` whose result reaches the P/Invoke's argument `index` (through register
    // copies) and is used by nothing else than that argument and copies of it (runtime helpers taking X0 alone may still list it)
    private static Instruction? MarshalledDelegate(List<Instruction> instructions, Dictionary<LocalVariable, Instruction> definitions, Instruction call,
        int index, string marshalDelegate)
    {
        if (call.Operands[index] is not LocalVariable pointer) return null;
        var current = pointer;
        Instruction? producer = null;
        for (var depth = 0; depth < 8 && definitions.TryGetValue(current, out var definition); depth++)
        {
            if (definition is { OpCode: OpCode.Move, Operands: [_, LocalVariable source] }) { current = source; continue; }
            if (definition is { OpCode: OpCode.Call, Operands: [StringLiteral { Value: var helper }, LocalVariable, LocalVariable, ..] } && helper == marshalDelegate)
                producer = definition;
            break;
        }
        if (producer == null || producer.Operands[1] is not LocalVariable result) return null;
        var copies = new HashSet<LocalVariable> { result };
        for (var grown = true; grown;)
        {
            grown = false;
            foreach (var instruction in instructions)
                if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable to, LocalVariable from] } && copies.Contains(from) && copies.Add(to))
                    grown = true;
        }
        if (!copies.Contains(pointer)) return null;
        foreach (var instruction in instructions)
        {
            if (ReferenceEquals(instruction, producer)) continue;
            var uses = instruction.Operands.Select((o, k) => (o, k)).Where(x => x.o is LocalVariable l && copies.Contains(l)
                || x.o is MemoryOperand mem && (mem.Base is LocalVariable b && copies.Contains(b) || mem.Index is LocalVariable ix && copies.Contains(ix))).ToList();
            if (uses.Count == 0) continue;
            if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable to, LocalVariable _] } && copies.Contains(to)) continue;
            if (ReferenceEquals(instruction, call) && uses.All(u => u.k == index)) continue;
            var single = instruction.OpCode == OpCode.Call ? 2 : 1;
            if (instruction.IsCall && instruction.Operands[0] is StringLiteral { Value: var helper } && SingleArgumentHelpers.Contains(helper)
                && uses.All(u => u.k > single))
                continue;
            return null;
        }
        return producer;
    }

    // (gap-calls) the inlined pinning of an array argument a: `t = a + 0x20; if (a != 0) p = t else p = 0` - a phi of two inputs,
    // each defined alone in its own arm of the null test of a (the arm's only predecessor ends with the conditional jump on
    // a != 0 / a == 0): the zero arm reached when a == 0, the other arm a + 0x20 of that same a. Returns a, else null.
    private static LocalVariable? PinnedArray(Graphs.ISILControlFlowGraph graph, Dictionary<LocalVariable, Instruction> definitions, IOperand operand)
    {
        IOperand Root(IOperand o)
        {
            for (var depth = 0; depth < 8 && o is LocalVariable l && definitions.TryGetValue(l, out var d)
                 && d is { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0, Operands: [_, LocalVariable copied] }; depth++)
                o = copied;
            return o;
        }
        if (operand is not LocalVariable pointer || !definitions.TryGetValue(pointer, out var phi) || phi.OpCode != OpCode.Phi || phi.Operands.Count != 3)
            return null;
        Graphs.Block? BlockOf(Instruction instruction) => graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(instruction));
        var phiBlock = BlockOf(phi);
        if (phiBlock == null || phiBlock.Predecessors.Count != 2) return null;
        // the two inputs: one the constant 0 (or a local defined as 0), the other (a copy of) array + 0x20
        Instruction? zeroDefinition = null, dataDefinition = null;
        LocalVariable? array = null;
        foreach (var input in phi.Operands.Skip(1))
        {
            if (input is not LocalVariable local || !definitions.TryGetValue(local, out var d)) return null;
            if (d is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 }] }) { zeroDefinition = d; continue; }
            if (d is not { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0, Operands: [_, LocalVariable dataCopy] }) return null;
            if (!definitions.TryGetValue((LocalVariable)Root(dataCopy), out var add)
                || add is not { OpCode: OpCode.Add, Operands: [_, LocalVariable arrayCopy, Immediate { Value: 0x20 }] }
                || Root(arrayCopy) is not LocalVariable root || root.Type is not (null or SzArrayTypeAnalysisContext)) return null;
            dataDefinition = d;
            array = root;
        }
        if (zeroDefinition == null || dataDefinition == null || array == null) return null;
        var zeroArm = BlockOf(zeroDefinition);
        var dataArm = BlockOf(dataDefinition);
        if (zeroArm == null || dataArm == null || zeroArm == dataArm || zeroArm.Predecessors.Count != 1 || dataArm.Predecessors.Count != 1
            || zeroArm.Predecessors[0] != dataArm.Predecessors[0] || !phiBlock.Predecessors.Contains(zeroArm) || !phiBlock.Predecessors.Contains(dataArm))
            return null;
        // each arm holds only its definition (and a jump on)
        if (zeroArm.Instructions.Any(i => i != zeroDefinition && i.OpCode is not (OpCode.Jump or OpCode.Nop))
            || dataArm.Instructions.Any(i => i != dataDefinition && i.OpCode is not (OpCode.Jump or OpCode.Nop))) return null;
        var test = zeroArm.Predecessors[0];
        if (test.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump, Operands: [Graphs.Block taken, LocalVariable condition] }
            || !definitions.TryGetValue(condition, out var compare)
            || compare is not { OpCode: OpCode.CheckNotEqual or OpCode.CheckEqual, Operands: [_, LocalVariable tested, Immediate { Value: 0 }] }
            || Root(tested) != array) return null;
        // CheckNotEqual(a, 0) jumps to the data arm; CheckEqual(a, 0) to the zero arm
        if (compare.OpCode == OpCode.CheckNotEqual ? taken != dataArm : taken != zeroArm) return null;
        return array;
    }
}
