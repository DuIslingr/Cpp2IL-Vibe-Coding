using System;
using System.Collections.Generic;
using System.Linq;
using Disarm;
using Cpp2IL.Core.Api;
using Cpp2IL.Core.Il2CppApiFunctions;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.InstructionSets;

public class NewArmV8InstructionSet : Cpp2IlInstructionSet
{
    // Disarm retains the shifted immediate but discards hw when it is zero.
    // Read the actual instruction word so MOVK #0 also clears the correct lane.
    public static (ulong KeepMask, ulong Inserted, int Width, Arm64Register Destination)? MoveKeepContract(uint encoding)
    {
        if ((encoding & 0x7f800000u) != 0x72800000u) return null;
        var wide = (encoding & 0x80000000u) != 0;
        var shift = (int)((encoding >> 21) & 3) * 16;
        if (!wide && shift >= 32) return null;
        var widthMask = wide ? ulong.MaxValue : uint.MaxValue;
        var inserted = ((ulong)(encoding >> 5) & 0xffff) << shift;
        var keep = widthMask & ~(0xffffUL << shift);
        var destination = (Arm64Register)((int)(wide ? Arm64Register.X0 : Arm64Register.W0) + (encoding & 31));
        return (keep, inserted, wide ? 8 : 4, destination);
    }

    public static int ScalarFloatingPointWidth(Arm64Instruction instruction, OpCode opcode)
    {
        int Width(Arm64Register register) => register switch
        {
            >= Arm64Register.S0 and <= Arm64Register.S31 => 4,
            >= Arm64Register.D0 and <= Arm64Register.D31 => 8,
            _ => 0,
        };
        var width=Width(instruction.Op0Reg);
        if(width==0 || instruction.Op0Kind!=Arm64OperandKind.Register)return 0;
        if(instruction.Mnemonic==Arm64Mnemonic.FMOV && opcode==OpCode.Move)
            return instruction.Op1Kind==Arm64OperandKind.FloatingPointImmediate
                || instruction.Op1Kind==Arm64OperandKind.Register && Width(instruction.Op1Reg)==width ? width : 0;
        var arity=(instruction.Mnemonic,opcode) switch
        {
            (Arm64Mnemonic.FADD,OpCode.Add) or (Arm64Mnemonic.FSUB,OpCode.Subtract) or (Arm64Mnemonic.FABD,OpCode.Subtract)
                or (Arm64Mnemonic.FMUL,OpCode.Multiply) or (Arm64Mnemonic.FDIV,OpCode.Divide) => 3,
            (Arm64Mnemonic.FNEG,OpCode.Negate) or (Arm64Mnemonic.FABS,OpCode.Absolute) or (Arm64Mnemonic.FABD,OpCode.Absolute) => 2,
            _ => 0,
        };
        if(arity==0 || instruction.Op1Kind!=Arm64OperandKind.Register || Width(instruction.Op1Reg)!=width)return 0;
        if(arity==3 && (instruction.Op2Kind!=Arm64OperandKind.Register || Width(instruction.Op2Reg)!=width))return 0;
        return width;
    }

    [ThreadStatic]
    private static Dictionary<string, ulong>? adrpOffsets;

    // (BDSP 2026-12-02) IL2CPP 2019's finally bookkeeping: `int32_t __leave_targets_storage[N]` on the stack as an alloca
    // (sub x24, sp, #0x10; mov sp, x24), pushed and popped as [x24, w22, sxtw #2] (LeaveTargetStack). Such a buffer - its
    // register written once, read only as the base of 32-bit element accesses - is a managed int[N]: the sub becomes newarr,
    // each access [xA + i*4 + c] gets the array's element offset, and the array recovery makes it arr[i].
    // allocaArrays: normalized register -> element count; allocaAt: the sub's address
    [ThreadStatic]
    private static Dictionary<string, long>? allocaArrays;
    [ThreadStatic]
    private static HashSet<ulong>? allocaAt;
    [ThreadStatic]
    private static HashSet<ulong>? allocaSpSet;
    // the instructions whose memory access is an element of such a buffer (its address in any holder register)
    [ThreadStatic]
    private static HashSet<ulong>? allocaAccess;

    // the prologue's stack depths: where `add x29, sp, #k` set the frame pointer, k, and after the last sp move before the first
    // branch or call (null when there is no frame pointer)
    [ThreadStatic]
    private static (long AtFramePointer, long FrameOffset, long AfterPrologue)? frameDepth;

    private static void FindFrameDepth(List<Arm64Instruction> insns)
    {
        frameDepth = null;
        long depth = 0;
        (long, long)? fp = null;
        foreach (var n in insns.Take(40))
        {
            if (n.Mnemonic is Arm64Mnemonic.B or Arm64Mnemonic.BL or Arm64Mnemonic.BLR or Arm64Mnemonic.BR or Arm64Mnemonic.RET
                or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ) break;
            if (n.MemIndexMode is Arm64MemoryIndexMode.PreIndex or Arm64MemoryIndexMode.PostIndex && n.MemBase == Arm64Register.X31) depth += n.MemOffset;
            else if (n.Mnemonic is Arm64Mnemonic.ADD or Arm64Mnemonic.SUB && IsReg31(n.Op0Reg) && IsReg31(n.Op1Reg) && n.Op2Kind == Arm64OperandKind.Immediate)
                depth += n.Mnemonic == Arm64Mnemonic.ADD ? n.Op2Imm : -n.Op2Imm;
            else if (n is { Mnemonic: Arm64Mnemonic.ADD, Op0Reg: Arm64Register.X29, Op2Kind: Arm64OperandKind.Immediate } && IsReg31(n.Op1Reg))
                fp = (depth, n.Op2Imm);
        }
        if (fp is var (at, offset)) frameDepth = (at, offset, depth);
    }

    private static void FindAllocaArrays(List<Arm64Instruction> insns)
    {
        FindFrameDepth(insns);
        allocaArrays ??= new(); allocaAt ??= new(); allocaSpSet ??= new(); allocaAccess ??= new();
        allocaArrays.Clear(); allocaAt.Clear(); allocaSpSet.Clear(); allocaAccess.Clear();
        var trace = Environment.GetEnvironmentVariable("CPP2IL_TRACE_ALLOCA") == "1";
        var at = new Dictionary<ulong, int>();
        for (var i = 0; i < insns.Count; i++) at[insns[i].Address] = i;
        static bool SetsSp(Arm64Instruction n, Arm64Register from) => IsReg31(n.Op0Reg) && n.Op1Kind == Arm64OperandKind.Register && n.Op1Reg == from
            && (n.Mnemonic == Arm64Mnemonic.MOV || n.Mnemonic == Arm64Mnemonic.ADD && n.Op2Kind == Arm64OperandKind.Immediate && n.Op2Imm == 0);
        static bool X(Arm64Register r) => r is >= Arm64Register.X0 and <= Arm64Register.X30;
        static string? Slot(Arm64Instruction n) => n.MemIndexMode == Arm64MemoryIndexMode.Offset && n.MemAddendReg == Arm64Register.INVALID
            && (IsReg31(n.MemBase) || n.MemBase == Arm64Register.X29) ? (IsReg31(n.MemBase) ? "SP" : "FP") + n.MemOffset : null;
        for (var i = 0; i < insns.Count; i++)
        {
            var sub = insns[i];
            if (sub is not { Mnemonic: Arm64Mnemonic.SUB, Op2Kind: Arm64OperandKind.Immediate } || !IsReg31(sub.Op1Reg)
                || sub.Op0Reg is < Arm64Register.X0 or > Arm64Register.X28 || sub.Op2Imm is <= 0 or > 4096 || sub.Op2Imm % 4 != 0)
                continue;
            var reg = sub.Op0Reg;
            // (gap-memory r22) up to 32 instructions on (BattleSequenceSystem.DeleteAllVector zeroes 14 frame slots between `sub x21,
            // sp, #0x20` and `mov sp, x21`), the register not written again before sp takes it
            var spSets = insns.Skip(i + 1).Take(12).Where(n => SetsSp(n, reg)).Select(n => n.Address).ToList();
            var window = insns.Skip(i + 1).Take(32).ToList();
            var firstSet = window.FindIndex(n => SetsSp(n, reg));
            if (spSets.Count == 0) spSets = firstSet >= 0 && !window.Take(firstSet).Any(n => n.Op0Kind == Arm64OperandKind.Register && n.Op0Reg != Arm64Register.INVALID
                    && !n.Mnemonic.ToString().StartsWith("ST") && NormalizeRegister(n.Op0Reg) == NormalizeRegister(reg)
                    || n.Mnemonic.ToString().StartsWith("LDP") && n.Op1Reg != Arm64Register.INVALID && NormalizeRegister(n.Op1Reg) == NormalizeRegister(reg)
                    || n.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR or Arm64Mnemonic.B or Arm64Mnemonic.BR or Arm64Mnemonic.RET
                        or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ)
                ? window.Skip(firstSet).Take(1).Where(n => SetsSp(n, reg)).Select(n => n.Address).ToList()
                : new List<ulong>();
            if (trace) Console.Error.WriteLine($"alloca? 0x{sub.Address:X} {NormalizeRegister(reg)} setsSp={spSets.Count > 0}");
            if (spSets.Count == 0) continue;
            var size = sub.Op2Imm;
            // forward dataflow over the native code from the sub: which registers and frame slots hold the buffer's address
            // (copies, spills to the frame and reloads; a write, or a call for x0..x18, ends it). Proven holders only: a join
            // keeps what every way in agrees on. Any other use of a holder (an argument, arithmetic, a store elsewhere, an access
            // that is not one 32-bit element) gives up on this buffer.
            var states = new HashSet<string>?[insns.Count];
            var work = new Stack<int>();
            void Flow(int index, HashSet<string> incoming)
            {
                if (index < 0 || index >= insns.Count) return;
                if (states[index] == null) { states[index] = new(incoming); work.Push(index); return; }
                var before = states[index]!.Count;
                states[index]!.IntersectWith(incoming);
                if (states[index]!.Count != before) work.Push(index);
            }
            Flow(i + 1, [NormalizeRegister(reg)]);
            var ok = true;
            var accesses = new List<ulong>();
            while (work.Count > 0 && ok)
            {
                var k = work.Pop();
                var n = insns[k];
                var state = new HashSet<string>(states[k]!);
                bool Holds(Arm64Register r) => r != Arm64Register.INVALID && !IsReg31(r) && state.Contains(NormalizeRegister(r));
                var isMemory = n.Op1Kind == Arm64OperandKind.Memory || n.Op2Kind == Arm64OperandKind.Memory;
                var mnemonic = n.Mnemonic.ToString();
                if (spSets.Contains(n.Address)) { }
                else if (isMemory && Holds(n.MemBase))
                {
                    if (n.Mnemonic is not (Arm64Mnemonic.LDR or Arm64Mnemonic.STR or Arm64Mnemonic.LDUR or Arm64Mnemonic.STUR)
                        || n.Op0Reg is < Arm64Register.W0 or > Arm64Register.W31 || n.MemIndexMode != Arm64MemoryIndexMode.Offset
                        || (n.MemAddendReg != Arm64Register.INVALID
                            ? n.MemExtendOrShiftAmount != 2 || n.MemOffset != 0 || Holds(n.MemAddendReg)
                            : n.MemOffset < 0 || n.MemOffset % 4 != 0 || n.MemOffset >= size))
                    { ok = false; if (trace) Console.Error.WriteLine($"  access 0x{n.Address:X} {n}"); break; }
                    accesses.Add(n.Address);
                    if (mnemonic.StartsWith("LD")) state.Remove(NormalizeRegister(n.Op0Reg));
                }
                else if (isMemory && mnemonic.StartsWith("ST") && X(n.Op0Reg) && Holds(n.Op0Reg) && n.Mnemonic is Arm64Mnemonic.STR or Arm64Mnemonic.STUR
                         && Slot(n) is { } spill)
                    state.Add(spill);                                          // a spill to the frame
                else if (isMemory && n.Mnemonic is Arm64Mnemonic.LDR or Arm64Mnemonic.LDUR && X(n.Op0Reg) && Slot(n) is { } reload && state.Contains(reload))
                    state.Add(NormalizeRegister(n.Op0Reg));                     // its reload
                else if (n is { Mnemonic: Arm64Mnemonic.MOV, Op1Kind: Arm64OperandKind.Register } && X(n.Op0Reg) && Holds(n.Op1Reg))
                    state.Add(NormalizeRegister(n.Op0Reg));                     // a copy
                else
                {
                    // the callee-saved holder's own restore (epilogue ldp against sp) just ends it, below
                    var restore = isMemory && IsReg31(n.MemBase) && n.Mnemonic is Arm64Mnemonic.LDP or Arm64Mnemonic.LDR;
                    var stores = mnemonic.StartsWith("ST");
                    foreach (var r in new[] { stores ? n.Op0Reg : Arm64Register.INVALID, stores && mnemonic.StartsWith("STP") ? n.Op1Reg : Arm64Register.INVALID,
                                 n.Op1Kind == Arm64OperandKind.Register && !mnemonic.StartsWith("LDP") ? n.Op1Reg : Arm64Register.INVALID,
                                 n.Op2Kind == Arm64OperandKind.Register ? n.Op2Reg : Arm64Register.INVALID, n.Op3Reg,
                                 isMemory ? n.MemBase : Arm64Register.INVALID, n.MemAddendReg })
                        if (Holds(r) && !(restore && false))
                        {
                            // a callee-saved holder saved by an stp against sp (an inner prologue) is a spill of no consequence
                            if (stores && isMemory && IsReg31(n.MemBase)) continue;
                            ok = false; if (trace) Console.Error.WriteLine($"  use 0x{n.Address:X} {n}"); break;
                        }
                    if (!ok) break;
                }
                // writes end what a register held; calls end the caller-saved ones
                if (!(isMemory && mnemonic.StartsWith("ST")) && n.Op0Kind == Arm64OperandKind.Register && n.Op0Reg != Arm64Register.INVALID && !IsReg31(n.Op0Reg)
                    && !(n.Mnemonic is Arm64Mnemonic.MOV && Holds(n.Op1Reg) && X(n.Op0Reg))
                    && !(n.Mnemonic is Arm64Mnemonic.LDR or Arm64Mnemonic.LDUR && Slot(n) is { } r2 && state.Contains(r2) && X(n.Op0Reg)))
                    state.Remove(NormalizeRegister(n.Op0Reg));
                if (mnemonic.StartsWith("LDP") && n.Op1Reg != Arm64Register.INVALID) state.Remove(NormalizeRegister(n.Op1Reg));
                if (isMemory && mnemonic.StartsWith("ST") && Slot(n) is { } overwritten && !(X(n.Op0Reg) && Holds(n.Op0Reg))) state.Remove(overwritten);
                if (n.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR)
                    state.RemoveWhere(h => h.StartsWith("X") && int.TryParse(h[1..], out var g) && g <= 18);
                // successors
                if (n.Mnemonic is Arm64Mnemonic.RET or Arm64Mnemonic.BR) continue;
                var target = n.Mnemonic is Arm64Mnemonic.B or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ
                    ? (ulong?)(n.Mnemonic is Arm64Mnemonic.B ? n.BranchTarget : (ulong)((long)n.Address + (n.Mnemonic is Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ ? n.Op2Imm : n.Op1Imm)))
                    : null;
                if (target is { } t && at.TryGetValue(t, out var ti)) Flow(ti, state);
                var unconditional = n.Mnemonic == Arm64Mnemonic.B && n.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL;
                if (!unconditional) Flow(k + 1, state);
            }
            if (!ok) continue;
            allocaArrays[NormalizeRegister(reg)] = size / 4;
            allocaAt.Add(sub.Address);
            allocaSpSet.UnionWith(spSets);
            allocaAccess.UnionWith(accesses);
            if (trace) Console.Error.WriteLine($"  alloca int[{size / 4}] at 0x{sub.Address:X}, {accesses.Count} element accesses");
        }
    }

    private static readonly Arm64CallingConventionResolver CallingConventions = new();

    public override BaseCallingConventionResolver CallingConventionResolver => CallingConventions;

    private static Immediate Imm(long value) => new(value);
    private static Immediate Imm(ulong value) => new(unchecked((long)value));

    // (BDSP fork) System.Math methods the rounding lifts call, per application
    // (gen-mem) per application, weakly: a strong static keyed by the context kept the whole model alive after a run
    private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<ApplicationAnalysisContext, System.Collections.Concurrent.ConcurrentDictionary<string, MethodAnalysisContext?>> MathMethods = new();

    private static string NormalizeRegister(Arm64Register reg) => reg switch
    {
        >= Arm64Register.W0 and <= Arm64Register.W31 => "X" + (reg - Arm64Register.W0),
        >= Arm64Register.X0 and <= Arm64Register.X31 => "X" + (reg - Arm64Register.X0),
        >= Arm64Register.V0 and <= Arm64Register.V31 => "V" + (reg - Arm64Register.V0),
        >= Arm64Register.D0 and <= Arm64Register.D31 => "V" + (reg - Arm64Register.D0),
        >= Arm64Register.S0 and <= Arm64Register.S31 => "V" + (reg - Arm64Register.S0),
        >= Arm64Register.H0 and <= Arm64Register.H31 => "V" + (reg - Arm64Register.H0),
        >= Arm64Register.B0 and <= Arm64Register.B31 => "V" + (reg - Arm64Register.B0),
        _ => reg.ToString()
    };

    private static Register Reg(Arm64Register reg) => new(null, NormalizeRegister(reg));

    // FCMP/FCMPE set NZCV from an IEEE comparison, not integer subtraction.
    // Unordered (NaN) is N=0,Z=0,C=1,V=1. Keep V: signed ARM conditions use it.
    public static List<Instruction> FloatingCompareFlags(IOperand left, IOperand right, bool doublePrecision)
    {
        if (right is Immediate { Value: 0 } or FloatLiteral { Value: 0 } or DoubleLiteral { Value: 0 })
            right = doublePrecision ? new DoubleLiteral(0) : new FloatLiteral(0);
        var n = new Register(null, "N");
        var z = new Register(null, "Z");
        var c = new Register(null, "C");
        var v = new Register(null, "V");
        var greater = new Register(null, "FP_GREATER");
        var ordered = new Register(null, "FP_ORDERED");
        return
        [
            new(0, OpCode.CheckLess, n, left, right),
            new(1, OpCode.CheckEqual, z, left, right),
            new(2, OpCode.Not, c, n),
            new(3, OpCode.CheckGreater, greater, left, right),
            new(4, OpCode.Or, ordered, n, z),
            new(5, OpCode.Or, ordered, ordered, greater),
            new(6, OpCode.Not, v, ordered),
        ];
    }

    public static int StoreWidth(Arm64Mnemonic mnemonic,Arm64Register register)
        => mnemonic is Arm64Mnemonic.STRB or Arm64Mnemonic.STURB ? 1
            : mnemonic is Arm64Mnemonic.STRH or Arm64Mnemonic.STURH ? 2
            : register switch
            {
                >= Arm64Register.V0 and <= Arm64Register.V31 => 16,
                >= Arm64Register.X0 and <= Arm64Register.X31 => 8,
                >= Arm64Register.D0 and <= Arm64Register.D31 => 8,
                >= Arm64Register.W0 and <= Arm64Register.W31 => 4,
                >= Arm64Register.S0 and <= Arm64Register.S31 => 4,
                >= Arm64Register.H0 and <= Arm64Register.H31 => 2,
                >= Arm64Register.B0 and <= Arm64Register.B31 => 1,
                _ => 0
            };

    // integer register 31 is SP or ZR depending on context, callers must decide which
    public static int ReadWidth(Arm64Mnemonic mnemonic, Arm64Register register)
        => mnemonic is Arm64Mnemonic.LDRB or Arm64Mnemonic.LDURB or Arm64Mnemonic.LDRSB or Arm64Mnemonic.LDURSB ? 1
            : mnemonic is Arm64Mnemonic.LDRH or Arm64Mnemonic.LDURH or Arm64Mnemonic.LDRSH or Arm64Mnemonic.LDURSH ? 2
            : mnemonic is Arm64Mnemonic.LDRSW or Arm64Mnemonic.LDURSW or Arm64Mnemonic.LDPSW ? 4
            : StoreWidth(Arm64Mnemonic.STR, register);

    private static bool IsReg31(Arm64Register reg) => reg is Arm64Register.X31 or Arm64Register.W31;

    public override ulong GetUnboxedMethodTarget(MethodAnalysisContext method)
    {
        if (method.IsStatic || method.DeclaringType?.IsValueType != true || method.UnderlyingPointer == 0) return 0;
        var binary = method.AppContext.Binary;
        if (!binary.TryMapVirtualAddressToRaw(method.UnderlyingPointer, out var mapped)) return 0;
        var raw = (int)mapped;
        if (raw < 0 || raw > binary.RawLength - 8) return 0;
        var body = Disassembler.Disassemble(binary.GetRawBinaryContent().Slice(raw,8),
            method.UnderlyingPointer,new(true,true,false)).ToList();
        var target = RecognizeUnboxingAdjustor(body);
        return target != 0 && binary.TryMapVirtualAddressToRaw(target,out _) ? target
            : Cpp2IL.Core.Analysis.NativeScalarReceiverForwarders.Target(method);
    }

    public static ulong RecognizeUnboxingAdjustor(IReadOnlyList<Arm64Instruction> body)
    {
        if (body.Count != 2 || body[0].Mnemonic != Arm64Mnemonic.ADD
            || body[0].Op0Reg != Arm64Register.X0 || body[0].Op1Reg != Arm64Register.X0
            || body[0].Op2Kind != Arm64OperandKind.Immediate || body[0].Op2Imm != 16
            || body[1].Mnemonic != Arm64Mnemonic.B
            || body[1].MnemonicConditionCode is not (Arm64ConditionCode.NONE or Arm64ConditionCode.AL)) return 0;
        var target = body[1].BranchTarget;
        return target != 0 && (target & 3) == 0 && target != body[0].Address && target != body[1].Address ? target : 0;
    }

    // (BDSP fork) P/Invoke wrappers. On a statically linked IL2CPP player (Switch: DllImport "__Internal") a P/Invoke method's
    // body is the marshalling wrapper around a direct call to the native function, and clang inlines that wrapper into its
    // managed callers, which then call the native function itself - an address no metadata names ("Method not found").
    // Only a wrapper that marshals nothing maps back to its managed method, so a call there means exactly a call of the P/Invoke:
    //   b N                                                  (arguments and result pass through unchanged; Wwise, Pia, NEX...)
    //   stp x29,x30,[sp,#-16]!; mov x29,sp; bl N; <norm>; ldp x29,x30,[sp],#16; ret
    // where <norm> only normalises the native result to the managed return type: cmp w0,#0 + cset w0,ne / tst w0,#0xff +
    // cset w0,ne (bool), and w0,w0,#1 (bool), and x0,x0,#0xffffffff (a 4-byte value). Before the transfer it allows a bool
    // argument's `and wK,wK,#1` and a same-slot `ldr r,[sp,#k]; str r,[sp,#k]` through a register no argument uses. Anything
    // else (string / array / delegate / struct marshalling) is not a pass-through and stays unresolved.
    public override ulong GetPInvokeForwardTarget(MethodAnalysisContext method)
    {
        if ((method.Attributes & System.Reflection.MethodAttributes.PinvokeImpl) == 0 || method.UnderlyingPointer == 0
            || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var binary = method.AppContext.Binary;
        if (!binary.TryMapVirtualAddressToRaw(method.UnderlyingPointer, out var mapped)) return 0;
        const int window = 64;
        var raw = (int)mapped;
        if (raw < 0 || raw > binary.RawLength - window) return 0;
        var body = new List<Arm64Instruction>();
        try
        {
            foreach (var instruction in Disassembler.Disassemble(binary.GetRawBinaryContent().Slice(raw, window), method.UnderlyingPointer, new(true, true, false)))
            {
                body.Add(instruction);
                if (instruction.Mnemonic is Arm64Mnemonic.B or Arm64Mnemonic.RET or Arm64Mnemonic.BR) break;
            }
        }
        catch
        {
            return 0;
        }
        return RecognizePInvokeForward(body, method);
    }

    public static ulong RecognizePInvokeForward(IReadOnlyList<Arm64Instruction> body, MethodAnalysisContext method)
    {
        var types = method.AppContext.SystemTypes;
        // FP argument registers the managed signature occupies (AAPCS64; HFAs take one V register per field); X0-X7 are never scratch
        // V registers that carry an argument: an HFA that no longer fits goes to the stack and closes the V registers (NSRN = 8)
        // without occupying the ones left
        var floatingAllocated = 0;
        var floatingUsed = 0;
        foreach (var parameter in method.Parameters)
        {
            if (Arm64HfaLayout.Fields(parameter.ParameterType) is { } fields)
            {
                if (floatingAllocated + fields.Length <= 8) floatingUsed = floatingAllocated += fields.Length;
                else floatingAllocated = 8;
            }
            else if (BaseCallingConventionResolver.IsFloatingPoint(parameter.ParameterType))
            {
                if (floatingAllocated < 8) floatingUsed = ++floatingAllocated;
            }
        }
        bool Scratch(Arm64Register register) => register switch
        {
            >= Arm64Register.X0 and <= Arm64Register.X7 or >= Arm64Register.W0 and <= Arm64Register.W7 => false,
            >= Arm64Register.X8 and <= Arm64Register.X17 or >= Arm64Register.W8 and <= Arm64Register.W17 => true,
            >= Arm64Register.S0 and <= Arm64Register.S31 => register - Arm64Register.S0 >= floatingUsed,
            >= Arm64Register.D0 and <= Arm64Register.D31 => register - Arm64Register.D0 >= floatingUsed,
            _ => false,
        };
        bool Unconditional(Arm64Instruction instruction) => instruction.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL;
        bool IsImmediate(Arm64Instruction instruction, int index, long value) => index switch
        {
            1 => instruction.Op1Kind == Arm64OperandKind.Immediate && instruction.Op1Imm == value,
            2 => instruction.Op2Kind == Arm64OperandKind.Immediate && instruction.Op2Imm == value,
            _ => false,
        };
        // pass-through steps before the transfer
        bool ArgumentStep(IReadOnlyList<Arm64Instruction> code, ref int at)
        {
            var instruction = code[at];
            // a bool argument: and wK, wK, #1
            if (instruction.Mnemonic == Arm64Mnemonic.AND && instruction.Op0Kind == Arm64OperandKind.Register
                && instruction.Op1Kind == Arm64OperandKind.Register && instruction.Op0Reg == instruction.Op1Reg
                && instruction.Op0Reg is >= Arm64Register.W0 and <= Arm64Register.W7 && IsImmediate(instruction, 2, 1))
            {
                // the K-th integer register must be a bool parameter: only simple (one-register integer) parameters before it
                var integer = method.IsStatic ? 0 : 1;
                foreach (var parameter in method.Parameters)
                {
                    if (Arm64HfaLayout.Fields(parameter.ParameterType) != null || BaseCallingConventionResolver.IsFloatingPoint(parameter.ParameterType))
                        continue;
                    if (Arm64CallingConventionResolver.PairSize(parameter.ParameterType) > 0) return false;
                    if (integer == instruction.Op0Reg - Arm64Register.W0)
                    {
                        if (parameter.ParameterType != types.SystemBooleanType) return false;
                        at++;
                        return true;
                    }
                    integer++;
                }
                return false;
            }
            // ldr r, [sp, #k]; str r, [sp, #k] through a scratch register: the stack argument stays as it was
            if (instruction.Mnemonic == Arm64Mnemonic.LDR && at + 1 < code.Count && code[at + 1] is var store
                && store.Mnemonic == Arm64Mnemonic.STR && Scratch(instruction.Op0Reg) && store.Op0Reg == instruction.Op0Reg
                && IsReg31(instruction.MemBase) && IsReg31(store.MemBase)
                && instruction.MemIndexMode == Arm64MemoryIndexMode.Offset && store.MemIndexMode == Arm64MemoryIndexMode.Offset
                && instruction.MemOffset == store.MemOffset)
            {
                at += 2;
                return true;
            }
            return false;
        }
        bool Inside(ulong target) => target >= body[0].Address && target < body[0].Address + 64;

        var i = 0;
        while (i < body.Count && ArgumentStep(body, ref i)) { }
        if (i >= body.Count) return 0;
        // the tail jump
        if (body[i].Mnemonic == Arm64Mnemonic.B && Unconditional(body[i]))
            return body[i].BranchTarget is not 0 and var tail && !Inside(tail) && (tail & 3) == 0 ? tail : 0;
        // the framed call: stp x29, x30, [sp, #-16]!; mov x29, sp
        if (!(body[i].Mnemonic == Arm64Mnemonic.STP && body[i].Op0Reg == Arm64Register.X29 && body[i].Op1Reg == Arm64Register.X30
              && IsReg31(body[i].MemBase) && body[i].MemIndexMode == Arm64MemoryIndexMode.PreIndex && body[i].MemOffset == -16))
            return 0;
        i++;
        if (i >= body.Count || body[i].Op0Reg != Arm64Register.X29 || body[i].Mnemonic is not (Arm64Mnemonic.MOV or Arm64Mnemonic.ADD)) return 0;
        i++;
        while (i < body.Count && ArgumentStep(body, ref i)) { }
        if (i >= body.Count || body[i].Mnemonic != Arm64Mnemonic.BL || body[i].BranchTarget == 0 || Inside(body[i].BranchTarget)) return 0;
        var target = body[i].BranchTarget;
        if ((target & 3) != 0) return 0;
        i++;
        // the result's normalisation
        var returnsBool = method.ReturnType == types.SystemBooleanType;
        if (i + 1 < body.Count && returnsBool && body[i + 1].Mnemonic == Arm64Mnemonic.CSET && body[i + 1].Op0Reg == Arm64Register.W0
            && body[i + 1].FinalOpConditionCode == Arm64ConditionCode.NE && body[i].Op0Reg == Arm64Register.W0
            && (body[i].Mnemonic == Arm64Mnemonic.CMP && IsImmediate(body[i], 1, 0)
                || body[i].Mnemonic == Arm64Mnemonic.TST && IsImmediate(body[i], 1, 0xff)))
            i += 2;
        else if (i < body.Count && body[i].Mnemonic == Arm64Mnemonic.AND && body[i].Op1Kind == Arm64OperandKind.Register
                 && (returnsBool && body[i].Op0Reg == Arm64Register.W0 && body[i].Op1Reg == Arm64Register.W0 && IsImmediate(body[i], 2, 1)
                     || !returnsBool && body[i].Op0Reg == Arm64Register.X0 && body[i].Op1Reg == Arm64Register.X0
                        && IsImmediate(body[i], 2, 0xffffffffL) && method.ReturnType.IsValueType
                        && TypeSizes.UnboxedSize(method.ReturnType, 8) == 4))
            i++;
        // ldp x29, x30, [sp], #16; ret
        if (i + 1 >= body.Count || body[i].Mnemonic != Arm64Mnemonic.LDP || body[i].Op0Reg != Arm64Register.X29
            || body[i].MemIndexMode != Arm64MemoryIndexMode.PostIndex || body[i + 1].Mnemonic != Arm64Mnemonic.RET)
            return 0;
        return target;
    }

    // Multiple methods folded onto one address: the one whose argument list the call is lifted with (before any of them is
    // chosen), the one with the most arguments so nothing gets truncated. (BDSP fork) Count argument REGISTERS, not parameters:
    // identical folded code has one ABI, but a 9..16-byte struct is modelled as an X register pair only when its size is proven
    // (not for a generic instance such as ScriptPlayable<T>), so the first of IsValid<ScriptPlayable<T>> /
    // IsValid<AnimationClipPlayable> took X0 for the struct and X1 for the MethodInfo the caller really passes in X2 - which then
    // could not pick the instance. Arm64HfaRecovery builds the pair / HFA arguments of such a call with this same method.
    public static MethodAnalysisContext RepresentativeCallee(IReadOnlyList<MethodAnalysisContext> candidates)
    {
        if (candidates.Count == 1) return candidates[0];
        // an open generic definition sits at its first instance's address without code of its own (see
        // MetadataResolver.SoleConcreteInstance): its signature (U for a struct) is not the ABI of the code there
        var definitions = candidates.OfType<ConcreteGenericMethodAnalysisContext>().Select(c => c.BaseMethodContext).ToHashSet();
        if (definitions.Count > 0 && candidates.Where(c => !definitions.Contains(c)).ToList() is { Count: > 0 } real)
            candidates = real;
        var chosen = candidates[0];
        var mostArguments = -1;
        var mostRegisters = -1;
        foreach (var method in candidates)
        {
            var arguments = method.Parameters.Count + (method.IsStatic ? 0 : 1);
            var registers = CallingConventions.ResolveForManaged(method)
                .Sum(o => o is Register { Name: var name } && name.StartsWith("pair_arg_", StringComparison.Ordinal) ? 2 : 1);
            if (registers > mostRegisters || registers == mostRegisters && arguments > mostArguments)
            {
                mostArguments = arguments;
                mostRegisters = registers;
                chosen = method;
            }
        }
        return chosen;
    }

    private ulong AnalysisPointer(MethodAnalysisContext context)
        => GetUnboxedMethodTarget(context) is not 0 and var target ? target : context.UnderlyingPointer;

    public override BinarySlice GetRawBytesForMethod(MethodAnalysisContext context, bool isAttributeGenerator)
    {
        var binary = context.AppContext.Binary;
        var pointer = AnalysisPointer(context);
        var provenLength=Cpp2IL.Core.Analysis.NativeScalarReceiverForwarders.ProvenLength(context,pointer);
        if(provenLength>0)
            return new BinarySlice(binary,checked((int)binary.MapVirtualAddressToRaw(pointer)),provenLength);

        // ELF unwind records describe the entire native function, including
        // unregistered unboxed entries. A next metadata pointer can lie tens of
        // kilobytes beyond the real function and must not extend its body.
        if (binary is LibCpp2IL.Elf.ElfFile elf && elf.TryGetUnwindFunctionLength(pointer, out var unwindLength)
            && binary.TryMapVirtualAddressToRaw(pointer, out var unwindRaw)
            && unwindRaw >= 0 && unwindRaw <= binary.RawLength - unwindLength)
            return new BinarySlice(binary, checked((int)unwindRaw), unwindLength);

        if (context is not ConcreteGenericMethodAnalysisContext)
        {
            //Managed method or attr gen => grab raw byte range between a and b
            var startOfNextFunction = context.AppContext.GetAddressOfNextFunctionStart(pointer);
            var count = (int)(startOfNextFunction - pointer);

            if (startOfNextFunction > 0)
            {
                // (BDSP harness: a method pointer outside every segment - one near the end of .text - must not throw)
                if (binary.TryMapVirtualAddressToRaw(pointer, out var startRaw64))
                {
                    var startRaw = (int)startRaw64;
                    if (startRaw > 0 && startRaw + count <= binary.RawLength)
                        return new BinarySlice(binary, startRaw, count);
                }
            }
        }

        var result = NewArm64Utils.GetArm64MethodBodyAtVirtualAddress(context.AppContext, pointer);
        var lastInsn = result.LastValid();

        if (!binary.TryMapVirtualAddressToRaw(pointer, out var start64) || !binary.TryMapVirtualAddressToRaw(lastInsn.Address, out var lastInsnRaw64))
            return new BinarySlice(binary, 0, 0);
        var start = (int)start64;
        // Map the last instruction (always within segment) and add 4 (ARM64 instruction size).
        // This avoids mapping endVa which may land exactly at a segment boundary gap.
        var end = (int)lastInsnRaw64 + 4;

        //Sanity check
        if (start < 0 || end < 0 || start >= binary.RawLength || end >= binary.RawLength || end < start)
            return new BinarySlice(binary, 0, 0);

        return new BinarySlice(binary, start, end - start);
    }

    public override List<IOperand> GetParameterOperandsFromMethod(MethodAnalysisContext context)
    {
        return CallingConventions.ResolveForOwnParameters(context).ToList();
    }

    public override (IReadOnlyList<ulong> DataReferences, IReadOnlyList<ulong> CallTargets) InspectPotentialThrowHelper(ApplicationAnalysisContext context, ulong address)
    {
        //Deliberately not calling NewArm64Utils here, it's too slow
        const int maxInstructions = 48;

        var binary = context.Binary;
        var rawStart = (int)binary.MapVirtualAddressToRaw(address);
        if (rawStart <= 0)
            return ([], []);

        var content = binary.GetRawBinaryContent();
        var window = System.Math.Min(maxInstructions * 4, content.Length - rawStart);
        if (window < 4)
            return ([], []);

        List<Arm64Instruction> body;
        try
        {
            body = Disassembler.Disassemble(content.Slice(rawStart, window), address, new Disassembler.Options(true, true, false)).ToList();
        }
        catch
        {
            return ([], []);
        }

        var dataReferences = new List<ulong>();
        var callTargets = new List<ulong>();
        var pages = new Dictionary<Arm64Register, ulong>();
        var keys = context.GetOrCreateKeyFunctionAddresses();
        var raises = new HashSet<ulong> { keys.il2cpp_raise_exception,
            keys.il2cpp_vm_exception_raise, keys.il2cpp_codegen_raise_exception };
        raises.Remove(0);

        foreach (var insn in body)
        {
            switch (insn.Mnemonic)
            {
                case Arm64Mnemonic.ADRP:
                    pages[insn.Op0Reg] = (ulong)((long)(insn.Address & ~0xFFFUL) + insn.Op1Imm);
                    break;
                case Arm64Mnemonic.ADD when insn.Op2Kind == Arm64OperandKind.Immediate && pages.TryGetValue(insn.Op1Reg, out var page):
                    dataReferences.Add(page + (ulong)insn.Op2Imm);
                    break;
                case Arm64Mnemonic.ADR:
                    dataReferences.Add((ulong)((long)insn.Address + insn.Op1Imm));
                    break;
                case Arm64Mnemonic.BL:
                    callTargets.Add(insn.BranchTarget);
                    break;
            }

            if (insn.Mnemonic != Arm64Mnemonic.ADRP && insn.Op0Kind == Arm64OperandKind.Register)
                pages.Remove(insn.Op0Reg);
            if (insn.Mnemonic == Arm64Mnemonic.BL && raises.Contains(insn.BranchTarget))
                break; // A positively identified noreturn call terminates this path.
            
            if (insn.Mnemonic is Arm64Mnemonic.RET or Arm64Mnemonic.RETAA or Arm64Mnemonic.RETAB or Arm64Mnemonic.BR or Arm64Mnemonic.INVALID
                || (insn.Mnemonic == Arm64Mnemonic.B && insn.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL))
                break;
        }

        return (dataReferences, callTargets);
    }

    public override bool HasExceptionWrapperShape(ApplicationAnalysisContext context, ulong address)
    {
        try
        {
            var raw = (int)context.Binary.MapVirtualAddressToRaw(address);
            var content = context.Binary.GetRawBinaryContent();
            if (raw <= 0 || raw >= content.Length) return false;
            var bytes = content.Slice(raw, Math.Min(48 * 4, content.Length - raw));
            var body = Disassembler.Disassemble(bytes, address, new(true, true, false)).ToList();
            var keys = context.GetOrCreateKeyFunctionAddresses();
            var raises = new HashSet<ulong> { keys.il2cpp_raise_exception, keys.il2cpp_vm_exception_raise,
                keys.il2cpp_codegen_raise_exception };
            raises.Remove(0);
            return HasExceptionWrapperShape(body, raises);
        }
        catch
        {
            return false;
        }
    }

    internal static bool HasExceptionWrapperShape(IReadOnlyList<Arm64Instruction> body, ISet<ulong> raises)
    {
        foreach (var instruction in body)
        {
            if (instruction.Mnemonic is Arm64Mnemonic.RET or Arm64Mnemonic.RETAA or Arm64Mnemonic.RETAB)
                return true;
            if (instruction.Mnemonic == Arm64Mnemonic.BL && raises.Contains(instruction.BranchTarget))
                return true; // positively resolved non-returning runtime raise
            if (instruction.Mnemonic == Arm64Mnemonic.B)
                return instruction.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL
                    && instruction.BranchTarget != instruction.Address;
            switch (instruction.Mnemonic)
            {
                case Arm64Mnemonic.STP or Arm64Mnemonic.STR or Arm64Mnemonic.STUR:
                    if (instruction.MemBase != Arm64Register.X31)
                        return false; // output/object/global mutation is application behavior
                    break;
                case Arm64Mnemonic.NOP or Arm64Mnemonic.ADR or Arm64Mnemonic.ADRP
                    or Arm64Mnemonic.ADD or Arm64Mnemonic.SUB or Arm64Mnemonic.MOV
                    or Arm64Mnemonic.MOVZ or Arm64Mnemonic.MOVK
                    or Arm64Mnemonic.LDR or Arm64Mnemonic.LDUR or Arm64Mnemonic.LDP
                    or Arm64Mnemonic.BL:
                    break;
                default:
                    return false; // conditional flow, indirect calls, unknown effects
            }
        }
        return false; // a bounded scan with no terminal is incomplete evidence
    }

    public override List<Instruction> GetIsilFromMethod(MethodAnalysisContext context)
    {
        var pointer=AnalysisPointer(context);
        var provenLength=Cpp2IL.Core.Analysis.NativeScalarReceiverForwarders.ProvenLength(context,pointer);
        var insns=provenLength>0?Disassembler.Disassemble(context.AppContext.Binary.GetRawBinaryContent()
            .Slice(checked((int)context.AppContext.Binary.MapVirtualAddressToRaw(pointer)),provenLength),
            pointer,new(true,true,false)).ToList():NewArm64Utils.GetArm64MethodBodyAtVirtualAddress(context.AppContext,pointer).ToList();
        Cpp2IL.Core.Analysis.AnalysisProfiler.Here();

        if (adrpOffsets == null) // initializers for ThreadStatic fields only run on the first thread
            adrpOffsets = new();
        else
            adrpOffsets.Clear();
        FindAllocaArrays(insns);
        Cpp2IL.Core.Analysis.AnalysisProfiler.Here();

        var instructions = new List<Instruction>();
        var addresses = new List<ulong>();
        var internalAddresses = insns.Select(instruction => instruction.Address).ToHashSet();

        var markers = new HashSet<Instruction>();
        // (2026-12-02) a replacement is the lift of the native instruction it stands for and keeps its address (a typed catch's
        // test at the start of a try inside the handler: the try's first block); prefixes (markers, shadow stores) have none
        void EmitPlanned(List<Instruction> planned, ulong address, bool replacement = false)
        {
            foreach (var p in planned)
            {
                p.Index = instructions.Count;
                instructions.Add(p);
                addresses.Add(address);
                if (p.OpCode != OpCode.Nop && !replacement) markers.Add(p);
            }
        }

        var tables = new Dictionary<int, Arm64JumpTableRecovery.Table>();
        Func<ulong,int,byte[]?>? readOnlyData = context.AppContext.Binary switch
        {
            LibCpp2IL.Elf.ElfFile elf => elf.ReadOnlyMappedData,
            // (BDSP fork) the Switch NSO had no table recovery at all: every switch stayed an indirect jump
            LibCpp2IL.NintendoSwitch.NsoFile nso => nso.ReadOnlyMappedData,
            _ => null,
        };
        if (readOnlyData != null)
            foreach(var table in Arm64JumpTableRecovery.RecognizeAll(insns,readOnlyData))
                tables[table.LoadIndex]=table;

        // (BDSP 2026-11-30) native try/catch: pads rewritten, span entries marked - NativeTryRegions (after the jump tables: a
        // switch inside a protected region needs its targets for the region's control flow)
        var tryPlan = Cpp2IL.Core.Analysis.NativeTryRegions.Enabled
            ? Cpp2IL.Core.Analysis.NativeTryRegions.Build(context, insns, NormalizeRegister,
                tables.Values.ToDictionary(t => t.BranchIndex, t => t.Targets)) : null;
        context.NativeTryRegions = tryPlan?.Regions;
        // (gap-typetail) ADRP page registers known at each block's entry (dataflow, not layout order)
        var flowKeys = context.AppContext.GetOrCreateKeyFunctionAddresses();
        var raisesForFlow = new HashSet<ulong> { flowKeys.il2cpp_raise_exception, flowKeys.il2cpp_vm_exception_raise, flowKeys.il2cpp_codegen_raise_exception };
        raisesForFlow.Remove(0);
        var pageEntries = Arm64PageRegisterFlow.EntryStates(insns, tables.Values.Select(t => (t.BranchIndex, t.Targets)), raisesForFlow, NormalizeRegister);
        Cpp2IL.Core.Analysis.AnalysisProfiler.Here();
        for (var i = 0; i < insns.Count; i++)
        {
            if (pageEntries.TryGetValue(insns[i].Address, out var pageEntry))
            {
                adrpOffsets.Clear();
                foreach (var (register, page) in pageEntry) adrpOffsets[register] = page;
            }
            if (tryPlan != null)
            {
                if (tryPlan.Prefix.TryGetValue(insns[i].Address, out var prefix)) EmitPlanned(prefix, insns[i].Address);
                if (tryPlan.Replace.TryGetValue(insns[i].Address, out var replacement))
                {
                    // (the handler's caught marker and jump, which also replace a native instruction, stay markers)
                    EmitPlanned(replacement, insns[i].Address, replacement: !replacement.Any(p => p.Operands.FirstOrDefault() is StringLiteral));
                    continue;
                }
            }
            if (!tables.TryGetValue(i, out var table))
            {
                if (Cpp2IL.Core.Analysis.Arm64InternalContinuationRecovery.For(context, insns[i], internalAddresses) is { } continuation)
                {
                    // Map BOTH the original branch address (incoming CFG
                    // edges) and the detached thunk's real instruction PCs.
                    var start = instructions.Count;
                    foreach (var native in continuation)
                        ConvertInstructionStatement(native, instructions, addresses, context);
                    if (instructions.Count == start) throw new InvalidOperationException("internal continuation emitted no load/jump");
                    addresses[start] = insns[i].Address;
                    continue;
                }
                ConvertInstructionStatement(insns[i], instructions, addresses, context);
                continue;
            }
            // Snapshot before the target register overwrites the index. Preserve
            // its exact native value on every selected edge, even if it is live.
            // Scheduled scalar constants are observable on every selected edge.
            // The recognizer proves they cannot change selector/table registers.
            // (2026-12-04 gap-boot) the index snapshot first: scheduled work after the load may reuse the index register
            Arm64JumpTableRecovery.Snapshot(table, insns[i].Address, instructions, addresses);
            if(table.AddIndex>=0)
                for(var scheduled=i+1;scheduled<table.BranchIndex;scheduled++)
                    if(scheduled!=table.AddIndex)
                        ConvertInstructionStatement(insns[scheduled],instructions,addresses,context);
            Arm64JumpTableRecovery.Emit(table, insns[i].Address, instructions, addresses, snapshotTaken: true);
            i = table.BranchIndex;
        }

        Cpp2IL.Core.Analysis.AnalysisProfiler.Here();
        // Add return if the function doesn't end with one already
        if (instructions.Count > 0 && instructions[^1].OpCode != OpCode.Return)
        {
            var index = instructions[^1].Index + 1;

            if (context.IsVoid)
                instructions.Add(new Instruction(index, OpCode.Return));
            else
                instructions.Add(new Instruction(index, OpCode.Return, CallingConventions.ReturnRegister(context)));
        }

        // fix branches ((BDSP 2026-12-02) the first index of each address from one map, not a scan per jump: the same index)
        Dictionary<ulong, int>? firstIndex = null;
        for (var i = 0; i < instructions.Count; i++)
        {
            var instruction = instructions[i];

            if (instruction.OpCode != OpCode.Jump && instruction.OpCode != OpCode.ConditionalJump)
                continue;

            var targetAddress = ((Immediate)instruction.Operands[0]).UnsignedValue;
            if (firstIndex == null)
            {
                firstIndex = new Dictionary<ulong, int>(addresses.Count);
                for (var k = 0; k < addresses.Count; k++) firstIndex.TryAdd(addresses[k], k);
            }
            var targetIndex = firstIndex.TryGetValue(targetAddress, out var found) ? found : -1;

            if (targetIndex == -1)
            {
                instruction.OpCode = OpCode.Invalid;
                instruction.SetOperands(new StringLiteral($"Jump target not found in method: 0x{targetAddress:X4}"));
                continue;
            }

            var targetInstruction = instructions[targetIndex];

            instruction.SetOperand(0, targetInstruction);
        }

        for (var i = 0; i < instructions.Count && i < addresses.Count; i++)
            instructions[i].NativeAddress = markers.Contains(instructions[i]) ? 0 : addresses[i];

        adrpOffsets.Clear();
        return instructions;
    }

    private void ConvertInstructionStatement(Arm64Instruction instruction, List<Instruction> instructions, List<ulong> addresses, MethodAnalysisContext context)
    {
        var address = instruction.Address;

        // An extended register operand: the low byte/halfword/word, zero- or sign-extended to the operation's width, then shifted
        // left by the immediate (0..4). UXTX/SXTX (and LSL written as an extend) leave the value as it is.
        IOperand ExtendRegister(ulong address, Arm64ExtendType extend, IOperand value, bool wide, long amount)
        {
            var t = context.AppContext.SystemTypes;
            var (narrowType, signed) = extend switch
            {
                Arm64ExtendType.UXTB => (t.SystemByteType, false), Arm64ExtendType.UXTH => (t.SystemUInt16Type, false),
                Arm64ExtendType.UXTW => (t.SystemUInt32Type, false), Arm64ExtendType.SXTB => (t.SystemSByteType, true),
                Arm64ExtendType.SXTH => (t.SystemInt16Type, true), Arm64ExtendType.SXTW => (t.SystemInt32Type, true),
                _ => ((TypeAnalysisContext?)null, false),
            };
            if (narrowType != null)
            {
                var wideType = wide ? (signed ? t.SystemInt64Type : t.SystemUInt64Type) : (signed ? t.SystemInt32Type : t.SystemUInt32Type);
                var narrow = new Register(null, "ARITH_NARROW");
                var extended = new Register(null, "ARITH_EXTEND");
                Add(address, OpCode.NumericConvert, narrow, narrowType, narrowType, value);
                Add(address, OpCode.NumericConvert, extended, wideType, narrowType, narrow);
                value = extended;
            }
            if (amount != 0)
            {
                var shifted = new Register(null, "ARITH_SHIFT");
                Add(address, OpCode.ShiftLeft, shifted, value, Imm(amount));
                value = shifted;
            }
            return value;
        }

        Instruction Add(ulong address, OpCode opCode, params List<IOperand> operands)
        {
            addresses.Add(address);
            var newInstruction = new Instruction(instructions.Count, opCode, operands);
            if(operands.Count>0 && operands[0] is Register floatingDestination
                && floatingDestination.Name==NormalizeRegister(instruction.Op0Reg))
                newInstruction.NativeFloatingPointSize=ScalarFloatingPointWidth(instruction,opCode);
            // (gap-dispatch r4) the register width of a bitwise op, for IL generation only (a W op reads the low 32 bits of each
            // operand); kept apart from NativeArithmeticSize, whose readers model add/sub/mul
            if (opCode is OpCode.And or OpCode.Or or OpCode.Xor
                && instruction.Mnemonic is Arm64Mnemonic.AND or Arm64Mnemonic.ANDS or Arm64Mnemonic.ORR or Arm64Mnemonic.EOR
                && operands.Count > 0 && operands[0] is Register logicalDestination
                && logicalDestination.Name == NormalizeRegister(instruction.Op0Reg))
                newInstruction.NativeLogicalSize = instruction.Op0Reg switch
                {
                    >= Arm64Register.X0 and <= Arm64Register.X30 => 8,
                    >= Arm64Register.W0 and <= Arm64Register.W30 => 4,
                    _ => 0,
                };
            if (opCode is OpCode.Add or OpCode.Subtract
                && instruction.Mnemonic is Arm64Mnemonic.ADD or Arm64Mnemonic.SUB or Arm64Mnemonic.ADDS or Arm64Mnemonic.SUBS
                && operands.Count > 0 && operands[0] is Register destination
                && destination.Name == NormalizeRegister(instruction.Op0Reg))
                newInstruction.NativeArithmeticSize = instruction.Op0Reg switch
                {
                    >= Arm64Register.X0 and <= Arm64Register.X30 => 8,
                    >= Arm64Register.W0 and <= Arm64Register.W30 => 4,
                    _ => 0,
                };
            instructions.Add(newInstruction);
            if(Analysis.Arm64MultiplyRecovery.Describe(instruction) is {} multiply)
            {
                if(opCode==OpCode.Multiply)
                {
                    newInstruction.NativeArithmeticSize=multiply.OutputWidth;
                    newInstruction.NativeMultiplyInputSize=multiply.InputWidth;
                    newInstruction.NativeMultiplySigned=multiply.Signed;
                }
                else if(opCode is OpCode.Add or OpCode.Subtract or OpCode.Negate
                    && operands.Count>0 && operands[0] is Register target && target.Name==NormalizeRegister(instruction.Op0Reg))
                    newInstruction.NativeArithmeticSize=multiply.OutputWidth;
            }
            return newInstruction;
        }

        void AddCallAt(ulong target)
        {
            if (context.AppContext.MethodsByAddress.TryGetValue(target, out var possibleMethods) && possibleMethods.Count > 0)
            {
                MethodAnalysisContext ctx;
                if (possibleMethods.Count == 1)
                {
                    ctx = possibleMethods[0];
                }
                else
                {
                    ctx = RepresentativeCallee(possibleMethods);
                }

                // (BDSP fork) an open generic definition registered at one of its instantiations' addresses
                // (TaskValueControl`1::.ctor(!0, !0, Action<!0>) at TaskValueControl<float>.ctor) lays its !0 parameters out
                // as integer registers: the float instance takes them in S0/S1. When the closed candidates with that argument
                // count all agree on the register layout, that is the layout of the code at this address.
                if (possibleMethods.Count > 1 && ctx.Parameters.Any(p => p.ParameterType.HasAnyGenericParameters()))
                {
                    var arity = ctx.Parameters.Count + (ctx.IsStatic ? 0 : 1);
                    var closed = possibleMethods.Where(m => m.Parameters.Count + (m.IsStatic ? 0 : 1) == arity
                        && !m.Parameters.Any(p => p.ParameterType.HasAnyGenericParameters())).ToList();
                    static string Layout(IOperand[] operands) => string.Join(",", operands.Select(o => o.ToString()));
                    if (closed.Count > 0 && closed.All(m => m.IsVoid == ctx.IsVoid && m.IsStatic == ctx.IsStatic)
                        && closed.Select(m => Layout(CallingConventions.ResolveForManaged(m)) + "|" + CallingConventions.ReturnRegister(m)).Distinct().Count() == 1)
                        ctx = closed[0];
                }

                var call = ctx.IsVoid
                    ? Add(address, OpCode.CallVoid, Imm(target))
                    : Add(address, OpCode.Call, Imm(target), CallingConventions.ReturnRegister(ctx));

                // Record the actual lifted BL/tail target before SSA and
                // metadata binding can replace the immediate call operand.
                // Do not infer this provenance later from a managed method.
                call.NativeDirectCallTarget = target;
                call.AddOperands(CallingConventions.ResolveForManaged(ctx));
            }
            else if (Cpp2IL.Core.Analysis.NativeImportRecovery.For(context.AppContext, target) is { } import)
            {
                // (BDSP fork) a C library import (CPP2IL_NATIVE_IMPORTS): the managed call its source made, with that method's own
                // return / argument registers (a double comes back in V0, not X0); fmod / fmodf as a float Modulo. No
                // NativeDirectCallTarget: the managed method is not at that address.
                if (import is { SplitFraction: true, Managed: { } truncate })
                {
                    // (gap-calls r3) modf(V0, X0): whole = Math.Truncate(V0); [X0] = whole; V0 = V0 - whole
                    var whole = new Register(null, "IMPORT_RESULT");
                    var value = CallingConventions.ResolveForManaged(truncate).ToList()[0];
                    Add(address, OpCode.Call, truncate, whole).AddOperands([value]);
                    Add(address, OpCode.Move, new MemoryOperand(new Register(null, "X0")), whole).NativeWriteSize = 8;
                    Add(address, OpCode.Subtract, CallingConventions.ReturnRegister(truncate), value, whole).NativeFloatingPointSize = 8;
                }
                else if (import.Managed is { } managed)
                {
                    var types = context.AppContext.SystemTypes;
                    var arguments = CallingConventions.ResolveForManaged(managed).ToList();
                    var returned = CallingConventions.ReturnRegister(managed);
                    if (import.Single)
                    {
                        // sinf(S0) = (float)Math.Sin((double)S0): widen each float argument, narrow the result back into S0
                        for (var n = 0; n < managed.Parameters.Count; n++)
                        {
                            var widened = new Register(null, "IMPORT_ARG" + n);
                            Add(address, OpCode.NumericConvert, widened, types.SystemDoubleType, types.SystemSingleType, arguments[n]);
                            arguments[n] = widened;
                        }
                        var result = new Register(null, "IMPORT_RESULT");
                        Add(address, OpCode.Call, managed, result).AddOperands(arguments);
                        Add(address, OpCode.NumericConvert, returned, types.SystemSingleType, types.SystemDoubleType, result);
                    }
                    else
                        Add(address, OpCode.Call, managed, returned).AddOperands(arguments);
                }
                else
                {
                    var proxy = import.ModuloProxy!;
                    var registers = CallingConventions.ResolveForManaged(proxy).ToList();
                    Add(address, OpCode.Modulo, CallingConventions.ReturnRegister(proxy), registers[0], registers[1])
                        .NativeFloatingPointSize = import.Single ? 4 : 8;
                }
            }
            else if (Cpp2IL.Core.Analysis.PInvokeStringMarshalRecovery.For(context.AppContext, target) is { } wrapper)
            {
                // (BDSP fork) the native function of a string-marshalling P/Invoke (its wrapper inlined here): a call of the
                // P/Invoke with its own registers; PInvokeStringMarshalRecovery.Run folds the inlined marshal_string / free.
                // No NativeDirectCallTarget: the managed method is not at that address.
                var pinvoke = wrapper.Method;
                var call = pinvoke.IsVoid
                    ? Add(address, OpCode.CallVoid, pinvoke)
                    : Add(address, OpCode.Call, pinvoke, CallingConventions.ReturnRegister(pinvoke));
                call.AddOperands(CallingConventions.ResolveForManaged(pinvoke));
            }
            else if (Cpp2IL.Core.Analysis.NativeInlineCopyRecovery.For(context.AppContext, target) is { } original)
            {
                // (gap-calls r3) an out-of-line `_inline` copy of a managed method (same code): a call of that method
                var call = original.IsVoid
                    ? Add(address, OpCode.CallVoid, original)
                    : Add(address, OpCode.Call, original, CallingConventions.ReturnRegister(original));
                call.AddOperands(CallingConventions.ResolveForManaged(original));
            }
            else
            {
                // Not a managed method, so we don't know its signature, preserve all argument registers
                var call = Add(address, OpCode.Call, Imm(target), new Register(null, "X0"));
                call.NativeDirectCallTarget = target;
                call.AddOperands(CallingConventions.ResolveForUnmanaged(context.AppContext, target));
                call.MarkArm64DirectArgumentSnapshot();
            }
        }

        void AddReturn()
        {
            if (context.IsVoid)
                Add(address, OpCode.Return);
            else if (SmallStructUpperHalf() || FramePairLoaded())
                Add(address, OpCode.Return, CallingConventions.ReturnRegister(context), new Register(null, "X1"));
            else
                Add(address, OpCode.Return, CallingConventions.ReturnRegister(context));
        }

        // (BDSP 2026-12-02) a struct of 9..16 bytes returned in X0/X1 that this code builds from constants (the last writes of X0
        // and X1 before the return, in straight-line code, are immediate moves - `mov x0, #0x80; movk x0, #0x8, lsl #32;
        // mov x1, xzr`): X1 holds its upper bytes (Arm64SmallStructReturn). A struct loaded from memory (ldp x0, x1, [..]) or a
        // call's result keeps its own recovery.
        bool SmallStructUpperHalf()
        {
            if (Arm64SmallStructReturn.Leaves(context) == null || Arm64SmallStructReturn.Size(context) <= 8) return false;
            bool? x0 = null, x1 = null;
            for (var k = instructions.Count - 1; k >= 0 && (x0 == null || x1 == null); k--)
            {
                var previous = instructions[k];
                if (previous.OpCode is OpCode.Jump or OpCode.ConditionalJump or OpCode.IndirectJump or OpCode.Return or OpCode.Call
                        or OpCode.CallVoid or OpCode.IndirectCall)
                    return false;
                if (previous.Operands.Count == 0 || previous.Operands[0] is not Register { Name: var written and ("X0" or "X1") }) continue;
                // immediates, and movk-style combinations of the register with immediates
                var constant = previous.OpCode is OpCode.Move or OpCode.Or or OpCode.And or OpCode.ShiftLeft
                               && previous.Operands.Skip(1).All(o => o is Immediate || o is Register { Name: var r } && r == written);
                if (written == "X0") x0 ??= constant; else x1 ??= constant;
                if (written == "X0" && !constant || written == "X1" && !constant) return false;
            }
            return x0 == true && x1 == true;
        }

        // (gap-verify r3) a 9..16-byte struct the code built in a frame slot and returns as `ldp x0, x1, [sp, #k]` (the last writes
        // of X0 and X1, from frame offsets k and k + 8, 8 bytes each, in straight-line code): X1 carries the upper half. The frame
        // struct was split into its field slots, so the plain return kept only the head field (TopMenuWork.Create returned its
        // items array - "returns O from a V method")
        bool FramePairLoaded()
        {
            // only for a struct with a whole-register reference field: an all-integer struct loaded from its frame copy keeps its
            // own recovery (the frame slot is the typed struct: WwiseObjectReference.get_Guid's Guid, GetStatueRect's RectInt)
            if (Arm64SmallStructReturn.Leaves(context) != null || Arm64SmallStructReturn.Leaves(context, true) == null
                || Arm64SmallStructReturn.Size(context) <= 8) return false;
            int? x0 = null, x1 = null;
            for (var k = instructions.Count - 1; k >= 0 && (x0 == null || x1 == null); k--)
            {
                var previous = instructions[k];
                if (previous.OpCode is OpCode.Jump or OpCode.ConditionalJump or OpCode.IndirectJump or OpCode.Return or OpCode.Call
                        or OpCode.CallVoid or OpCode.IndirectCall)
                    return false;
                if (previous.Operands.Count == 0 || previous.Operands[0] is not Register { Name: var written and ("X0" or "X1") }) continue;
                if (previous is not { OpCode: OpCode.Move, NativeReadSize: 8, Operands: [_, StackOffset { Offset: var from }] }) return false;
                if (written == "X0") x0 ??= from; else x1 ??= from;
            }
            return x0 != null && x1 == x0 + 8;
        }

        // (BDSP fork) a pre-indexed access through an ordinary base - `str x19, [x0, #0x18]!` before a write barrier - is lifted
        // as the access at [base + offset] FIRST, then base += offset: the same address and the same final base, but the access
        // keeps its field-shaped [typed base + offset] operand, which field resolution recognises (the split Add + [base] form
        // left every barriered reference store - statics and instance fields - an unresolved raw memory store). Not for the stack
        // pointer (ShiftStack bookkeeping) nor when a transfer register is the base itself (architecturally unpredictable).
        bool PreIndexAfterAccess() => instruction.MemIndexMode == Arm64MemoryIndexMode.PreIndex
            && instruction.MemBase != Arm64Register.INVALID && !IsReg31(instruction.MemBase)
            && NormalizeRegister(instruction.Op0Reg) != NormalizeRegister(instruction.MemBase)
            && (instruction.Op1Kind != Arm64OperandKind.Register || NormalizeRegister(instruction.Op1Reg) != NormalizeRegister(instruction.MemBase));

        // for pre/post indexed accesses, apply the base register update on the correct side of the access
        void EmitWriteback(bool beforeAccess)
        {
            var isPre = instruction.MemIndexMode == Arm64MemoryIndexMode.PreIndex && !PreIndexAfterAccess();
            var isPost = instruction.MemIndexMode == Arm64MemoryIndexMode.PostIndex
                         || instruction.MemIndexMode == Arm64MemoryIndexMode.PreIndex && PreIndexAfterAccess();

            if (!(beforeAccess ? isPre : isPost))
                return;

            if (IsReg31(instruction.MemBase))
                Add(address, OpCode.ShiftStack, Imm(instruction.MemOffset));
            else
                // The memory data may be W/S/byte-sized, but writeback updates
                // the X address register. Its width is not the STR/LDR Op0 width.
                Add(address, OpCode.Add, Reg(instruction.MemBase), Reg(instruction.MemBase), Imm(instruction.MemOffset))
                    .NativeArithmeticSize = instruction.MemBase is >= Arm64Register.X0 and <= Arm64Register.X30 ? 8 : 0;
        }

        // the memory operand for the current instruction's access, offset by extraOffset (for the second reg of a pair)
        IOperand MemOperand(long extraOffset = 0)
        {
            var baseReg = instruction.MemBase;
            // writeback modes apply the offset to the base register itself, the access is at [base]
            var offset = (instruction.MemIndexMode == Arm64MemoryIndexMode.Offset || PreIndexAfterAccess() ? instruction.MemOffset : 0) + extraOffset;

            if (baseReg == Arm64Register.INVALID)
                return new MemoryOperand(addend: offset);

            if (IsReg31(baseReg))
                return new StackOffset((int)offset);

            // an alloca'd int buffer modelled as int[] (FindAllocaArrays): its elements start at the array's element offset
            if (allocaAccess!.Contains(instruction.Address))
                offset += 0x20;

            if (instruction.MemAddendReg != Arm64Register.INVALID)
                return new MemoryOperand(Reg(baseReg), Reg(instruction.MemAddendReg), offset, 1 << instruction.MemExtendOrShiftAmount);

            // a load through a register holding an ADRP page address is really an absolute load
            if (adrpOffsets!.TryGetValue(NormalizeRegister(baseReg), out var page))
                return new MemoryOperand(addend: (long)page + offset);

            return new MemoryOperand(Reg(baseReg), addend: offset);
        }

        var flagN = new Register(null, "N");
        var flagZ = new Register(null, "Z");
        var flagC = new Register(null, "C");
        var flagV = new Register(null, "V");

        // models op0 - op1, which CMP and friends are defined in terms of
        void EmitCompareFlags(IOperand op0, IOperand op1)
        {
            var temp1 = new Register(null, "TEMP1");
            var temp2 = new Register(null, "TEMP2");
            var temp3 = new Register(null, "TEMP3");
            var temp4 = new Register(null, "TEMP4");

            var borrow = Add(address, OpCode.CheckLess, flagC, op0, op1);
            // CMP/SUB carry means no unsigned borrow. CMN/conditional compare
            // need their own carry/flag proofs; don't silently reinterpret them.
            // (gap-verify r7) CCMP is exactly CMP when its condition holds (the other arm sets the flags from the nzcv immediate):
            // its carry is the same unsigned no-borrow - as a signed compare, `ccmp w8, #3, #0, eq; b.lo` (EncountTools
            // .OnPostBattle's `(competitor - 2) < 3u`) took every wild/trainer competitor as in range
            borrow.UnsignedComparison = instruction.Mnemonic is Arm64Mnemonic.CMP or Arm64Mnemonic.SUB or Arm64Mnemonic.SUBS or Arm64Mnemonic.CCMP;
            Add(address, OpCode.Not, flagC, flagC);
            // This subtraction computes the flags rather than the architectural
            // destination. Preserve its decoded W/X width too: a TEMP register
            // must not erase the width used to prove an unsigned bounds test.
            var flagDifference = Add(address, OpCode.Subtract, temp1, op0, op1);
            if (instruction.Mnemonic is Arm64Mnemonic.CMP or Arm64Mnemonic.SUB or Arm64Mnemonic.SUBS or Arm64Mnemonic.CCMP)
                flagDifference.NativeArithmeticSize = instruction.Op0Reg switch
                {
                    >= Arm64Register.W0 and <= Arm64Register.W31 => 4,
                    >= Arm64Register.X0 and <= Arm64Register.X31 => 8,
                    _ => 0,
                };
            borrow.NativeComparisonSize=flagDifference.NativeArithmeticSize;
            Add(address, OpCode.CheckLess, flagN, temp1, Imm(0)).NativeComparisonSize=flagDifference.NativeArithmeticSize;
            Add(address, OpCode.CheckEqual, flagZ, temp1, Imm(0)).NativeComparisonSize=flagDifference.NativeArithmeticSize;
            // (gap-eh r4) the overflow flag's bitwise terms at the compare's width (a W compare of an int and a 64-bit counter
            // xors their low 32 bits: verify "arithmetic on I4 and I8" in Net.Client.IsNotifiedServerParam)
            Add(address, OpCode.Xor, temp2, op0, op1).NativeLogicalSize = flagDifference.NativeArithmeticSize;
            Add(address, OpCode.Xor, temp3, op0, temp1).NativeLogicalSize = flagDifference.NativeArithmeticSize;
            Add(address, OpCode.And, temp4, temp2, temp3).NativeLogicalSize = flagDifference.NativeArithmeticSize;
            Add(address, OpCode.CheckLess, flagV, temp4, Imm(0)).NativeComparisonSize=flagDifference.NativeArithmeticSize;
        }

        TypeAnalysisContext? ScalarFloat(Arm64Register register) => register switch
        {
            >= Arm64Register.S0 and <= Arm64Register.S31 => context.AppContext.SystemTypes.SystemSingleType,
            >= Arm64Register.D0 and <= Arm64Register.D31 => context.AppContext.SystemTypes.SystemDoubleType,
            _ => null
        };

        // System.Math.<name>(double) exactly - no overload needing an implicit conversion
        MethodAnalysisContext? MathMethod(string name)
        {
            var types = context.AppContext.SystemTypes;
            return MathMethods.GetValue(context.AppContext, _ => new()).GetOrAdd(name, key =>
                types.SystemDoubleType.DeclaringAssembly.GetTypeByFullName("System.Math")?.Methods.FirstOrDefault(m =>
                    m.IsStatic && m.Name == key && m.Parameters.Count == 1
                    && ReferenceEquals(m.Parameters[0].ParameterType, types.SystemDoubleType)
                    && ReferenceEquals(m.ReturnType, types.SystemDoubleType)));
        }

        // (gap-calls r8) System.Math.<name>(T, T) returning T exactly (T = Single or Double)
        MethodAnalysisContext? MathBinary(string name, TypeAnalysisContext type)
        {
            var types = context.AppContext.SystemTypes;
            return MathMethods.GetValue(context.AppContext, _ => new()).GetOrAdd(name + "/2/" + type.FullName, _ =>
                types.SystemDoubleType.DeclaringAssembly.GetTypeByFullName("System.Math")?.Methods.FirstOrDefault(m =>
                    m.IsStatic && m.Name == name && m.Parameters.Count == 2
                    && ReferenceEquals(m.Parameters[0].ParameterType, type) && ReferenceEquals(m.Parameters[1].ParameterType, type)
                    && ReferenceEquals(m.ReturnType, type)));
        }

        (TypeAnalysisContext Target, TypeAnalysisContext Source, MethodAnalysisContext Math)? RoundedConversion(Arm64Instruction i)
        {
            var types = context.AppContext.SystemTypes;
            var unsigned = i.Mnemonic is Arm64Mnemonic.FCVTMU or Arm64Mnemonic.FCVTPU or Arm64Mnemonic.FCVTNU;
            TypeAnalysisContext? target = i.Op0Reg switch
            {
                >= Arm64Register.W0 and <= Arm64Register.W30 => unsigned ? types.SystemUInt32Type : types.SystemInt32Type,
                >= Arm64Register.X0 and <= Arm64Register.X30 => unsigned ? types.SystemUInt64Type : types.SystemInt64Type,
                _ => null
            };
            var source = ScalarFloat(i.Op1Reg);
            var math = MathMethod(i.Mnemonic is Arm64Mnemonic.FCVTMS or Arm64Mnemonic.FCVTMU ? "Floor"
                : i.Mnemonic is Arm64Mnemonic.FCVTPS or Arm64Mnemonic.FCVTPU ? "Ceiling" : "Round");
            return target == null || source == null || math == null ? null : (target, source, math);
        }

        void EmitResultFlags(IOperand result)
        {
            Add(address, OpCode.CheckLess, flagN, result, Imm(0));
            Add(address, OpCode.CheckEqual, flagZ, result, Imm(0));
            Add(address, OpCode.Move, flagC, Imm(0));
            Add(address, OpCode.Move, flagV, Imm(0));
        }

        // emits any instructions needed to evaluate the condition, returning an operand that is nonzero when it holds
        IOperand EmitCondition(Arm64ConditionCode condition)
        {
            var temp = new Register(null, "TEMPCOND");
            var temp2 = new Register(null, "TEMPCOND2");

            switch (condition)
            {
                case Arm64ConditionCode.EQ:
                    return flagZ;
                case Arm64ConditionCode.NE:
                    Add(address, OpCode.Not, temp, flagZ);
                    return temp;
                case Arm64ConditionCode.GE:
                    Add(address, OpCode.CheckEqual, temp, flagN, flagV);
                    return temp;
                case Arm64ConditionCode.LT:
                    Add(address, OpCode.CheckEqual, temp, flagN, flagV);
                    Add(address, OpCode.Not, temp, temp);
                    return temp;
                case Arm64ConditionCode.GT:
                    Add(address, OpCode.CheckEqual, temp, flagN, flagV);
                    Add(address, OpCode.Not, temp2, flagZ);
                    Add(address, OpCode.And, temp, temp, temp2);
                    return temp;
                case Arm64ConditionCode.LE:
                    Add(address, OpCode.CheckEqual, temp, flagN, flagV);
                    Add(address, OpCode.Not, temp, temp);
                    Add(address, OpCode.Or, temp, temp, flagZ);
                    return temp;
                case Arm64ConditionCode.CS: // unsigned >=
                    return flagC;
                case Arm64ConditionCode.CC: // unsigned <
                    Add(address, OpCode.Not, temp, flagC);
                    return temp;
                case Arm64ConditionCode.HI: // unsigned >
                    Add(address, OpCode.Not, temp, flagZ);
                    Add(address, OpCode.And, temp, flagC, temp);
                    return temp;
                case Arm64ConditionCode.LS: // unsigned <=
                    Add(address, OpCode.Not, temp, flagC);
                    Add(address, OpCode.Or, temp, temp, flagZ);
                    return temp;
                case Arm64ConditionCode.MI:
                    return flagN;
                case Arm64ConditionCode.PL:
                    Add(address, OpCode.Not, temp, flagN);
                    return temp;
                case Arm64ConditionCode.VS:
                    return flagV;
                case Arm64ConditionCode.VC:
                    Add(address, OpCode.Not, temp, flagV);
                    return temp;
                default: // AL/NV are both unconditional
                    return Imm(1);
            }
        }

        // dest = cond ? <emitTrueValue into dest> : <emitFalseValue into dest>
        void EmitConditionalAssign(Arm64ConditionCode condition, Action emitTrueValue, Action<ulong> emitFalseValue)
        {
            var inverse = new Register(null, "TEMPCSEL");
            Add(address, OpCode.Not, inverse, EmitCondition(condition));
            Add(address, OpCode.ConditionalJump, Imm(address + 1), inverse);
            emitTrueValue();
            Add(address, OpCode.Jump, Imm(address + 2));
            emitFalseValue(address + 1);
            Add(address + 2, OpCode.Nop);
        }

        // the alloca'd buffer's sp move (mov sp, xA): the buffer is a managed array now (FindAllocaArrays)
        if (allocaSpSet!.Contains(address))
        {
            Add(address, OpCode.Nop);
            return;
        }

        switch (instruction.Mnemonic)
        {
            case Arm64Mnemonic.MOV:
            case Arm64Mnemonic.MOVZ:
            case Arm64Mnemonic.FMOV:
                if (instruction.Op0Kind == Arm64OperandKind.Register && IsReg31(instruction.Op0Reg))
                {
                    Add(address, OpCode.Nop);
                    break;
                }
                var copied = Add(address, OpCode.Move, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1));
                if (instruction.Mnemonic == Arm64Mnemonic.FMOV && instruction.Op1Kind == Arm64OperandKind.Register)
                {
                    if (instruction.Op0Reg is >= Arm64Register.S0 and <= Arm64Register.S31 && instruction.Op1Reg is >= Arm64Register.W0 and <= Arm64Register.W31)
                        copied.NativeBitCast = 4;
                    else if (instruction.Op0Reg is >= Arm64Register.D0 and <= Arm64Register.D31 && instruction.Op1Reg is >= Arm64Register.X0 and <= Arm64Register.X31)
                        copied.NativeBitCast = 8;
                    // (gap-rejects r9) the other way: fmov w, s / fmov x, d put a float's BITS in an integer register
                    else if (instruction.Op0Reg is >= Arm64Register.W0 and <= Arm64Register.W31 && instruction.Op1Reg is >= Arm64Register.S0 and <= Arm64Register.S31)
                        copied.NativeBitCast = -4;
                    else if (instruction.Op0Reg is >= Arm64Register.X0 and <= Arm64Register.X31 && instruction.Op1Reg is >= Arm64Register.D0 and <= Arm64Register.D31)
                        copied.NativeBitCast = -8;
                }
                if (instruction.Mnemonic is Arm64Mnemonic.MOV or Arm64Mnemonic.MOVZ
                    && copied.Operands[1] is Immediate { Value: 0 }
                    && (instruction.Op0Reg is >= Arm64Register.X0 and <= Arm64Register.X30
                        or >= Arm64Register.W0 and <= Arm64Register.W30))
                    // W-register writes zero-extend into the corresponding X
                    // register. A MOV of zero proves all eight bytes, not just
                    // the four-byte arithmetic width of Wn.
                    copied.NativeZeroSize = 8;
                if (instruction.Mnemonic == Arm64Mnemonic.MOV
                    && instruction.Op0Reg is >= Arm64Register.X0 and <= Arm64Register.X30
                    && instruction.Op1Reg is >= Arm64Register.X0 and <= Arm64Register.X30)
                    copied.NativeRegisterCopySize = 8;
                break;
            case Arm64Mnemonic.SXTB:
            case Arm64Mnemonic.SXTH:
            case Arm64Mnemonic.SXTW:
            case Arm64Mnemonic.UXTB:
            case Arm64Mnemonic.UXTH:
                if(Cpp2IL.Core.Analysis.Arm64IntegerExtendRecovery.Lower(instruction,context.AppContext.SystemTypes) is {} integerExtensions)
                    foreach(var lowered in integerExtensions)
                        Add(address,lowered.OpCode,lowered.Operands.ToList()).NativeIntegerSourceView=lowered.NativeIntegerSourceView;
                else Add(address,OpCode.Invalid,new StringLiteral("Unsupported integer extension: "+instruction));
                break;
            // (BDSP fork) conversions and roundings with a rounding mode CIL has no opcode for: through System.Math over doubles.
            // float -> double is exact, Floor/Ceiling/Truncate/Round(ties-to-even)/Sqrt of the double then give the same value
            // the native single-precision instruction does (an integral float is exact in double; sqrt is correctly rounded
            // and double carries more than twice float's precision). FCVTA*/FRINTA (ties away) and others stay gaps.
            case Arm64Mnemonic.FCVTMS or Arm64Mnemonic.FCVTMU or Arm64Mnemonic.FCVTPS or Arm64Mnemonic.FCVTPU
                or Arm64Mnemonic.FCVTNS or Arm64Mnemonic.FCVTNU
                when instruction.Op0Kind == Arm64OperandKind.Register && instruction.Op1Kind == Arm64OperandKind.Register
                     && instruction.Op2Kind == default && !IsReg31(instruction.Op0Reg)
                     && RoundedConversion(instruction) is { } rounded:
                {
                    var input = ConvertOperand(instruction, 1);
                    if (ReferenceEquals(rounded.Source, context.AppContext.SystemTypes.SystemSingleType))
                    {
                        var widened = new Register(null, "ROUND_IN");
                        Add(address, OpCode.NumericConvert, widened, context.AppContext.SystemTypes.SystemDoubleType, rounded.Source, input);
                        input = widened;
                    }
                    var result = new Register(null, "ROUND_OUT");
                    Add(address, OpCode.Call, rounded.Math, result, input).NativeInlineOperation = true;
                    Add(address, OpCode.NumericConvert, ConvertOperand(instruction, 0), rounded.Target,
                        context.AppContext.SystemTypes.SystemDoubleType, result);
                    break;
                }
            case Arm64Mnemonic.FRINTM or Arm64Mnemonic.FRINTP or Arm64Mnemonic.FRINTN or Arm64Mnemonic.FRINTZ or Arm64Mnemonic.FSQRT
                when instruction.Op0Kind == Arm64OperandKind.Register && instruction.Op1Kind == Arm64OperandKind.Register
                     && instruction.Op2Kind == default && ScalarFloat(instruction.Op0Reg) is { } floatType
                     && ReferenceEquals(ScalarFloat(instruction.Op1Reg), floatType)
                     && MathMethod(instruction.Mnemonic switch
                     {
                         Arm64Mnemonic.FRINTM => "Floor", Arm64Mnemonic.FRINTP => "Ceiling", Arm64Mnemonic.FRINTN => "Round",
                         Arm64Mnemonic.FRINTZ => "Truncate", _ => "Sqrt",
                     }) is { } math:
                {
                    var types = context.AppContext.SystemTypes;
                    var input = ConvertOperand(instruction, 1);
                    var single = ReferenceEquals(floatType, types.SystemSingleType);
                    if (single)
                    {
                        var widened = new Register(null, "ROUND_IN");
                        Add(address, OpCode.NumericConvert, widened, types.SystemDoubleType, types.SystemSingleType, input);
                        input = widened;
                    }
                    if (single)
                    {
                        var result = new Register(null, "ROUND_OUT");
                        Add(address, OpCode.Call, math, result, input).NativeInlineOperation = true;
                        Add(address, OpCode.NumericConvert, ConvertOperand(instruction, 0), types.SystemSingleType, types.SystemDoubleType, result);
                    }
                    else
                        Add(address, OpCode.Call, math, ConvertOperand(instruction, 0), input).NativeInlineOperation = true;
                    break;
                }
            // (gap-calls r8) scalar FMIN/FMAX = System.Math.Min/Max(T, T): both propagate NaN and order -0 below +0 (IEEE
            // 754-2019 minimum/maximum, what the runtime's Math.Min/Max(float/double) return); FMINNM/FMAXNM (number wins over
            // NaN) and vector forms stay gaps
            case Arm64Mnemonic.FMIN or Arm64Mnemonic.FMAX
                when instruction.Op0Kind == Arm64OperandKind.Register && instruction.Op1Kind == Arm64OperandKind.Register
                     && instruction.Op2Kind == Arm64OperandKind.Register && instruction.Op3Kind == default
                     && ScalarFloat(instruction.Op0Reg) is { } minMaxType
                     && ReferenceEquals(ScalarFloat(instruction.Op1Reg), minMaxType)
                     && ReferenceEquals(ScalarFloat(instruction.Op2Reg), minMaxType)
                     && MathBinary(instruction.Mnemonic == Arm64Mnemonic.FMIN ? "Min" : "Max", minMaxType) is { } minMax:
                Add(address, OpCode.Call, minMax, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1), ConvertOperand(instruction, 2)).NativeInlineOperation = true;
                break;
            // A numeric conversion is not a copy and must survive propagation.
            case Arm64Mnemonic.FCVT:
            case Arm64Mnemonic.FCVTZS:
            case Arm64Mnemonic.FCVTZU:
            case Arm64Mnemonic.FCVTMS:
            case Arm64Mnemonic.FCVTMU:
            case Arm64Mnemonic.FCVTNS:
            case Arm64Mnemonic.FCVTNU:
            case Arm64Mnemonic.FCVTPS:
            case Arm64Mnemonic.FCVTPU:
            case Arm64Mnemonic.FCVTAS:
            case Arm64Mnemonic.FCVTAU:
            case Arm64Mnemonic.SCVTF:
            case Arm64Mnemonic.UCVTF:
                if (instruction.Op0Kind == Arm64OperandKind.Register && IsReg31(instruction.Op0Reg))
                {
                    Add(address, OpCode.Nop);
                    break;
                }
                if (instruction.Op0Kind == Arm64OperandKind.Register && instruction.Op1Kind == Arm64OperandKind.Register
                    && instruction.Op2Kind == default
                    && Cpp2IL.Core.Analysis.NativeNumericConversion.Contract(context.AppContext.SystemTypes,
                        instruction.Mnemonic, instruction.Op0Reg, instruction.Op1Reg) is { } conversion)
                    Add(address, OpCode.NumericConvert, ConvertOperand(instruction, 0), conversion.Target,
                        conversion.Source, ConvertOperand(instruction, 1));
                else
                    Add(address, OpCode.Invalid, new StringLiteral("Unsupported numeric conversion: " + instruction));
                break;
            case Arm64Mnemonic.MOVI:
            case Arm64Mnemonic.MVNI when instruction.Op1Kind == Arm64OperandKind.Immediate:
                {
                    var value = instruction.Mnemonic == Arm64Mnemonic.MVNI ? ~instruction.Op1Imm : instruction.Op1Imm;
                    var move=Add(address, OpCode.Move, ConvertOperand(instruction, 0), Imm(value));
                    if(instruction.Mnemonic==Arm64Mnemonic.MOVI && value==0)
                        move.NativeZeroSize=StoreWidth(Arm64Mnemonic.STR,instruction.Op0Reg);
                    break;
                }
            case Arm64Mnemonic.MOVK:
                {
                    var binary = context.AppContext.Binary;
                    var bytes = binary.GetRawBinaryContent().Slice(checked((int)binary.MapVirtualAddressToRaw(address)), 4);
                    var encoding = (uint)(bytes[0] | bytes[1] << 8 | bytes[2] << 16 | bytes[3] << 24);
                    if (MoveKeepContract(encoding) is not { } contract
                        || contract.Destination != instruction.Op0Reg || contract.Inserted != unchecked((ulong)instruction.Op1Imm))
                        throw new DecompilerException("MOVK original encoding disagrees with decoded operands");
                    if (IsReg31(contract.Destination))
                    {
                        Add(address, OpCode.Nop);
                        break;
                    }
                    var destination = ConvertOperand(instruction, 0);
                    Add(address, OpCode.And, destination, destination, Imm(contract.KeepMask)).NativeArithmeticSize = contract.Width;
                    Add(address, OpCode.Or, destination, destination, Imm(contract.Inserted)).NativeArithmeticSize = contract.Width;
                    break;
                }
            case Arm64Mnemonic.MOVN:
                {
                    var temp = new Register(null, "TEMP");
                    Add(address, OpCode.Move, temp, ConvertOperand(instruction, 1));
                    Add(address, OpCode.Not, temp, temp);
                    Add(address, OpCode.Move, ConvertOperand(instruction, 0), temp);
                    break;
                }
            case Arm64Mnemonic.MVN:
                {
                    // (gap-verify F3) bitwise: mvn of a cset 0/1 is -1/-2 (UnionWork.GetLangId: cset w8, hi; mvn w8, w8; add w8, w8, w0)
                    var complement = Add(address, OpCode.Not, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1));
                    complement.NativeBitwiseNot = true;
                    complement.NativeLogicalSize = instruction.Op0Reg switch
                    {
                        >= Arm64Register.X0 and <= Arm64Register.X30 => 8,
                        >= Arm64Register.W0 and <= Arm64Register.W30 => 4,
                        _ => 0,
                    };
                    break;
                }
            case Arm64Mnemonic.ADR:
                Add(address, OpCode.Move, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1));
                break;
            case Arm64Mnemonic.ADRP:
                {
                    var target = (long)(address & ~0xFFFUL) + instruction.Op1Imm;
                    Add(address, OpCode.Move, ConvertOperand(instruction, 0), Imm(target));
                    adrpOffsets![NormalizeRegister(instruction.Op0Reg)] = (ulong)target;
                    break;
                }
            case Arm64Mnemonic.LDR:
            case Arm64Mnemonic.LDRB:
            case Arm64Mnemonic.LDRH:
            case Arm64Mnemonic.LDRSB:
            case Arm64Mnemonic.LDRSH:
            case Arm64Mnemonic.LDRSW:
            case Arm64Mnemonic.LDUR:
            case Arm64Mnemonic.LDURB:
            case Arm64Mnemonic.LDURH:
            case Arm64Mnemonic.LDURSB:
            case Arm64Mnemonic.LDURSH:
            case Arm64Mnemonic.LDURSW:
                {
                    EmitWriteback(beforeAccess: true);

                    // ldr with a pc-relative literal is an absolute load
                    var source = instruction.Op1Kind == Arm64OperandKind.ImmediatePcRelative
                        ? new MemoryOperand(addend: (long)address + instruction.Op1Imm)
                        : MemOperand();

                    if (instruction.Op0Kind == Arm64OperandKind.Register && IsReg31(instruction.Op0Reg))
                        Add(address, OpCode.Nop); // load to xzr = prefetch, discard
                    else
                        Add(address, OpCode.Move, ConvertOperand(instruction, 0), source).NativeReadSize=ReadWidth(instruction.Mnemonic,instruction.Op0Reg);

                    EmitWriteback(beforeAccess: false);
                    break;
                }
            case Arm64Mnemonic.STR:
            case Arm64Mnemonic.STRB:
            case Arm64Mnemonic.STRH:
            case Arm64Mnemonic.STUR:
            case Arm64Mnemonic.STURB:
            case Arm64Mnemonic.STURH:
                EmitWriteback(beforeAccess: true);
                Add(address, OpCode.Move, MemOperand(), ConvertOperand(instruction, 0)).NativeWriteSize=StoreWidth(instruction.Mnemonic,instruction.Op0Reg);
                EmitWriteback(beforeAccess: false);
                break;
            case Arm64Mnemonic.LDP:
            case Arm64Mnemonic.LDPSW:
            case Arm64Mnemonic.STP:
                {
                    var pairSize = instruction.Mnemonic == Arm64Mnemonic.LDPSW ? 4 : instruction.Op0Reg switch
                    {
                        >= Arm64Register.V0 and <= Arm64Register.V31 => 16,
                        >= Arm64Register.D0 and <= Arm64Register.D31 => 8,
                        >= Arm64Register.S0 and <= Arm64Register.S31 => 4,
                        >= Arm64Register.W0 and <= Arm64Register.W31 => 4,
                        _ => 8
                    };

                    EmitWriteback(beforeAccess: true);

                    if (instruction.Mnemonic == Arm64Mnemonic.STP)
                    {
                        Add(address, OpCode.Move, MemOperand(), ConvertOperand(instruction, 0)).NativeWriteSize=pairSize;
                        Add(address, OpCode.Move, MemOperand(pairSize), ConvertOperand(instruction, 1)).NativeWriteSize=pairSize;
                    }
                    // (gap-memory r22) `ldp x8, x20, [x8, #0x18]`: the first destination IS the base, and both loads use the base's old
                    // value - read the second register first (Section_WazaExec_Effect.Execute read pWazaParam through pActionDesc)
                    else if (!IsReg31(instruction.MemBase) && NormalizeRegister(instruction.Op0Reg) == NormalizeRegister(instruction.MemBase))
                    {
                        Add(address, OpCode.Move, ConvertOperand(instruction, 1), MemOperand(pairSize)).NativeReadSize=pairSize;
                        Add(address, OpCode.Move, ConvertOperand(instruction, 0), MemOperand()).NativeReadSize=pairSize;
                    }
                    else
                    {
                        Add(address, OpCode.Move, ConvertOperand(instruction, 0), MemOperand()).NativeReadSize=pairSize;
                        Add(address, OpCode.Move, ConvertOperand(instruction, 1), MemOperand(pairSize)).NativeReadSize=pairSize;
                    }

                    EmitWriteback(beforeAccess: false);
                    break;
                }
            case Arm64Mnemonic.ADD:
            case Arm64Mnemonic.SUB:
            case Arm64Mnemonic.ADDS:
            case Arm64Mnemonic.SUBS:
                {
                    if(instruction.Mnemonic==Arm64Mnemonic.ADDS)
                    {
                        if(Analysis.Arm64ScalarTestFlags.Lower(instruction,context.AppContext.SystemTypes) is {} nativeAdditionFlags)
                            foreach(var operation in nativeAdditionFlags)
                            {
                                var lifted=Add(address,operation.OpCode,operation.Operands.ToList());
                                lifted.NativeArithmeticSize=operation.NativeArithmeticSize;
                                lifted.NativeComparisonSize=operation.NativeComparisonSize;
                                lifted.NativeIntegerSourceView=operation.NativeIntegerSourceView;
                                lifted.UnsignedComparison=operation.UnsignedComparison;
                            }
                        else Add(address,OpCode.Invalid,new StringLiteral("Unsupported ADDS flags: "+instruction));
                        break;
                    }
                    var isSubtract = instruction.Mnemonic is Arm64Mnemonic.SUB or Arm64Mnemonic.SUBS;
                    var setsFlags = instruction.Mnemonic is Arm64Mnemonic.ADDS or Arm64Mnemonic.SUBS;

                    // (BDSP 2026-12-02) sp restored from the frame pointer (sub sp, x29, #k: an epilogue after an alloca moved sp):
                    // back to the depth x29 - k names, relative to the prologue's (FindAllocaArrays' prologue scan)
                    if (IsReg31(instruction.Op0Reg) && instruction.Op1Reg == Arm64Register.X29 && instruction.Op2Kind == Arm64OperandKind.Immediate
                        && !setsFlags && frameDepth is { } fp)
                    {
                        var target = fp.AtFramePointer + fp.FrameOffset + (isSubtract ? -instruction.Op2Imm : instruction.Op2Imm);
                        Add(address, OpCode.ShiftStack, Imm(target - fp.AfterPrologue));
                        break;
                    }

                    // stack pointer adjustment
                    if (IsReg31(instruction.Op0Reg) && IsReg31(instruction.Op1Reg) && instruction.Op2Kind == Arm64OperandKind.Immediate && !setsFlags)
                    {
                        Add(address, OpCode.ShiftStack, Imm(isSubtract ? -instruction.Op2Imm : instruction.Op2Imm));
                        break;
                    }

                    // an alloca'd int buffer (FindAllocaArrays): a new int[N]
                    if (isSubtract && allocaAt!.Contains(address))
                    {
                        Add(address, OpCode.NewArr, ConvertOperand(instruction, 0), context.AppContext.SystemTypes.SystemInt32Type.MakeSzArrayType(),
                            Imm(allocaArrays![NormalizeRegister(instruction.Op0Reg)]));
                        break;
                    }

                    // in the immediate forms register 31 is sp, so this takes the address of a stack slot
                    if (IsReg31(instruction.Op1Reg) && instruction.Op2Kind == Arm64OperandKind.Immediate && !IsReg31(instruction.Op0Reg))
                    {
                        var slot = new StackOffset((int)(isSubtract ? -instruction.Op2Imm : instruction.Op2Imm));
                        var addressed = Add(address, OpCode.Move, ConvertOperand(instruction, 0), new AddressOf(slot));
                        if (instruction.Op0Reg is >= Arm64Register.X0 and <= Arm64Register.X30)
                            addressed.NativeRegisterCopySize = 8;
                        break;
                    }

                    var src1 = ConvertOperand(instruction, 1);
                    var src2 = ConvertOperand(instruction, 2);
                    if (Analysis.Arm64ShiftedArithmeticRecovery.LowerRight(instruction, context.AppContext.SystemTypes) is {} shiftedArithmetic)
                    {
                        foreach (var operation in shiftedArithmetic.Operations)
                        {
                            var lifted = Add(address, operation.OpCode, operation.Operands.ToList());
                            lifted.NativeArithmeticSize = operation.NativeArithmeticSize;
                            lifted.NativeIntegerSourceView = operation.NativeIntegerSourceView;
                        }
                        src2 = shiftedArithmetic.Operand;
                    }
                    else if (instruction.Op2Kind == Arm64OperandKind.Register
                        && instruction.FinalOpExtendType is Arm64ExtendType.UXTW or Arm64ExtendType.SXTW
                        && instruction.Op0Reg is >= Arm64Register.X0 and <= Arm64Register.X30)
                    {
                        var signed = instruction.FinalOpExtendType == Arm64ExtendType.SXTW;
                        var types = context.AppContext.SystemTypes;
                        var narrowType = signed ? types.SystemInt32Type : types.SystemUInt32Type;
                        var wideType = signed ? types.SystemInt64Type : types.SystemUInt64Type;
                        var narrow = new Register(null, "ARITH_NARROW");
                        var extended = new Register(null, "ARITH_EXTEND");
                        // W operands denote the low 32 bits even if the shared
                        // physical-register local still carries a 64-bit value.
                        Add(address, OpCode.NumericConvert, narrow, narrowType, narrowType, src2);
                        Add(address, OpCode.NumericConvert, extended, wideType, narrowType, narrow);
                        src2 = extended;
                        if (instruction.Op3Kind == Arm64OperandKind.Immediate && instruction.Op3Imm != 0)
                        {
                            var shifted = new Register(null, "ARITH_SHIFT");
                            Add(address, OpCode.ShiftLeft, shifted, src2, Imm(instruction.Op3Imm));
                            src2 = shifted;
                        }
                    }
                    // (BDSP 2026-11-30) byte / halfword extended registers (add w8, w9, w10, uxth #1)
                    else if (instruction.Op2Kind == Arm64OperandKind.Register
                        && instruction.FinalOpExtendType is Arm64ExtendType.UXTB or Arm64ExtendType.UXTH
                            or Arm64ExtendType.SXTB or Arm64ExtendType.SXTH)
                    {
                        src2 = ExtendRegister(address, instruction.FinalOpExtendType, src2,
                            instruction.Op0Reg is >= Arm64Register.X0 and <= Arm64Register.X31,
                            instruction.Op3Kind == Arm64OperandKind.Immediate ? instruction.Op3Imm : 0);
                    }
                    // The decoder stores a shifted register's modifier separately from Op2.
                    // ADD x8,x8,x9,LSL #4 must not become ADD x8,x8,x9.
                    else if (instruction.Op2Kind == Arm64OperandKind.Register
                        && instruction.FinalOpExtendType == Arm64ExtendType.NONE
                        && instruction.FinalOpShiftType == Arm64ShiftType.LSL
                        && instruction.Op3Kind == Arm64OperandKind.Immediate
                        && instruction.Op3Imm != 0)
                    {
                        var shifted = new Register(null, "ARITH_SHIFT");
                        // (gap-eh verify r3) the shift runs at the operation's width. A W operation reads the low 32 bits; an X one
                        // shifted by 32 or more reads only them too (`add x9, x10, x9, lsl #32` of an int Length): the input is that
                        // many bits, the shift recorded at that width - its result is typed then (was left untyped: `object`)
                        var wideShift = instruction.Op0Reg is >= Arm64Register.X0 and <= Arm64Register.X31;
                        if (!wideShift || instruction.Op3Imm >= 32)
                        {
                            var bitsType = wideShift ? context.AppContext.SystemTypes.SystemUInt64Type : context.AppContext.SystemTypes.SystemUInt32Type;
                            var input = new Register(null, "ARITH_SHIFT_INPUT");
                            Add(address, OpCode.NumericConvert, input, bitsType, bitsType, src2);
                            Add(address, OpCode.ShiftLeft, shifted, input, Imm(instruction.Op3Imm)).NativeArithmeticSize = wideShift ? 8 : 4;
                        }
                        else Add(address, OpCode.ShiftLeft, shifted, src2, Imm(instruction.Op3Imm));
                        src2 = shifted;
                    }
                    // a discarded result means this is only about the flags
                    var dest = IsReg31(instruction.Op0Reg) ? new Register(null, "TEMP") : ConvertOperand(instruction, 0);

                    // (BDSP fork) SUBS's flags are those of its INPUTS (op1 - op2). When the destination is also a source -
                    // `subs w8, w8, #1; b.lt` - computing them after the subtraction read the overwritten register, so the
                    // test became (count - 1) < 1 instead of count < 1 (EnvironmentController.IsActiveController, dual run).
                    // Compute them first then; the flags never depend on the destination.
                    var overwritesSource = !IsReg31(instruction.Op0Reg)
                        && (NormalizeRegister(instruction.Op0Reg) == NormalizeRegister(instruction.Op1Reg)
                            || instruction.Op2Kind == Arm64OperandKind.Register && NormalizeRegister(instruction.Op0Reg) == NormalizeRegister(instruction.Op2Reg));
                    if (setsFlags && isSubtract && overwritesSource)
                        EmitCompareFlags(src1, src2);

                    Add(address, isSubtract ? OpCode.Subtract : OpCode.Add, dest, src1, src2);

                    if (setsFlags)
                    {
                        if (isSubtract)
                        {
                            if (!overwritesSource)
                                EmitCompareFlags(src1, src2);
                        }
                        else
                            EmitResultFlags(dest);
                    }

                    break;
                }
            case Arm64Mnemonic.CMP:
                {
                    var right = ConvertOperand(instruction, 1);
                    if (Analysis.Arm64ShiftedArithmeticRecovery.LowerRight(instruction, context.AppContext.SystemTypes) is {} shiftedComparison)
                    {
                        foreach (var operation in shiftedComparison.Operations)
                        {
                            var lifted = Add(address, operation.OpCode, operation.Operands.ToList());
                            lifted.NativeArithmeticSize = operation.NativeArithmeticSize;
                            lifted.NativeIntegerSourceView = operation.NativeIntegerSourceView;
                        }
                        right = shiftedComparison.Operand;
                    }
                    else if (instruction.Op1Kind == Arm64OperandKind.Register && instruction.FinalOpExtendType == Arm64ExtendType.NONE
                        && instruction.FinalOpShiftType == Arm64ShiftType.LSL)
                    {
                        // (BDSP 2026-11-30) `cmp x1, x2, lsl #5`: the shifted-compare lowering covers LSR/ASR only, and this fell through
                        // to a plain `cmp x1, x2`, dropping the shift (found probing our Disarm with the encodings of the IIIImmmyyy/Disarm
                        // decoder audit). Disarm keeps the amount on Op3 with Op2 None for the CMP alias.
                        var retained = instruction.Op2Kind == default && instruction.Op3Kind == Arm64OperandKind.Immediate;
                        var amount = retained ? instruction.Op3Imm : instruction.Op2Kind == Arm64OperandKind.Immediate ? instruction.Op2Imm : 0;
                        if (amount != 0)
                        {
                            var shifted = new Register(null, "ARITH_SHIFT");
                            Add(address, OpCode.ShiftLeft, shifted, right, Imm(amount));
                            right = shifted;
                        }
                    }
                    else if (instruction.Op1Kind == Arm64OperandKind.Register && instruction.FinalOpExtendType != Arm64ExtendType.NONE)
                    {
                        // (BDSP 2026-11-30) an extended-register compare: `cmp w11, w19, uxth` tests the table entry against
                        // (ushort)w19, `cmp x21, w9, sxtw` against (long)(int)w9. Ignoring the extension made tables.IsMatchEncoreFail
                        // (65536) miss entry 0 and GetMentalSickID(0xFFFFFFFF) index -1 (native oracle, player check).
                        var retained = instruction.Op2Kind == default && instruction.Op3Kind == Arm64OperandKind.Immediate;
                        var amount = retained ? instruction.Op3Imm : instruction.Op2Kind == Arm64OperandKind.Immediate ? instruction.Op2Imm : 0;
                        right = ExtendRegister(address, instruction.FinalOpExtendType, right,
                            instruction.Op0Reg is >= Arm64Register.X0 and <= Arm64Register.X31, amount);
                    }
                    EmitCompareFlags(ConvertOperand(instruction, 0), right);
                    break;
                }
            case Arm64Mnemonic.FCMP:
            case Arm64Mnemonic.FCMPE:
                foreach (var comparison in FloatingCompareFlags(ConvertOperand(instruction, 0),
                             ConvertOperand(instruction, 1),
                             instruction.Op0Reg is >= Arm64Register.D0 and <= Arm64Register.D31))
                    Add(address, comparison.OpCode, comparison.Operands.ToList());
                break;
            case Arm64Mnemonic.CMN:
                if(Analysis.Arm64ScalarTestFlags.Lower(instruction,context.AppContext.SystemTypes) is {} additionFlags)
                    foreach(var operation in additionFlags)
                    {
                        var lifted=Add(address,operation.OpCode,operation.Operands.ToList());
                        lifted.NativeArithmeticSize=operation.NativeArithmeticSize;
                        lifted.NativeComparisonSize=operation.NativeComparisonSize;
                        lifted.NativeIntegerSourceView=operation.NativeIntegerSourceView;
                        lifted.UnsignedComparison=operation.UnsignedComparison;
                    }
                else Add(address,OpCode.Invalid,new StringLiteral("Unsupported CMN flags: "+instruction));
                break;
            case Arm64Mnemonic.TST:
                {
                    if(Analysis.Arm64ScalarTestFlags.Lower(instruction,context.AppContext.SystemTypes) is {} testedFlags)
                    {
                        foreach(var operation in testedFlags)
                        {
                            var lifted=Add(address,operation.OpCode,operation.Operands.ToList());
                            lifted.NativeArithmeticSize=operation.NativeArithmeticSize;
                            lifted.NativeComparisonSize=operation.NativeComparisonSize;
                            lifted.NativeIntegerSourceView=operation.NativeIntegerSourceView;
                            lifted.UnsignedComparison=operation.UnsignedComparison;
                        }
                        break;
                    }
                    if(Analysis.Arm64ShiftedLogicalRecovery.Lower(instruction,context.AppContext.SystemTypes) is {} shifted)
                    {
                        foreach(var operation in shifted)Add(address,operation.OpCode,operation.Operands.ToList()).NativeArithmeticSize=operation.NativeArithmeticSize;
                        EmitResultFlags(shifted[^1].Operands[0]);break;
                    }
                    var temp = new Register(null, "TEMP");
                    Add(address, OpCode.And, temp, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1));
                    EmitResultFlags(temp);
                    break;
                }
            case Arm64Mnemonic.AND:
            case Arm64Mnemonic.ANDS:
            case Arm64Mnemonic.ORR:
            case Arm64Mnemonic.EOR:
                {
                    if(instruction.Mnemonic==Arm64Mnemonic.ANDS)
                    {
                        if(Analysis.Arm64ScalarTestFlags.Lower(instruction,context.AppContext.SystemTypes) is {} nativeLogicalFlags)
                            foreach(var operation in nativeLogicalFlags)
                            {
                                var lifted=Add(address,operation.OpCode,operation.Operands.ToList());
                                lifted.NativeArithmeticSize=operation.NativeArithmeticSize;
                                lifted.NativeComparisonSize=operation.NativeComparisonSize;
                                lifted.NativeIntegerSourceView=operation.NativeIntegerSourceView;
                                lifted.UnsignedComparison=operation.UnsignedComparison;
                            }
                        else Add(address,OpCode.Invalid,new StringLiteral("Unsupported ANDS flags: "+instruction));
                        break;
                    }
                    if(Analysis.Arm64ShiftedLogicalRecovery.Lower(instruction,context.AppContext.SystemTypes) is {} shifted)
                    {
                        foreach(var operation in shifted)Add(address,operation.OpCode,operation.Operands.ToList()).NativeArithmeticSize=operation.NativeArithmeticSize;
                        if(instruction.Mnemonic==Arm64Mnemonic.ANDS)EmitResultFlags(shifted[^1].Operands[0]);
                        break;
                    }
                    var opCode = instruction.Mnemonic switch
                    {
                        Arm64Mnemonic.ORR => OpCode.Or,
                        Arm64Mnemonic.EOR => OpCode.Xor,
                        _ => OpCode.And
                    };

                    var dest = IsReg31(instruction.Op0Reg) ? new Register(null, "TEMP") : ConvertOperand(instruction, 0);
                    // Normalization maps both Wn and Xn to the same ISIL name.
                    // Capture the original scalar width before that evidence is
                    // lost. Shifted and flag-setting logical paths above already
                    // carry their own complete contracts; this is their unshifted
                    // register/immediate counterpart, not inferred managed typing.
                    Add(address, opCode, dest, ConvertOperand(instruction, 1), ConvertOperand(instruction, 2))
                        .NativeArithmeticSize = instruction.Op0Reg switch
                        {
                            >= Arm64Register.X0 and <= Arm64Register.X30 => 8,
                            >= Arm64Register.W0 and <= Arm64Register.W30 => 4,
                            _ => 0,
                        };

                    if (instruction.Mnemonic == Arm64Mnemonic.ANDS)
                        EmitResultFlags(dest);

                    break;
                }
            case Arm64Mnemonic.BIC:
            case Arm64Mnemonic.BICS:
            case Arm64Mnemonic.ORN:
            case Arm64Mnemonic.EON:
                {
                    if(Analysis.Arm64ShiftedLogicalRecovery.Lower(instruction,context.AppContext.SystemTypes) is {} shifted)
                    {
                        foreach(var operation in shifted)Add(address,operation.OpCode,operation.Operands.ToList()).NativeArithmeticSize=operation.NativeArithmeticSize;
                        if(instruction.Mnemonic==Arm64Mnemonic.BICS)EmitResultFlags(shifted[^1].Operands[0]);
                        break;
                    }
                    var temp = new Register(null, "TEMP");
                    var inverted = Add(address, OpCode.Not, temp, ConvertOperand(instruction, 2));
                    inverted.NativeBitwiseNot = true;
                    // (gap-verify r4) its width (orn x8, xzr, x9 = mvn x8, x9: Accessor.copyString's ~n of a 64-bit counter)
                    inverted.NativeLogicalSize = instruction.Op0Reg switch
                    {
                        >= Arm64Register.X0 and <= Arm64Register.X30 => 8,
                        >= Arm64Register.W0 and <= Arm64Register.W30 => 4,
                        _ => 0,
                    };
                    var opCode = instruction.Mnemonic switch
                    {
                        Arm64Mnemonic.ORN => OpCode.Or,
                        Arm64Mnemonic.EON => OpCode.Xor,
                        _ => OpCode.And
                    };
                    var dest = IsReg31(instruction.Op0Reg) ? new Register(null, "TEMP") : ConvertOperand(instruction, 0);
                    Add(address, opCode, dest, ConvertOperand(instruction, 1), temp);

                    if (instruction.Mnemonic == Arm64Mnemonic.BICS)
                        EmitResultFlags(dest);

                    break;
                }
            case Arm64Mnemonic.CCMP:
            case Arm64Mnemonic.CCMN:
            case Arm64Mnemonic.FCCMP:
            case Arm64Mnemonic.FCCMPE:
                {
                    // if cond holds the flags come from the comparison, else straight from the nzcv immediate
                    var inverse = new Register(null, "TEMPCSEL");
                    Add(address, OpCode.Not, inverse, EmitCondition(instruction.FinalOpConditionCode));
                    Add(address, OpCode.ConditionalJump, Imm(address + 1), inverse);

                    var op1 = ConvertOperand(instruction, 1);
                    if (instruction.Mnemonic == Arm64Mnemonic.CCMN)
                    {
                        var negated = new Register(null, "TEMP");
                        Add(address, OpCode.Negate, negated, op1);
                        op1 = negated;
                    }

                    // (gap-calls r9) FCCMP compares as floats: N = less, Z = equal, C = not less, V = unordered (FCMP's flags) - the
                    // integer subtract/xor flags made `b.le` after `fccmp` an xor of two floats (StatuePlacementFilterWindow.CalcScroll)
                    if (instruction.Mnemonic is Arm64Mnemonic.FCCMP or Arm64Mnemonic.FCCMPE)
                        foreach (var comparison in FloatingCompareFlags(ConvertOperand(instruction, 0), op1,
                                     instruction.Op0Reg is >= Arm64Register.D0 and <= Arm64Register.D31))
                            Add(address, comparison.OpCode, comparison.Operands.ToList());
                    else
                        EmitCompareFlags(ConvertOperand(instruction, 0), op1);
                    Add(address, OpCode.Jump, Imm(address + 2));

                    var nzcv = instruction.Op2Imm;
                    Add(address + 1, OpCode.Move, flagN, Imm((nzcv >> 3) & 1));
                    Add(address + 1, OpCode.Move, flagZ, Imm((nzcv >> 2) & 1));
                    Add(address + 1, OpCode.Move, flagC, Imm((nzcv >> 1) & 1));
                    Add(address + 1, OpCode.Move, flagV, Imm(nzcv & 1));

                    Add(address + 2, OpCode.Nop);
                    break;
                }
            case Arm64Mnemonic.NEG:
            case Arm64Mnemonic.FNEG:
                Add(address, OpCode.Negate, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1));
                break;
            case Arm64Mnemonic.FABS:
                if(ScalarFloatingPointWidth(instruction,OpCode.Absolute)==0)
                {Add(address,OpCode.NotImplemented,new StringLiteral("Unsupported non-scalar FABS"));break;}
                Add(address,OpCode.Absolute,ConvertOperand(instruction,0),ConvertOperand(instruction,1));
                break;
            case Arm64Mnemonic.LSL:
            case Arm64Mnemonic.LSR:
            case Arm64Mnemonic.ASR:
                if(Analysis.Arm64ShiftedLogicalRecovery.LowerStandalone(instruction,context.AppContext.SystemTypes) is {} scalarShift)
                {
                    foreach(var operation in scalarShift)Add(address,operation.OpCode,operation.Operands.ToList()).NativeArithmeticSize=operation.NativeArithmeticSize;
                    break;
                }
                if(instruction.Mnemonic==Arm64Mnemonic.LSL)
                {
                    Add(address,OpCode.ShiftLeft,ConvertOperand(instruction,0),ConvertOperand(instruction,1),ConvertOperand(instruction,2));break;
                }
                Add(address, OpCode.ShiftRight, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1), ConvertOperand(instruction, 2));
                break;
            // (gap-calls r8) rotate right; high half of a 128-bit product
            case Arm64Mnemonic.ROR:
                if(Analysis.Arm64ShiftedLogicalRecovery.LowerRotate(instruction,context.AppContext.SystemTypes) is {} rotate)
                    foreach(var operation in rotate)
                        Add(address,operation.OpCode,operation.Operands.ToList()).NativeArithmeticSize=operation.NativeArithmeticSize;
                else Add(address,OpCode.NotImplemented,new StringLiteral("Unproven rotate"));
                break;
            case Arm64Mnemonic.SMULH:
            case Arm64Mnemonic.UMULH:
                if(Analysis.Arm64MultiplyRecovery.LowerHigh(instruction,context.AppContext.SystemTypes) is {} mulHigh)
                    foreach(var operation in mulHigh)
                        Add(address,operation.OpCode,operation.Operands.ToList()).NativeArithmeticSize=operation.NativeArithmeticSize;
                else Add(address,OpCode.NotImplemented,new StringLiteral("Unproven multiply high"));
                break;
            case Arm64Mnemonic.BFI:
            case Arm64Mnemonic.BFXIL:
                if(Analysis.Arm64BitfieldInsertRecovery.Lower(instruction,context.AppContext.SystemTypes) is {} bitfield)
                    foreach(var operation in bitfield)
                        Add(address,operation.OpCode,operation.Operands.ToList()).NativeArithmeticSize=operation.NativeArithmeticSize;
                else Add(address,OpCode.NotImplemented,new StringLiteral("Unproven scalar bitfield insert"));
                break;
            case Arm64Mnemonic.UBFX:
            case Arm64Mnemonic.SBFX:
            case Arm64Mnemonic.UBFIZ:
            case Arm64Mnemonic.SBFIZ:
                if(Analysis.Arm64BitfieldExtractRecovery.Lower(instruction,context.AppContext.SystemTypes) is {} extract)
                    foreach(var operation in extract)
                        Add(address,operation.OpCode,operation.Operands.ToList()).NativeArithmeticSize=operation.NativeArithmeticSize;
                else Add(address,OpCode.NotImplemented,new StringLiteral("Unproven scalar bitfield extract"));
                break;
            case Arm64Mnemonic.MUL:
            case Arm64Mnemonic.FMUL:
            case Arm64Mnemonic.SMULL:
            case Arm64Mnemonic.UMULL:
                Add(address, OpCode.Multiply, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1), ConvertOperand(instruction, 2));
                break;
            case Arm64Mnemonic.MNEG:
            case Arm64Mnemonic.SMNEGL:
            case Arm64Mnemonic.UMNEGL:
            case Arm64Mnemonic.FNMUL:
                {
                    var dest = ConvertOperand(instruction, 0);
                    Add(address, OpCode.Multiply, dest, ConvertOperand(instruction, 1), ConvertOperand(instruction, 2));
                    Add(address, OpCode.Negate, dest, dest);
                    break;
                }
            case Arm64Mnemonic.MADD:
            case Arm64Mnemonic.MSUB:
            case Arm64Mnemonic.SMADDL:
            case Arm64Mnemonic.UMADDL:
            case Arm64Mnemonic.SMSUBL:
            case Arm64Mnemonic.UMSUBL:
                {
                    // rd = ra +/- rn * rm
                    var isAdd = instruction.Mnemonic is Arm64Mnemonic.MADD or Arm64Mnemonic.SMADDL or Arm64Mnemonic.UMADDL;
                    var temp = new Register(null, "TEMP");
                    Add(address, OpCode.Multiply, temp, ConvertOperand(instruction, 1), ConvertOperand(instruction, 2));
                    Add(address, isAdd ? OpCode.Add : OpCode.Subtract, ConvertOperand(instruction, 0), ConvertOperand(instruction, 3), temp);
                    break;
                }
            case Arm64Mnemonic.EXTR:
                {
                    // dest = (rn:rm) >> lsb
                    var dest = ConvertOperand(instruction, 0);
                    var lsb = instruction.Op3Imm;

                    if (lsb == 0)
                    {
                        Add(address, OpCode.Move, dest, ConvertOperand(instruction, 2));
                        break;
                    }

                    var regSize = instruction.Op0Reg is >= Arm64Register.X0 and <= Arm64Register.X31 ? 64 : 32;
                    var temp = new Register(null, "TEMP");
                    var temp2 = new Register(null, "TEMP2");
                    // (BDSP fork) the bits of rm shifted down are zero-filled: a logical shift (ROR #n is EXTR rn, rn, #n; an
                    // arithmetic shift smeared the sign bit, so RotL(int.MinValue) gave -16 instead of 16 - corpus fuzz)
                    Add(address, OpCode.ShiftRightUnsigned, temp, ConvertOperand(instruction, 2), Imm(lsb));
                    Add(address, OpCode.ShiftLeft, temp2, ConvertOperand(instruction, 1), Imm(regSize - lsb));
                    Add(address, OpCode.Or, dest, temp, temp2);
                    break;
                }
            case Arm64Mnemonic.SDIV:
            case Arm64Mnemonic.UDIV:
            case Arm64Mnemonic.FDIV:
                {
                    var divide = Add(address, OpCode.Divide, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1), ConvertOperand(instruction, 2));
                    // (BDSP fork) the native division's own semantics travel with it: UDIV is unsigned (div.un), and an integer
                    // division never traps - x / 0 = 0, MIN / -1 = MIN (IlGenerator emits that; IL2CPP adds no checks by default)
                    divide.UnsignedComparison = instruction.Mnemonic == Arm64Mnemonic.UDIV;
                    divide.NativeArithmeticSize = instruction.Mnemonic == Arm64Mnemonic.FDIV ? 0
                        : instruction.Op0Reg is >= Arm64Register.X0 and <= Arm64Register.X30 ? 8 : 4;
                    break;
                }
            case Arm64Mnemonic.FADD:
                Add(address, OpCode.Add, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1), ConvertOperand(instruction, 2));
                break;
            case Arm64Mnemonic.FSUB:
                Add(address, OpCode.Subtract, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1), ConvertOperand(instruction, 2));
                break;
            // (BDSP fork) FABD d, n, m = |n - m| (scalar only)
            case Arm64Mnemonic.FABD:
                if(ScalarFloatingPointWidth(instruction,OpCode.Subtract)==0)
                {Add(address,OpCode.NotImplemented,new StringLiteral("Unsupported non-scalar FABD"));break;}
                {
                    // (gap-memory r13, F5) Disarm decodes scalar FABD's Rm as Rn (`fabd s1, s9, s10` came out as s9 - s9: every
                    // |a - b| was 0 - FieldObjectEntity.OnLateUpdate, IsEyeHit): Rm is taken from the encoding (bits 16..20), the
                    // register class from the destination's
                    var subtrahend = ConvertOperand(instruction, 2);
                    var start = AnalysisPointer(context); var at = (long)(instruction.Address - start);
                    if (at >= 0 && at + 4 <= context.RawBytes.Length && instruction.Op0Kind == Arm64OperandKind.Register)
                    {
                        var word = BitConverter.ToUInt32(context.RawBytes.AsSpan().Slice((int)at, 4));
                        var rm = (int)((word >> 16) & 0x1F);
                        var floor = instruction.Op0Reg is >= Arm64Register.S0 and <= Arm64Register.S31 ? Arm64Register.S0
                            : instruction.Op0Reg is >= Arm64Register.D0 and <= Arm64Register.D31 ? Arm64Register.D0
                            : instruction.Op0Reg is >= Arm64Register.H0 and <= Arm64Register.H31 ? Arm64Register.H0 : Arm64Register.INVALID;
                        if (floor == Arm64Register.INVALID || (word & 0xFFA0FC00u) != 0x7EA0D400u)
                        {Add(address,OpCode.NotImplemented,new StringLiteral("Unverified scalar FABD encoding"));break;}
                        subtrahend = Reg(floor + rm);
                    }
                    else {Add(address,OpCode.NotImplemented,new StringLiteral("Unverified scalar FABD encoding"));break;}
                    Add(address, OpCode.Subtract, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1), subtrahend);
                    Add(address, OpCode.Absolute, ConvertOperand(instruction, 0), ConvertOperand(instruction, 0));
                }
                break;
            case Arm64Mnemonic.BL:
                AddCallAt(instruction.BranchTarget);
                break;
            case Arm64Mnemonic.BLR:
                {
                    var call = Add(address, OpCode.IndirectCall, ConvertOperand(instruction, 0), new Register(null, "X0") /* return value */);
                    call.AddOperands(CallingConventions.ResolveForUnmanaged(context.AppContext, address));
                    call.MarkArm64IndirectArgumentSnapshot();
                    break;
                }
            case Arm64Mnemonic.BR:
                {
                    // tail call or jump table, either way it leaves the method
                    var jump = Add(address, OpCode.IndirectJump, ConvertOperand(instruction, 0), new Register(null, "X0") /* return value */);
                    jump.AddOperands(CallingConventions.ResolveForUnmanaged(context.AppContext, address));
                    jump.MarkArm64IndirectArgumentSnapshot();
                    break;
                }
            case Arm64Mnemonic.B:
            case Arm64Mnemonic.BC:
                {
                    var target = instruction.Mnemonic == Arm64Mnemonic.B ? instruction.BranchTarget : instruction.Op0PcRelImm;

                    if (instruction.MnemonicConditionCode != Arm64ConditionCode.NONE
                        && instruction.MnemonicConditionCode != Arm64ConditionCode.AL
                        && instruction.MnemonicConditionCode != Arm64ConditionCode.NV)
                    {
                        Add(address, OpCode.ConditionalJump, Imm(target), EmitCondition(instruction.MnemonicConditionCode));
                        break;
                    }

                    var analysisPointer = AnalysisPointer(context);
                    if (target < analysisPointer || target >= analysisPointer + (ulong)context.RawBytes.Length)
                    {
                        // unconditional branch out of the method is a tail call
                        AddCallAt(target);
                        AddReturn();
                    }
                    else
                    {
                        Add(address, OpCode.Jump, Imm(target));
                    }

                    break;
                }
            case Arm64Mnemonic.RET:
            case Arm64Mnemonic.RETAA:
            case Arm64Mnemonic.RETAB:
                AddReturn();
                break;
            case Arm64Mnemonic.CBZ:
            case Arm64Mnemonic.CBNZ:
                {
                    var target = (ulong)((long)address + instruction.Op1Imm);
                    var temp = new Register(null, "TEMP");

                    Add(address, OpCode.CheckEqual, temp, ConvertOperand(instruction, 0), Imm(0)).NativeComparisonSize=instruction.Op0Reg switch
                    {
                        >= Arm64Register.W0 and <= Arm64Register.W31 => 4,
                        >= Arm64Register.X0 and <= Arm64Register.X31 => 8,
                        _ => 0,
                    };

                    if (instruction.Mnemonic == Arm64Mnemonic.CBNZ)
                        Add(address, OpCode.Not, temp, temp);

                    Add(address, OpCode.ConditionalJump, Imm(target), temp);
                    break;
                }
            case Arm64Mnemonic.TBZ:
            case Arm64Mnemonic.TBNZ:
                {
                    var target = (ulong)((long)address + instruction.Op2Imm);
                    var temp = new Register(null, "TEMP");

                    Add(address, OpCode.And, temp, ConvertOperand(instruction, 0), Imm(1L << (int)instruction.Op1Imm));
                    Add(address, OpCode.CheckEqual, temp, temp, Imm(0));

                    if (instruction.Mnemonic == Arm64Mnemonic.TBNZ)
                        Add(address, OpCode.Not, temp, temp);

                    Add(address, OpCode.ConditionalJump, Imm(target), temp);
                    break;
                }
            case Arm64Mnemonic.CSEL:
            case Arm64Mnemonic.FCSEL:
                EmitConditionalAssign(instruction.FinalOpConditionCode,
                    () => Add(address, OpCode.Move, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1)),
                    falseAddress => Add(falseAddress, OpCode.Move, ConvertOperand(instruction, 0), ConvertOperand(instruction, 2)));
                break;
            case Arm64Mnemonic.CSINC:
                EmitConditionalAssign(instruction.FinalOpConditionCode,
                    () => Add(address, OpCode.Move, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1)),
                    falseAddress => Add(falseAddress, OpCode.Add, ConvertOperand(instruction, 0), ConvertOperand(instruction, 2), Imm(1)));
                break;
            case Arm64Mnemonic.CSINV:
                EmitConditionalAssign(instruction.FinalOpConditionCode,
                    () => Add(address, OpCode.Move, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1)),
                    falseAddress => Add(falseAddress, OpCode.Not, ConvertOperand(instruction, 0), ConvertOperand(instruction, 2)));
                break;
            case Arm64Mnemonic.CSNEG:
                EmitConditionalAssign(instruction.FinalOpConditionCode,
                    () => Add(address, OpCode.Move, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1)),
                    falseAddress => Add(falseAddress, OpCode.Negate, ConvertOperand(instruction, 0), ConvertOperand(instruction, 2)));
                break;
            case Arm64Mnemonic.CSET:
                Add(address, OpCode.Move, ConvertOperand(instruction, 0), EmitCondition(instruction.FinalOpConditionCode));
                break;
            case Arm64Mnemonic.CSETM:
                EmitConditionalAssign(instruction.FinalOpConditionCode,
                    () => Add(address, OpCode.Move, ConvertOperand(instruction, 0), Imm(-1L)),
                    falseAddress => Add(falseAddress, OpCode.Move, ConvertOperand(instruction, 0), Imm(0)));
                break;
            case Arm64Mnemonic.CINC:
                EmitConditionalAssign(instruction.FinalOpConditionCode,
                    () => Add(address, OpCode.Add, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1), Imm(1)),
                    falseAddress => Add(falseAddress, OpCode.Move, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1)));
                break;
            case Arm64Mnemonic.CNEG:
                EmitConditionalAssign(instruction.FinalOpConditionCode,
                    () => Add(address, OpCode.Negate, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1)),
                    falseAddress => Add(falseAddress, OpCode.Move, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1)));
                break;
            case Arm64Mnemonic.NOP:
            // pointer auth and branch target hints are meaningless for analysis but might be jump targets
            case Arm64Mnemonic.BTI:
            case Arm64Mnemonic.BTI_C:
            case Arm64Mnemonic.BTI_J:
            case Arm64Mnemonic.BTI_JC:
            case Arm64Mnemonic.PACIASP:
            case Arm64Mnemonic.PACIBSP:
            case Arm64Mnemonic.AUTIASP:
            case Arm64Mnemonic.AUTIBSP:
                Add(address, OpCode.Nop);
                break;
            case Arm64Mnemonic.BRK:
            case Arm64Mnemonic.UDF:
                Add(address, OpCode.Interrupt);
                break;
            case Arm64Mnemonic.MRS:
                // system register read (thread pointer etc), value is opaque to analysis
                Add(address, OpCode.Move, ConvertOperand(instruction, 0), new Register(null, "SYSREG"));
                break;
            default:
                // (gap-memory r28) SXTL / UXTL (SSHLL / USHLL #0, lower half) Disarm does not decode, whose only use is lane 0 read
                // by the scalar SCVTF / UCVTF that follows (`ldur h3, [x20, #0x13]; sshll v3.4s, v3.4h, #0; scvtf s3, s3` =
                // (float)(short)field, the OpcManagers' CreateCharacter): lane 0 widened, as SXTH / UXTH / SXTW / UXTW do.
                // Only 16 -> 32 (scvtf single) and 32 -> 64 (scvtf double); the words between may be non-SIMD only (bit 26 clear:
                // no FP/SIMD op, no branch), at most two
                if (instruction.Mnemonic == Arm64Mnemonic.UNIMPLEMENTED)
                {
                    var start = AnalysisPointer(context); var at = (long)(instruction.Address - start);
                    uint Word(long offset) => offset >= 0 && offset + 4 <= context.RawBytes.Length
                        ? BitConverter.ToUInt32(context.RawBytes.AsSpan().Slice((int)offset, 4)) : 0xFFFFFFFFu;
                    var word = Word(at);
                    var lanes = (word >> 16) & 0x7F;
                    if ((word & 0xDF80FC00u) == 0x0F00A400u && lanes is 0x10 or 0x20)
                    {
                        var rd = (int)(word & 0x1F); var rn = (int)((word >> 5) & 0x1F);
                        var signed = (word & 0x20000000u) == 0; var wide = lanes == 0x20;
                        var next = at + 4;
                        for (var skipped = 0; skipped < 2 && (Word(next) & 0x04000000u) == 0; skipped++) next += 4;
                        var use = Word(next);
                        if ((use & 0xDFBFFC00u) == 0x5E21D800u && ((use >> 22) & 1) == (wide ? 1u : 0u) && (int)((use >> 5) & 0x1F) == rd)
                        {
                            var types = context.AppContext.SystemTypes;
                            var narrow = wide ? (signed ? types.SystemInt32Type : types.SystemUInt32Type) : (signed ? types.SystemInt16Type : types.SystemUInt16Type);
                            var target = wide ? (signed ? types.SystemInt64Type : types.SystemUInt64Type) : (signed ? types.SystemInt32Type : types.SystemUInt32Type);
                            var temporary = new Register(null, "INTEGER_EXTEND_NARROW");
                            Add(address, OpCode.NumericConvert, temporary, narrow, types.SystemUInt64Type, new Register(null, "V" + rn)).NativeIntegerSourceView = true;
                            Add(address, OpCode.NumericConvert, new Register(null, "V" + rd), target, narrow, temporary);
                            break;
                        }
                    }
                }
                Add(address, OpCode.NotImplemented, new StringLiteral($"Instruction {instruction.Mnemonic} not yet implemented."));
                break;
        }

        // any register write invalidates a tracked ADRP page address (ADRP itself just set one); (gap-typetail) also a load
        // pair's second register and the registers a call clobbers
        Arm64PageRegisterFlow.Invalidate(instruction, adrpOffsets!, NormalizeRegister);
    }

    private IOperand ConvertOperand(Arm64Instruction instruction, int operand)
    {
        var kind = operand switch
        {
            0 => instruction.Op0Kind,
            1 => instruction.Op1Kind,
            2 => instruction.Op2Kind,
            3 => instruction.Op3Kind,
            _ => throw new ArgumentOutOfRangeException(nameof(operand), $"Operand must be between 0 and 3, inclusive. Got {operand}")
        };

        if (kind is Arm64OperandKind.Immediate or Arm64OperandKind.ImmediatePcRelative)
        {
            var imm = operand switch
            {
                0 => instruction.Op0Imm,
                1 => instruction.Op1Imm,
                2 => instruction.Op2Imm,
                3 => instruction.Op3Imm,
                _ => throw new ArgumentOutOfRangeException(nameof(operand), $"Operand must be between 0 and 3, inclusive. Got {operand}")
            };

            if (kind == Arm64OperandKind.ImmediatePcRelative)
                imm += (long)instruction.Address;

            return new Immediate(imm);
        }

        if (kind == Arm64OperandKind.FloatingPointImmediate)
        {
            var imm = operand switch
            {
                0 => instruction.Op0FpImm,
                1 => instruction.Op1FpImm,
                2 => instruction.Op2FpImm,
                3 => instruction.Op3FpImm,
                _ => throw new ArgumentOutOfRangeException(nameof(operand), $"Operand must be between 0 and 3, inclusive. Got {operand}")
            };

            // Disarm represents both FMOV immediate forms as a host double.
            // The native destination, not that container, determines precision.
            // Keep other FP-immediate uses unchanged: their operand roles need
            // separate proof (e.g. compares are normalized by FloatingCompareFlags).
            if (instruction.Mnemonic == Arm64Mnemonic.FMOV
                && instruction.Op0Kind == Arm64OperandKind.Register
                && instruction.Op0Reg is >= Arm64Register.S0 and <= Arm64Register.S31)
                return new FloatLiteral((float)imm);
            return new DoubleLiteral(imm);
        }

        if (kind == Arm64OperandKind.Register)
        {
            var reg = operand switch
            {
                0 => instruction.Op0Reg,
                1 => instruction.Op1Reg,
                2 => instruction.Op2Reg,
                3 => instruction.Op3Reg,
                _ => throw new ArgumentOutOfRangeException(nameof(operand), $"Operand must be between 0 and 3, inclusive. Got {operand}")
            };

            // reads of integer register 31 are the zero register (sp-based reads are special-cased by callers)
            if (IsReg31(reg))
                return new Immediate(0);

            return Reg(reg);
        }

        if (kind == Arm64OperandKind.Memory)
        {
            var reg = instruction.MemBase;
            var offset = instruction.MemOffset;

            if (reg == Arm64Register.INVALID)
                //Offset only
                return new MemoryOperand(addend: offset);

            if (IsReg31(reg))
                return new StackOffset((int)offset);

            return new MemoryOperand(Reg(reg), addend: offset);
        }

        if (kind == Arm64OperandKind.VectorRegisterElement)
        {
            var reg = operand switch
            {
                0 => instruction.Op0Reg,
                1 => instruction.Op1Reg,
                2 => instruction.Op2Reg,
                3 => instruction.Op3Reg,
                _ => throw new ArgumentOutOfRangeException(nameof(operand), $"Operand must be between 0 and 3, inclusive. Got {operand}")
            };

            var vectorElement = operand switch
            {
                0 => instruction.Op0VectorElement,
                1 => instruction.Op1VectorElement,
                2 => instruction.Op2VectorElement,
                3 => instruction.Op3VectorElement,
                _ => throw new ArgumentOutOfRangeException(nameof(operand), $"Operand must be between 0 and 3, inclusive. Got {operand}")
            };

            var width = vectorElement.Width switch
            {
                Arm64VectorElementWidth.B => "B",
                Arm64VectorElementWidth.H => "H",
                Arm64VectorElementWidth.S => "S",
                Arm64VectorElementWidth.D => "D",
                _ => throw new ArgumentOutOfRangeException(nameof(vectorElement.Width), $"Unknown vector element width {vectorElement.Width}")
            };

            var name = $"{NormalizeRegister(reg)}.{width}{vectorElement.Index}";
            return new Register(null, name);
        }

        return new StringLiteral($"<UNIMPLEMENTED OPERAND TYPE {kind}>");
    }

    public override BaseKeyFunctionAddresses CreateKeyFunctionAddressesInstance() => new NewArm64KeyFunctionAddresses();

    public override string PrintAssembly(MethodAnalysisContext context) => context.RawBytes.Length <= 0 ? "" : string.Join("\n", Disassembler.Disassemble(context.RawBytes.AsSpan(), AnalysisPointer(context), new Disassembler.Options(true, true, false)).ToList());
}
