using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Analysis;

// (BDSP 2026-11-30) IL2CPP's C++ try/catch on ARM64 -> CIL try/catch. Design: work/eh_survey/EH_DESIGN.md.
//
// IL2CPP compiles every protected C# region to `try { BODY } catch (Il2CppExceptionWrapper& e) { local = e.ex; goto LABEL; }`
// with LABEL in ordinary code: the managed semantics (finally bodies, typed catches as isinst on `local`, the rethrow through
// il2cpp's raise helper) are plain code. Only the C++ catch itself is special:
//   pad:    cmp w1, #1 ; b.eq CATCH (b RESUME)  |  cmp w1, #1 ; b.ne RESUME (CATCH follows)      selector 1 = the managed wrapper
//   CATCH:  bl __cxa_begin_catch ; ldr xN, [x0] ; bl __cxa_end_catch ; CONT...                       xN = the managed exception
// Before lifting, this planner rewrites
//   at a span's first instruction:  Call "il2cpp_eh_try" -> EHTn, (id) ; ConditionalJump CATCH, EHTn     (opaque "may throw")
//   at CATCH:                        Call "il2cpp_eh_caught" -> xN, (id) ; Jump CONT                         (ldr/end_catch: Nop)
// so every analysis pass sees ordinary flow: the handler gets the state at the span's entry (sound when nothing it reads is
// redefined inside the span - CheckEntryState), and the opaque call keeps it from being optimised away. IlGenerator turns the
// markers into `try { span } catch (Exception) { stloc xN; leave CONT }`. Every unsupported shape refuses the whole method.
public static class NativeTryRegions
{
    public const string TryMarker = "il2cpp_eh_try";
    public const string CaughtMarker = "il2cpp_eh_caught";

    // Catch: where the handler path enters (the catch block); Begin: its begin_catch call (Catch, or after scheduled frame-address
    // computations the handler keeps: add x21, sp, #0x30)
    public sealed record Region(int Id, ulong Start, ulong End, ulong Catch, ulong Continuation, string ExceptionRegister, ulong Begin = 0)
    {
        // where control enters the try (the try marker goes before this instruction)
        public ulong Entry { get; init; }
        // where the exceptional edge lands: the catch block, or the representative pad when the pads rebuild handler state first
        public ulong HandlerEntry { get; init; }
        // (2026-12-02) a handler of its own at one pad when separate regions share the catch code: the instruction that
        // becomes [caught, jump CONT] (0: the catch block's begin_catch does)
        public ulong HandlerVia { get; init; }
        // (2026-12-02) pads that rebuild handler state differently per call site: each location they write has a shadow
        // frame slot, stored before every protected call with the value that call's pad would give it, and copied back by the
        // handler (Shadows: location, shadow slot; ShadowStores: call address -> its stores)
        public List<(IOperand Location, int Slot)>? Shadows { get; init; }
        public Dictionary<ulong, List<(int Slot, IOperand Value)>>? ShadowStores { get; init; }
        // the region this one is nested in (its try and handler inside that region's try), -1 for none
        public int Parent { get; init; } = -1;
        // (2026-12-02) the protected instructions as [start, end) intervals when the region is a block set; null: [Start, End)
        public IReadOnlyList<(ulong Start, ulong End)>? Members { get; init; }
        public bool Contains(ulong address)
            => Members == null ? address >= Start && address < End : Members.Any(m => address >= m.Start && address < m.End);
    }

    public sealed class Plan
    {
        public readonly List<Region> Regions = [];
        // native address -> what to emit INSTEAD of the instruction there / BEFORE it
        public readonly Dictionary<ulong, List<Instruction>> Replace = [];
        public readonly Dictionary<ulong, List<Instruction>> Prefix = [];
    }

    // a landing pad: its catch block (Catch, Begin: the begin_catch call, Cont: after end_catch), where its own code starts
    // after `b` hops (Body), the unwinder moves and selector test that the handler path drops (Erase), the selector branch
    // (Branch) and the state fix-ups before the test, canonical text (Restore, "" for none)
    private sealed record Pad(ulong Catch, string Register, ulong Cont, ulong Begin, ulong Body, List<ulong> Erase, ulong Branch, string Restore)
    {
        // a typed catch with its test inside the C++ catch scope: the lifting of that test and rethrow (TypedCatch)
        public Dictionary<ulong, List<Instruction>>? Typed { get; init; }
        // the fix-ups themselves (Restore is their text)
        public List<Arm64Instruction> RestoreInstructions { get; init; } = [];
        public void Deconstruct(out ulong catchAt, out string register, out ulong cont, out ulong begin)
            => (catchAt, register, cont, begin) = (Catch, Register, Cont, Begin);
    }

    // il2cpp's raise helpers: a call to one never returns (what follows it in the code is another block, often a pad)
    private static HashSet<ulong> Raises(MethodAnalysisContext method)
    {
        var keys = method.AppContext.GetOrCreateKeyFunctionAddresses();
        var raises = new HashSet<ulong> { keys.il2cpp_raise_exception, keys.il2cpp_vm_exception_raise, keys.il2cpp_codegen_raise_exception };
        raises.Remove(0);
        return raises;
    }

    private static int? Gpr(Arm64Register r)
        => r is >= Arm64Register.X0 and <= Arm64Register.X30 ? r - Arm64Register.X0
            : r is >= Arm64Register.W0 and <= Arm64Register.W30 ? r - Arm64Register.W0 : null;

    // straight-line work whose only effect is a caller-saved register (or the flags): no call, branch, store
    private static bool Scratch(Arm64Instruction n)
    {
        if (n.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR or Arm64Mnemonic.B or Arm64Mnemonic.BR or Arm64Mnemonic.RET
            or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ || n.MemIsPreIndexed
            || n.Mnemonic.ToString().StartsWith("ST") || n.Mnemonic.ToString().StartsWith("LDP"))
            return false;
        if (n.Mnemonic is Arm64Mnemonic.CMP or Arm64Mnemonic.CMN or Arm64Mnemonic.TST or Arm64Mnemonic.FCMP) return true;
        return Gpr(n.Op0Reg) is >= 0 and <= 17;
    }

    // an instruction's text with pc-relative addresses made absolute (the same fix-up at two pads reads the same)
    private static string Canonical(Arm64Instruction n) => n.Mnemonic switch
    {
        Arm64Mnemonic.ADRP => $"adrp {n.Op0Reg}, 0x{(long)(n.Address & ~0xFFFUL) + n.Op1Imm:X}",
        Arm64Mnemonic.ADR => $"adr {n.Op0Reg}, 0x{(long)n.Address + n.Op1Imm:X}",
        // Disarm's text starts with the instruction's own address
        _ => n.ToString() is var text && text.StartsWith("0x") && text.IndexOf(' ') is > 0 and var space ? text[(space + 1)..] : n.ToString(),
    };

    // __cxa_begin_catch, __cxa_end_catch, _Unwind_Resume of this binary, then any runtime helpers that never throw a managed
    // exception (il2cpp_codegen_initialize_method): CPP2IL_EH_HELPERS="0xBEGIN,0xEND,0xRESUME[,0xQUIET...]"
    private static (ulong Begin, ulong End, ulong Resume)? Helpers()
    {
        var value = Cpp2IL.Core.Api.GeneratorProfile.Eh;
        if (value == null) return null;
        var parts = value.Split(',').Select(p => Convert.ToUInt64(p.Trim(), 16)).ToArray();
        return parts.Length >= 3 ? (parts[0], parts[1], parts[2]) : null;
    }

    private static HashSet<ulong> Quiet()
        => (Cpp2IL.Core.Api.GeneratorProfile.Eh ?? "").Split(',').Skip(3)
            .Select(p => Convert.ToUInt64(p.Trim(), 16))
            // (2026-12-02) the C library's memory primitives (named by CPP2IL_NATIVE_IMPORTS): they never unwind, so a call to
            // one inside a try is not a site of another handler (il2cpp copies a struct array element with memmove); nor the
            // wrapper allocation of a typed catch's rethrow (TypedCatch erases it: the rethrow is a managed raise)
            .Concat(NativeImportRecovery.AddressesNamed("memcpy", "memmove", "memset", "memcmp", "__cxa_allocate_exception")).ToHashSet();

    public static bool Enabled => Helpers() != null;

    // null: the method has no landing pads. Throws DecompilerException for a shape this recovery does not prove.
    public static Plan? Build(MethodAnalysisContext method, List<Arm64Instruction> insns, Func<Arm64Register, string> register,
        IReadOnlyDictionary<int, ulong[]>? switches = null)
    {
        if (NativeExceptionHandlers.CallSites(method) is not { } sites) return null;
        if (Helpers() is not var (begin, end, resume)) throw new DecompilerException("Native exception handlers: helper addresses unknown");
        var at = insns.Select((n, i) => (n, i)).ToDictionary(p => p.n.Address, p => p.i);
        Arm64Instruction? Ins(ulong address) => at.TryGetValue(address, out var i) ? insns[i] : null;
        // call sites whose only calls go to helpers that cannot throw a managed exception (the method's metadata init, which the
        // native code keeps inside the C++ try scope): nothing can unwind from them - they shape no span
        var quiet = Quiet();
        // (2026-12-02) the GC write barrier never throws (and the lift drops it: a try holding only it would be empty)
        if (method.AppContext.GetOrCreateKeyFunctionAddresses().il2cpp_codegen_write_barrier is var barrier and not 0) quiet.Add(barrier);
        bool Silent(NativeExceptionHandlers.CallSite site)
        {
            var calls = insns.Where(n => n.Address >= site.Start && n.Address < site.Start + site.Length
                                         && n.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR).ToList();
            // (2026-12-02) also the C++ runtime's own begin/end_catch inside a handler (clang protects end_catch with a pad that
            // only terminates): they never raise a managed exception
            return calls.Count > 0 && calls.All(n => n.Mnemonic == Arm64Mnemonic.BL
                                                     && (quiet.Contains(n.BranchTarget) || n.BranchTarget == begin || n.BranchTarget == end));
        }
        sites = sites.Where(s => !Silent(s)).ToList();

        // (2026-12-02) A typed catch (catch (T e)) whose type test clang kept inside the C++ catch scope:
        //   bl begin_catch ; {ldr xE, [x0] ; mov xW, x0 ; ldr x0, [class] ; ldr x1, [xE] ; adrp/ldr of the class slot}
        //   bl is_assignable_from(class, xE->klass) ; tbz w0, #0, MISMATCH ; (bl end_catch | epilogue ; b end_catch) ; ...
        //   MISMATCH: mov w0, #8 ; bl alloc ; ldr x8, [xW] ; str x8, [x0] ; adrp x1, ti ; ldr x1, [x1, #o] ; mov x2, xzr ; bl throw
        // = catch (Exception) { xE = e; } then ordinary code: if (!(xE is T)) rethrow xE (a C++ throw of the same managed
        // object), else continue after end_catch. Lifted as: the caught marker defines xE, the test becomes
        // il2cpp_vm_object_is_inst(xE, class) != null (exact for the never-null caught object), the copy into a new C++
        // exception and its throw become il2cpp's raise of xW (which now holds xE), and end_catch disappears (a tail-called
        // end_catch in a void method becomes the return). Anything else is refused.
        var keyFunctions = method.AppContext.GetOrCreateKeyFunctionAddresses();
        (Arm64Register Exception, Dictionary<ulong, List<Instruction>> Replace)? TypedCatch(ulong beginAt)
        {
            var isInst = keyFunctions.il2cpp_vm_object_is_inst;
            var raise = keyFunctions.il2cpp_codegen_raise_exception;
            if (isInst == 0 || raise == 0) return null;
            Arm64Register? xE = null, xW = null;
            bool classLoaded = false, klassLoaded = false;
            var replace = new Dictionary<ulong, List<Instruction>>();
            var cursor = beginAt + 4;
            for (var k = 0; k < 10; k++, cursor += 4)
            {
                if (Ins(cursor) is not { } n) return null;
                if (n.Mnemonic == Arm64Mnemonic.BL) break;
                if (n is { Mnemonic: Arm64Mnemonic.LDR, Op1Kind: Arm64OperandKind.Memory, MemBase: Arm64Register.X0, MemOffset: 0 }
                    && !n.MemIsPreIndexed && xE == null && !classLoaded && Gpr(n.Op0Reg) is >= 2 and <= 28)
                { xE = n.Op0Reg; replace[cursor] = [new Instruction(0, OpCode.Nop)]; continue; }
                if (n is { Mnemonic: Arm64Mnemonic.MOV, Op1Kind: Arm64OperandKind.Register, Op1Reg: Arm64Register.X0 }
                    && xW == null && !classLoaded && Gpr(n.Op0Reg) is >= 19 and <= 28)
                { xW = n.Op0Reg; continue; }
                if (n is { Mnemonic: Arm64Mnemonic.LDR, Op0Reg: Arm64Register.X1, Op1Kind: Arm64OperandKind.Memory, MemOffset: 0 }
                    && xE != null && n.MemBase == xE && !n.MemIsPreIndexed && !klassLoaded)
                { klassLoaded = true; replace[cursor] = [new Instruction(0, OpCode.Nop)]; continue; }
                if (n is { Mnemonic: Arm64Mnemonic.LDR, Op0Reg: Arm64Register.X0, Op1Kind: Arm64OperandKind.Memory }
                    && xE != null && xW != null && !classLoaded && n.MemBase != Arm64Register.X0 && n.MemBase != xE && !n.MemIsPreIndexed)
                { classLoaded = true; continue; }
                // the class slot's address: adrp + ldr into a scratch register that is none of the above
                if (n.Mnemonic is Arm64Mnemonic.ADRP or Arm64Mnemonic.LDR && Gpr(n.Op0Reg) is >= 2 and <= 17 && n.Op0Reg != xE
                    && (n.Mnemonic == Arm64Mnemonic.ADRP || n is { Op1Kind: Arm64OperandKind.Memory } m && m.MemBase == m.Op0Reg && !m.MemIsPreIndexed))
                    continue;
                return null;
            }
            if (xE is not { } exception || xW is not { } wrapper || !classLoaded || !klassLoaded) return null;
            var test = cursor;
            if (Ins(test) is not { Mnemonic: Arm64Mnemonic.BL } assignable
                || assignable.BranchTarget == begin || assignable.BranchTarget == end || quiet.Contains(assignable.BranchTarget)
                || Ins(test + 4) is not { Mnemonic: Arm64Mnemonic.TBZ, Op0Reg: Arm64Register.W0, Op1Imm: 0 } branch)
                return null;
            var mismatch = unchecked((ulong)((long)branch.Address + branch.Op2Imm));
            Register X(int i) => new(null, "X" + i);
            Register R(Arm64Register r) => new(null, register(r));
            Instruction Call(ulong target)
            {
                var operands = new List<IOperand> { new Immediate(unchecked((long)target)), X(0) };
                for (var i = 0; i < 8; i++) operands.Add(X(i));
                for (var i = 0; i < 8; i++) operands.Add(new Register(null, "V" + i));
                var call = new Instruction(0, OpCode.Call, operands) { NativeDirectCallTarget = target };
                call.MarkArm64DirectArgumentSnapshot();
                return call;
            }
            replace[test] = [new Instruction(0, OpCode.Move, X(1), X(0)), new Instruction(0, OpCode.Move, X(0), R(exception)), Call(isInst)];
            var flag = new Register(null, "TEMP");
            replace[test + 4] = [new Instruction(0, OpCode.CheckEqual, flag, X(0), new Immediate(0)),
                new Instruction(0, OpCode.ConditionalJump, new Immediate(unchecked((long)mismatch)), flag)];
            // xW: the wrapper pointer, used only to copy the exception for the rethrow - now the exception itself
            for (var a = beginAt + 4; a < test; a += 4)
                if (Ins(a) is { Mnemonic: Arm64Mnemonic.MOV, Op1Reg: Arm64Register.X0 } w && w.Op0Reg == wrapper)
                    replace[a] = [new Instruction(0, OpCode.Move, R(wrapper), R(exception))];
            // the match path: end_catch, or an epilogue tail-calling it from a void method
            if (Ins(test + 8) is { Mnemonic: Arm64Mnemonic.BL } endCall && endCall.BranchTarget == end)
                replace[test + 8] = [new Instruction(0, OpCode.Nop)];
            else
            {
                var tail = test + 8;
                for (var k = 0; k < 8 && Ins(tail) is { Mnemonic: Arm64Mnemonic.LDP or Arm64Mnemonic.LDR or Arm64Mnemonic.ADD } epilogue
                     && (epilogue.Mnemonic != Arm64Mnemonic.ADD || epilogue.Op0Reg == Arm64Register.X31); k++) tail += 4;
                if (!method.IsVoid || Ins(tail) is not { Mnemonic: Arm64Mnemonic.B } tailCall || tailCall.BranchTarget != end) return null;
                replace[tail] = [new Instruction(0, OpCode.Return)];
            }
            // the mismatch path: the rethrow
            if (Ins(mismatch) is not { Mnemonic: Arm64Mnemonic.MOV, Op0Reg: Arm64Register.W0, Op1Kind: Arm64OperandKind.Immediate, Op1Imm: 8 }
                || Ins(mismatch + 4) is not { Mnemonic: Arm64Mnemonic.BL } alloc || alloc.BranchTarget == assignable.BranchTarget
                || Ins(mismatch + 8) is not { Mnemonic: Arm64Mnemonic.LDR, Op0Reg: Arm64Register.X8, Op1Kind: Arm64OperandKind.Memory, MemOffset: 0 } copy
                || copy.MemBase != wrapper || copy.MemIsPreIndexed
                || Ins(mismatch + 12) is not { Mnemonic: Arm64Mnemonic.STR, Op0Reg: Arm64Register.X8, MemBase: Arm64Register.X0, MemOffset: 0 }
                || Ins(mismatch + 16) is not { Mnemonic: Arm64Mnemonic.ADRP, Op0Reg: Arm64Register.X1 }
                || Ins(mismatch + 20) is not { Mnemonic: Arm64Mnemonic.LDR, Op0Reg: Arm64Register.X1, MemBase: Arm64Register.X1 }
                || Ins(mismatch + 24) is not { Mnemonic: Arm64Mnemonic.MOV, Op0Reg: Arm64Register.X2 }
                || Ins(mismatch + 28) is not { Mnemonic: Arm64Mnemonic.BL } cxaThrow || cxaThrow.BranchTarget == alloc.BranchTarget)
                return null;
            replace[mismatch + 4] = [new Instruction(0, OpCode.Nop)];
            replace[mismatch + 8] = [new Instruction(0, OpCode.Move, X(8), R(wrapper))];
            replace[mismatch + 12] = [new Instruction(0, OpCode.Nop)];
            replace[mismatch + 16] = [new Instruction(0, OpCode.Nop)];
            replace[mismatch + 20] = [new Instruction(0, OpCode.Nop)];
            replace[mismatch + 28] = [new Instruction(0, OpCode.Move, X(0), X(8)), new Instruction(0, OpCode.Move, X(1), new Immediate(0)), Call(raise)];
            return (exception, replace);
        }

        // (2026-12-02) call sites whose pad only ends a C++ catch and resumes unwinding (the calls inside a typed catch's own
        // test and rethrow): the exception leaves this function, exactly as from a call site without a pad
        bool Propagates(ulong pad)
        {
            var cursor = pad;
            for (var k = 0; k < 6 && Ins(cursor) is { } n; k++, cursor += 4)
            {
                if (n is { Mnemonic: Arm64Mnemonic.MOV, Op1Kind: Arm64OperandKind.Register }) continue;
                // (2026-12-02) a pad that only branches to such a pad (the __cxa_throw of a typed catch's rethrow)
                if (n is { Mnemonic: Arm64Mnemonic.B, MnemonicConditionCode: Arm64ConditionCode.NONE or Arm64ConditionCode.AL } hop
                    && at.ContainsKey(hop.BranchTarget) && hop.BranchTarget > cursor) { cursor = hop.BranchTarget - 4; continue; }
                if (n is { Mnemonic: Arm64Mnemonic.BL } c && c.BranchTarget == end) continue;
                return n is { Mnemonic: Arm64Mnemonic.BL } r && r.BranchTarget == resume;
            }
            return false;
        }
        sites = sites.Select(s => s.LandingPad != 0 && Propagates(s.LandingPad) ? s with { LandingPad = 0 } : s).ToList();

        // pad -> (catch block, exception register, continuation, ...)
        var pads = new Dictionary<ulong, Pad>();
        foreach (var pad in sites.Where(s => s.LandingPad != 0).Select(s => s.LandingPad).Distinct())
        {
            // (BDSP fork) the pad may first save the unwind pointer (mov xS, x0) or copy the selector (mov x8, x1; cmp w8, #1), with
            // such moves also scheduled between the compare and its branch. The pad itself is never emitted (the handler path
            // enters at the catch block), and these registers hold only the unwind pointer / selector, which the managed handler
            // never reads.
            // (2026-12-02) clang also gives each call site its own pad that only branches to a shared one (`b PAD`), copies the
            // saved unwind pointer back (mov x0, x2), and puts register-allocation fix-ups before the compare: the state the shared
            // catch code expects, rebuilt from where this call site left it (ldur x24, [x29, #-0xe8] / mov w25, w22 / a constant).
            // Those fix-ups run on the handler path; they are kept as its first instructions (Pad.Restore) - exact only when every
            // pad of one region restores the same way, which the region check below demands.
            var selector = Arm64Register.W1;
            var saved = new HashSet<Arm64Register> { Arm64Register.X0 };
            var cursor = pad;
            for (var hops = 0; hops < 4 && Ins(cursor) is { Mnemonic: Arm64Mnemonic.B, MnemonicConditionCode: Arm64ConditionCode.NONE or Arm64ConditionCode.AL } hop
                 && at.ContainsKey(hop.BranchTarget); hops++) cursor = hop.BranchTarget;
            var body = cursor;
            var erase = new List<ulong>();
            var restore = new List<Arm64Instruction>();
            bool SaveOrCopy(Arm64Instruction? n)
            {
                if (n is not { Mnemonic: Arm64Mnemonic.MOV, Op1Kind: Arm64OperandKind.Register } m
                    || m.Op0Reg is < Arm64Register.X0 or > Arm64Register.X28) return false;
                if (saved.Contains(m.Op1Reg)) { saved.Add(m.Op0Reg); return true; }
                if (m.Op1Reg == Arm64Register.X1 && selector == Arm64Register.W1 && m.Op0Reg >= Arm64Register.X2)
                { selector = Arm64Register.W0 + (m.Op0Reg - Arm64Register.X0); return true; }
                return false;
            }
            // a fix-up: straight-line, not pc-relative except adrp/adr, and touching none of the unwinder's registers
            bool Restore(Arm64Instruction? n)
            {
                if (n is not { } r || r.Mnemonic is Arm64Mnemonic.B or Arm64Mnemonic.BL or Arm64Mnemonic.BLR or Arm64Mnemonic.BR
                        or Arm64Mnemonic.RET or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ
                        or Arm64Mnemonic.CMP or Arm64Mnemonic.NOP
                    || r.Mnemonic.ToString().StartsWith("LD") && r.Op1Kind != Arm64OperandKind.Memory && r.Op2Kind != Arm64OperandKind.Memory)
                    return false;
                var unwinder = saved.Select(Gpr).Append(1).Append(Gpr(selector)).ToHashSet();
                foreach (var reg in new[] { r.Op0Reg, r.Op1Reg, r.Op2Reg, r.Op3Reg, r.MemBase, r.MemAddendReg })
                    if (Gpr(reg) is { } g && unwinder.Contains(g)) return false;
                return true;
            }
            for (var k = 0; k < 12; k++, cursor += 4)
            {
                var n = Ins(cursor);
                if (n is { Mnemonic: Arm64Mnemonic.CMP } || n == null) break;
                // (2026-12-02) a call inside a catch block (a typed catch's test or rethrow) unwinds to the enclosing handler:
                // its pad ends the inner C++ catch (end_catch) and joins that handler's pad code (`b` to its selector compare)
                if (n is { Mnemonic: Arm64Mnemonic.BL } inner && inner.BranchTarget == end && restore.Count == 0) { erase.Add(cursor); continue; }
                if (n is { Mnemonic: Arm64Mnemonic.B, MnemonicConditionCode: Arm64ConditionCode.NONE or Arm64ConditionCode.AL } join
                    && restore.Count == 0 && erase.Count > 0 && at.ContainsKey(join.BranchTarget))
                { cursor = join.BranchTarget - 4; continue; }
                if (SaveOrCopy(n)) erase.Add(cursor);
                else if (Restore(n)) restore.Add(n.Value);
                else break;
            }
            // (2026-12-02) the selector compared with a register the pad set to 1 (mov w8, #1; ... cmp w21, w8)
            if (Ins(cursor) is { Mnemonic: Arm64Mnemonic.CMP, Op1Kind: Arm64OperandKind.Register } byRegister && byRegister.Op0Reg == selector
                && restore.LastOrDefault(r => Gpr(r.Op0Reg) == Gpr(byRegister.Op1Reg)) is { Mnemonic: Arm64Mnemonic.MOV or Arm64Mnemonic.MOVZ,
                    Op1Kind: Arm64OperandKind.Immediate, Op1Imm: 1 } one
                && restore.Count(r => Gpr(r.Op0Reg) == Gpr(byRegister.Op1Reg)) == 1)
                restore.Remove(one);
            else if (Ins(cursor) is not { Mnemonic: Arm64Mnemonic.CMP, Op1Kind: Arm64OperandKind.Immediate, Op1Imm: 1 } compare || compare.Op0Reg != selector)
                throw new DecompilerException($"Native exception handlers: landing pad 0x{pad:X} is not a managed catch (cleanup or unknown shape)");
            erase.Add(cursor);
            cursor += 4;
            for (var skipped = 0; skipped < 2; skipped++)
            {
                if (SaveOrCopy(Ins(cursor))) erase.Add(cursor);
                // (2026-12-02) a fix-up scheduled between the compare and its branch (ldr x23, [x23, #0x930]): no flags written
                else if (Ins(cursor) is { Mnemonic: Arm64Mnemonic.LDR or Arm64Mnemonic.LDUR or Arm64Mnemonic.ADRP or Arm64Mnemonic.MOV } late
                         && Restore(late)) restore.Add(late);
                else break;
                cursor += 4;
            }
            if (Ins(cursor) is not { Mnemonic: Arm64Mnemonic.B } branch)
                throw new DecompilerException($"Native exception handlers: landing pad 0x{pad:X} is not a managed catch (cleanup or unknown shape)");
            var branchAt = cursor;
            ulong catchAt;
            if (branch.MnemonicConditionCode == Arm64ConditionCode.EQ) catchAt = branch.BranchTarget;
            else if (branch.MnemonicConditionCode == Arm64ConditionCode.NE) catchAt = cursor + 4;
            else throw new DecompilerException($"Native exception handlers: landing pad 0x{pad:X} selector branch");
            // the catch block may restore the unwind pointer first (mov x0, xS): the handler enters at the begin_catch call
            if (Ins(catchAt) is { Mnemonic: Arm64Mnemonic.MOV, Op0Reg: Arm64Register.X0, Op1Kind: Arm64OperandKind.Register } unsave
                && saved.Contains(unsave.Op1Reg) && unsave.Op1Reg != Arm64Register.X0) catchAt += 4;
            // (BDSP fork) up to two frame-address computations scheduled before begin_catch (add x21, sp, #0x30 - used by the
            // handler's cleanup later): they stay in the handler, which still enters at catchAt
            // (2026-12-02) or stored to a frame slot (sub x8, x29, #0xa0; stur x8, [x29, #-0xe0]: an enumerator's address spilled)
            var beginAt = catchAt;
            var frameAddresses = new HashSet<Arm64Register>();
            for (var scheduled = 0; scheduled < 3; scheduled++)
            {
                if (Ins(beginAt) is { Mnemonic: Arm64Mnemonic.ADD or Arm64Mnemonic.SUB, Op1Kind: Arm64OperandKind.Register,
                        Op2Kind: Arm64OperandKind.Immediate } frameAddress
                    && frameAddress.Op1Reg is Arm64Register.X31 or Arm64Register.X29
                    && frameAddress.Op0Reg is >= Arm64Register.X2 and <= Arm64Register.X28)
                    frameAddresses.Add(frameAddress.Op0Reg);
                else if (Ins(beginAt) is { Mnemonic: Arm64Mnemonic.STR or Arm64Mnemonic.STUR, Op1Kind: Arm64OperandKind.Memory } spill
                         && frameAddresses.Contains(spill.Op0Reg) && spill.MemBase is Arm64Register.X31 or Arm64Register.X29
                         && spill.MemIndexMode == Arm64MemoryIndexMode.Offset)
                { }
                else break;
                beginAt += 4;
            }
            if (Ins(beginAt) is not { Mnemonic: Arm64Mnemonic.BL } b || b.BranchTarget != begin)
                throw new DecompilerException($"Native exception handlers: catch block 0x{catchAt:X} is not begin_catch/load/end_catch");
            Arm64Register exceptionRegister;
            ulong continuation;
            Dictionary<ulong, List<Instruction>>? typed = null;
            if (Ins(beginAt + 4) is { Mnemonic: Arm64Mnemonic.LDR, Op0Kind: Arm64OperandKind.Register, Op1Kind: Arm64OperandKind.Memory,
                    MemBase: Arm64Register.X0, MemOffset: 0 } load
                && load.Op0Reg is >= Arm64Register.X0 and <= Arm64Register.X28 && !load.MemIsPreIndexed
                && Ins(beginAt + 8) is { Mnemonic: Arm64Mnemonic.BL } e && e.BranchTarget == end && Ins(beginAt + 12) != null)
                (exceptionRegister, continuation) = (load.Op0Reg, beginAt + 12);
            else if (TypedCatch(beginAt) is var (typedRegister, typedReplace))
                (exceptionRegister, continuation, typed) = (typedRegister, beginAt + 4, typedReplace);
            else
                throw new DecompilerException($"Native exception handlers: catch block 0x{catchAt:X} is not begin_catch/load/end_catch");
            // (a store's first operand is what it reads: stur w20, [x29, #-0x100] spills the register, it does not write it)
            if (restore.Any(r => Gpr(r.Op0Reg) == Gpr(exceptionRegister) && !r.Mnemonic.ToString().StartsWith("ST")))
                throw new DecompilerException($"Native exception handlers: landing pad 0x{pad:X} fix-ups write the exception register");
            pads[pad] = new Pad(catchAt, register(exceptionRegister), continuation, beginAt, body, erase, branchAt,
                string.Join("; ", restore.Select(Canonical))) { Typed = typed, RestoreInstructions = restore };
        }

        // regions: the call sites whose pads reach the same catch block. First as one contiguous native span (the original
        // shape); when that span mixes in other call sites or is entered at several points, as the dominator-closed block set
        // (SpanRegion / DominatorRegion below), which may hold other regions nested whole (a try inside a try, the inner
        // handler included), or split into separately entered clusters that share the catch code (clang merges identical
        // handlers: two foreach loops disposing the same enumerator slot). Regions are formed in rounds: one whose nested
        // regions are not formed yet waits for them, and every formed region adds its exceptional edge (try entry -> handler
        // path -> continuation) to the native graph the next round works on.
        // (2026-12-02) a call in no call-site entry of the table (not even a pad-0 one) is one the compiler proved never unwinds
        // (the personality would call std::terminate there): sqrtf, the C library's memory primitives
        bool Listed(ulong address) => sites.Any(s => address >= s.Start && address < s.Start + s.Length);
        bool Throws(Arm64Instruction n) => (n.Mnemonic == Arm64Mnemonic.BLR
            || n.Mnemonic == Arm64Mnemonic.BL && !quiet.Contains(n.BranchTarget) && n.BranchTarget != begin && n.BranchTarget != end) && Listed(n.Address)
            || n.Mnemonic == Arm64Mnemonic.B && n.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL && !at.ContainsKey(n.BranchTarget);
        var raises = Raises(method);
        var shadowCount = 0;
        var regions = new List<Region>();
        var paths = new Dictionary<int, HashSet<int>>();          // region id -> its handler path's instructions (before CONT)
        var memberSets = new Dictionary<int, HashSet<int>>();     // region id -> its protected instructions
        var drafts = sites.Where(s => s.LandingPad != 0).GroupBy(s => pads[s.LandingPad].Catch).OrderBy(g => g.Min(s => s.Start))
            .Select(g => g.ToList()).ToList();
        NativeGraph Graph()
        {
            var extra = new List<(int, int)>();
            var overrides = new Dictionary<int, int>();
            foreach (var r in regions)
            {
                extra.Add((at[r.Entry], at[r.HandlerEntry]));
                if (r.HandlerVia != 0) overrides[at[r.HandlerVia]] = at[r.Continuation];
                else if (r.HandlerEntry != r.Catch && pads.Values.FirstOrDefault(p => p.Body == r.HandlerEntry) is { } rep)
                    overrides[at[rep.Branch]] = at[r.Catch];
            }
            return new NativeGraph(insns, at, switches, extra, overrides, raises);
        }
        var failures = new Dictionary<int, string>();
        var reasons = new Dictionary<List<NativeExceptionHandlers.CallSite>, string>();
        for (var round = 0; round < 4 && drafts.Count > 0; round++)
        {
            var graph = Graph();
            var waiting = new List<List<NativeExceptionHandlers.CallSite>>();
            foreach (var group in drafts)
            {
                var problem = Form(group, graph, perPad: false);
                if (problem != null) { waiting.Add(group); failures[drafts.IndexOf(group)] = problem; reasons[group] = problem; }
            }
            if (waiting.Count == drafts.Count) break;
            drafts = waiting;
        }
        if (drafts.Count > 0)
        {
            // the last try: each waiting group's throwing calls as clusters entered separately, every cluster its own handler
            var graph = Graph();
            // (2026-12-02) then, when those do not form, each pad's call sites as a cluster: separate IL try regions whose identical
            // handlers clang merged, entered on different paths (if / else) with an unprotected call between them that the
            // forward-reachability clusters join across (an `if (IsUrl) try {A} catch ... else if (File.Exists) try {B} catch ...`
            // then a try {C} after both). A try per call site catches exactly what the native code catches.
            // Neighbouring pads (in address order) share one try while that try still forms.
            void Rollback(int before) { foreach (var r in regions.Skip(before).ToList()) { regions.Remove(r); paths.Remove(r.Id); memberSets.Remove(r.Id); } }
            string? FormMerged(List<List<NativeExceptionHandlers.CallSite>> padClusters)
            {
                var current = padClusters[0];
                foreach (var next in padClusters.Skip(1))
                {
                    var candidate = current.Concat(next).ToList();
                    var mark = regions.Count;
                    if (Form(candidate, graph, perPad: true) == null) { Rollback(mark); current = candidate; continue; }
                    if (Form(current, graph, perPad: true) is { } why) return why;
                    current = next;
                }
                return Form(current, graph, perPad: true);
            }
            foreach (var group in drafts.ToList())
                for (var attempt = 0; attempt < 2; attempt++)
                {
                    var clusters = attempt == 0 ? Clusters(group, graph)
                        : group.GroupBy(s => s.LandingPad).OrderBy(p => p.Min(s => s.Start)).Select(p => p.ToList()).ToList();
                    if (clusters is not { Count: > 1 }) continue;
                    var before = regions.Count;
                    string? why = null;
                    if (attempt == 0 ? clusters.All(c => (why = Form(c, graph, perPad: true)) == null) : (why = FormMerged(clusters)) == null)
                    { drafts.Remove(group); break; }
                    reasons[group] = (reasons.GetValueOrDefault(group) ?? "") + $"; as clusters: {why}";
                    Rollback(before);
                }
        }
        if (drafts.Count > 0)
        {
            // CPP2IL_TRACE_EH=1: every group's reason (the exception names the last one only)
            if (Environment.GetEnvironmentVariable("CPP2IL_TRACE_EH") == "1")
                foreach (var group in drafts)
                    Console.Error.WriteLine($"EH {method.FullName} catch 0x{pads[group[0].LandingPad].Catch:X} sites {string.Join(",", group.Select(s => $"0x{s.Start:X}"))}: "
                                            + reasons.GetValueOrDefault(group, "?"));
            // the reason of a group still waiting (a reason recorded for a group formed in a later round would mislead)
            throw new DecompilerException(drafts.Select(g => reasons.GetValueOrDefault(g)).LastOrDefault(r => r != null)
                                          ?? failures.Values.LastOrDefault() ?? "Native exception handlers: regions not formed");
        }

        // the finished graph (every exceptional edge): each region still entered only at its entry, regions nested or disjoint
        {
            var g = Graph();
            foreach (var r in regions)
            {
                var members = memberSets[r.Id];
                foreach (var m in members)
                    if (m != at[r.Entry])
                        foreach (var p in g.Predecessors[m])
                            if (g.Reachable[p] && !members.Contains(p))
                                throw new DecompilerException($"Native exception handlers: span 0x{r.Start:X} entered at 0x{insns[m].Address:X} from 0x{insns[p].Address:X}");
            }
            for (var i = 0; i < regions.Count; i++)
            {
                var parent = -1;
                for (var j = 0; j < regions.Count; j++)
                {
                    if (i == j) continue;
                    var (inner, outer) = (memberSets[regions[i].Id], memberSets[regions[j].Id]);
                    if (!inner.Overlaps(outer)) continue;
                    if (inner.IsProperSubsetOf(outer) && paths[regions[i].Id].IsSubsetOf(outer))
                    {
                        if (parent < 0 || memberSets[regions[parent].Id].Count > outer.Count) parent = j;
                    }
                    else if (!outer.IsProperSubsetOf(inner))
                        throw new DecompilerException("Native exception handlers: overlapping spans");
                }
                regions[i] = regions[i] with { Parent = parent < 0 ? -1 : regions[parent].Id };
            }
        }
        foreach (var catchGroup in regions.GroupBy(r => r.Catch))
            if (catchGroup.Count(r => r.HandlerVia == 0) > 1)
                throw new DecompilerException("Native exception handlers: one catch block for several spans");

        // (2026-12-02) The pads of one region rebuild the handler's state in different ways (clang's register allocation: a
        // variable lives in w28 at some calls and is moved to w22 by their pads; a constant rematerialised; a spill). Exact
        // model: what the handler sees is, per call site, the state at the throw passed through that site's fix-ups. Each
        // callee-saved register or frame slot some fix-up writes gets a shadow frame slot; before every protected throwing call
        // the value its pad would leave there is stored to the shadow (the location itself where the pad leaves it alone),
        // and the handler copies the shadows back. The shadows are redefined inside the try, so CheckEntryState hands their
        // addresses to the try marker and the handler reads them as they were at the throw. Fix-ups this cannot evaluate
        // (other instructions, caller-saved sources, frame slots whose address is taken - the call could change them) are
        // refused.
        string? ShadowFixUps(List<NativeExceptionHandlers.CallSite> group, out List<(IOperand, int)>? shadows,
            out Dictionary<ulong, List<(int, IOperand)>>? stores)
        {
            shadows = null; stores = null;
            // frame addresses the function computes: slots at or just above them may be written through them
            // (not sp or the frame pointer themselves: stack moves and the frame set-up). An address below sp (sub xN, sp, #size)
            // is a dynamic allocation of that size (alloca: il2cpp's leave-target stack), the only memory it reaches.
            var addressed = insns.Where(n => n.Mnemonic is Arm64Mnemonic.ADD or Arm64Mnemonic.SUB && n.Op2Kind == Arm64OperandKind.Immediate
                                             && n.Op1Reg is Arm64Register.X31 or Arm64Register.X29
                                             && n.Op0Reg is not (Arm64Register.X31 or Arm64Register.X29))
                .Select(n => (n.Op1Reg, Offset: n.Mnemonic == Arm64Mnemonic.ADD ? n.Op2Imm : -n.Op2Imm,
                    Size: n is { Mnemonic: Arm64Mnemonic.SUB, Op1Reg: Arm64Register.X31 } ? n.Op2Imm : 0x100L)).ToList();
            // the prologue's sp moves and frame pointer: x29 = (final sp) + k
            long? k = null;
            {
                long delta = 0, fp = 0; var seen = false;
                foreach (var n in insns.Take(24))
                {
                    if (n.MemIndexMode == Arm64MemoryIndexMode.PreIndex && n.MemBase == Arm64Register.X31) delta += n.MemOffset;
                    else if (n is { Mnemonic: Arm64Mnemonic.SUB, Op0Reg: Arm64Register.X31, Op1Reg: Arm64Register.X31, Op2Kind: Arm64OperandKind.Immediate }) delta -= n.Op2Imm;
                    else if (n is { Mnemonic: Arm64Mnemonic.ADD, Op0Reg: Arm64Register.X29, Op1Reg: Arm64Register.X31, Op2Kind: Arm64OperandKind.Immediate })
                    { fp = delta + n.Op2Imm; seen = true; }
                }
                if (seen) k = fp - delta;
            }
            // (2026-12-04 gap-boot) the prologue's callee-saved register saves (sp offsets after the prologue): those slots hold
            // the caller's registers for the whole body, so no frame object overlaps them - an object whose address is taken at
            // b ends at the first save slot above b, which bounds the 0x100 guess (FieldConnector.SetupOperation: x28 spilled
            // at x29-0x58 = sp+0x68, between the d8 save at sp+0x60 and x28's at sp+0x70, above &location = sp+0x48).
            var saveSlots = new List<long>();
            {
                var prologueEnd = Enumerable.Range(0, Math.Min(24, insns.Count))
                    .LastOrDefault(i => insns[i] is { Mnemonic: Arm64Mnemonic.ADD, Op0Reg: Arm64Register.X29, Op1Reg: Arm64Register.X31 }
                                        or { Mnemonic: Arm64Mnemonic.SUB, Op0Reg: Arm64Register.X31, Op1Reg: Arm64Register.X31 }
                                        || insns[i].MemIndexMode == Arm64MemoryIndexMode.PreIndex && insns[i].MemBase == Arm64Register.X31, -1);
                static bool CalleeSavedSave(Arm64Register r) => r is >= Arm64Register.X19 and <= Arm64Register.X30
                                                               || r is >= Arm64Register.D8 and <= Arm64Register.D15;
                long delta = 0; var at = new List<long>();
                for (var i = 0; i <= prologueEnd; i++)
                {
                    var n = insns[i];
                    if (n.MemIndexMode == Arm64MemoryIndexMode.PreIndex && n.MemBase == Arm64Register.X31) delta += n.MemOffset;
                    else if (n is { Mnemonic: Arm64Mnemonic.SUB, Op0Reg: Arm64Register.X31, Op1Reg: Arm64Register.X31, Op2Kind: Arm64OperandKind.Immediate }) delta -= n.Op2Imm;
                    if (n.Mnemonic is Arm64Mnemonic.STR or Arm64Mnemonic.STP && n.MemBase == Arm64Register.X31
                        && n.MemIndexMode is Arm64MemoryIndexMode.Offset or Arm64MemoryIndexMode.PreIndex
                        && CalleeSavedSave(n.Op0Reg) && (n.Mnemonic == Arm64Mnemonic.STR || CalleeSavedSave(n.Op1Reg)))
                        at.Add(delta + (n.MemIndexMode == Arm64MemoryIndexMode.PreIndex ? 0 : n.MemOffset));
                }
                saveSlots.AddRange(at.Select(a => a - delta));
            }
            bool Escapes(Arm64Register frame, long offset)
            {
                long? Sp(Arm64Register r, long o) => r == Arm64Register.X31 ? o : k is { } kk ? o + kk : null;
                if (Sp(frame, offset) is not { } slot) return true;
                long End(long b, long size) => saveSlots.Where(s => s > b).Select(s => (long?)s).Min() is { } s && s < b + size ? s : b + size;
                return addressed.Any(a => Sp(a.Op1Reg, a.Offset) is not { } b || slot >= b && slot < End(b, a.Size));
            }
            // sp moves inside the body (a push for a stack argument: str xzr, [sp, #-0x10]! ... add sp, sp, #0x10): the lift's
            // stack depth (ShiftStack: sp-based pre/post-indexed accesses, add/sub sp, sp, #imm) at each instruction, by a scan in
            // address order that restarts after ret / b / br; exact when the depth is the body's at every branch and branch
            // target (a push and its pop in one block, clang's call sequence) - else refused. A shadow store at a pushed depth
            // names its slot relative to that depth; sp-relative fix-ups there are refused (which sp the pad sees).
            static long? SpMove(Arm64Instruction n)
            {
                if (n.MemIndexMode is Arm64MemoryIndexMode.PreIndex or Arm64MemoryIndexMode.PostIndex && n.MemBase == Arm64Register.X31) return n.MemOffset;
                if (n.Mnemonic is Arm64Mnemonic.ADD or Arm64Mnemonic.SUB && n.Op0Reg == Arm64Register.X31 && n.Op1Reg == Arm64Register.X31
                    && n.Op2Kind == Arm64OperandKind.Immediate) return n.Mnemonic == Arm64Mnemonic.ADD ? n.Op2Imm : -n.Op2Imm;
                return null;
            }
            // the prologue: up to its last sp move or frame-pointer set-up among the first instructions
            var prologue = Enumerable.Range(0, Math.Min(24, insns.Count))
                .LastOrDefault(i => SpMove(insns[i]) != null || insns[i] is { Mnemonic: Arm64Mnemonic.ADD, Op0Reg: Arm64Register.X29, Op1Reg: Arm64Register.X31 }, -1);
            var depth = new Dictionary<ulong, long>();
            {
                var targets = insns.Select(NativeGraph.Target).OfType<ulong>().Where(at.ContainsKey).ToHashSet();
                long d = 0;
                for (var i = prologue + 1; i < insns.Count; i++)
                {
                    var n = insns[i];
                    if (targets.Contains(n.Address) && d != 0) return "the stack pointer moves across a branch";
                    depth[n.Address] = d;
                    if (SpMove(n) is { } move) d += move;
                    var unconditional = n.Mnemonic is Arm64Mnemonic.RET or Arm64Mnemonic.BR
                                        || n.Mnemonic == Arm64Mnemonic.B && n.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL;
                    // a branch inside the function with a pushed depth (an epilogue's tail call leaves it: not inside)
                    if (d != 0 && NativeGraph.Target(n) is { } t && at.ContainsKey(t)) return "the stack pointer moves across a branch";
                    if (unconditional) d = 0;
                }
            }
            static bool CalleeSaved(int? g) => g is >= 19 and <= 28;
            string Key(IOperand o) => o switch
            {
                Register r => "R:" + r.Name,
                StackOffset so => "S:" + so.Offset,
                MemoryOperand { Base: Register { Name: var b } } m => "M:" + b + (m.Addend >= 0 ? "+" : "") + m.Addend,
                _ => o.ToString() ?? "?",
            };
            // one pad's fix-ups as location -> value (in terms of the state at the throw); null: not evaluable
            Dictionary<string, (IOperand Location, IOperand Value)>? Evaluate(Pad pad, out string? why)
            {
                why = null;
                var written = new Dictionary<string, (IOperand, IOperand)>();
                var scratch = new Dictionary<int, object>();   // caller-saved register -> long constant or (frame reg, offset)
                IOperand? Read(Arm64Register r)
                {
                    // a 32-bit move from register 31 is from wzr (mov w22, wzr); a 64-bit one may be sp: not a value
                    if (r == Arm64Register.W31) return new Immediate(0);
                    if (r == Arm64Register.X31) return null;
                    var g = Gpr(r);
                    if (g is { } gi && scratch.TryGetValue(gi, out var v)) return v is long c ? new Immediate(c) : null;
                    var reg = new Register(null, register(r));
                    if (written.TryGetValue(Key(reg), out var w)) return w.Item2;
                    if (g is { } gg && !CalleeSaved(gg)) return null;
                    if (g == null && !(r is >= Arm64Register.S8 and <= Arm64Register.S15 || r is >= Arm64Register.D8 and <= Arm64Register.D15)) return null;
                    return reg;
                }
                IOperand? Memory(Arm64Instruction n)
                {
                    if (n.MemIndexMode != Arm64MemoryIndexMode.Offset || n.MemAddendReg != Arm64Register.INVALID) return null;
                    var baseReg = n.MemBase;
                    long offset = n.MemOffset;
                    if (Gpr(baseReg) is { } gb && scratch.TryGetValue(gb, out var v))
                    {
                        if (v is long page) return new MemoryOperand(addend: page + offset);
                        var (frame, o) = ((Arm64Register, long))v;
                        baseReg = frame; offset += o;
                    }
                    if (baseReg == Arm64Register.X31) return Escapes(baseReg, offset) ? null : new StackOffset((int)offset);
                    if (baseReg == Arm64Register.X29) return Escapes(baseReg, offset) ? null : new MemoryOperand(new Register(null, "X29"), addend: offset);
                    return null;
                }
                void Write(IOperand location, IOperand value) => written[Key(location)] = (location, value);
                foreach (var n in pad.RestoreInstructions)
                {
                    var dst = Gpr(n.Op0Reg);
                    switch (n.Mnemonic)
                    {
                        case Arm64Mnemonic.MOV when n.Op1Kind == Arm64OperandKind.Register:
                        case Arm64Mnemonic.FMOV when n.Op1Kind == Arm64OperandKind.Register:
                        {
                            if (Read(n.Op1Reg) is not { } value) { why = "a fix-up reads a scratch register"; return null; }
                            if (dst is { } d && !CalleeSaved(d))
                            {
                                if (value is Immediate im) scratch[d] = im.Value; else { why = "a fix-up moves into a scratch register"; return null; }
                                break;
                            }
                            Write(new Register(null, register(n.Op0Reg)), value);
                            break;
                        }
                        case Arm64Mnemonic.MOV when n.Op1Kind == Arm64OperandKind.Immediate:
                        case Arm64Mnemonic.MOVZ when n.Op1Kind == Arm64OperandKind.Immediate:
                            if (dst is { } md && !CalleeSaved(md)) scratch[md] = n.Op1Imm;
                            else Write(new Register(null, register(n.Op0Reg)), new Immediate(n.Op1Imm));
                            break;
                        case Arm64Mnemonic.MOVK:
                        {
                            var imm = n.Op1Imm;
                            var shift = imm == 0 ? -1 : Enumerable.Range(0, 4).First(i => (imm & ~(0xFFFFL << (16 * i))) == 0 || i == 3) * 16;
                            if (shift < 0 || (imm & ~(0xFFFFL << shift)) != 0) { why = "movk"; return null; }
                            var previous = Read(n.Op0Reg);
                            if (previous is not Immediate p) { why = "movk on an unknown value"; return null; }
                            var combined = (p.Value & ~(0xFFFFL << shift)) | imm;
                            if (n.Op0Reg is >= Arm64Register.W0 and <= Arm64Register.W30) combined &= 0xFFFFFFFF;
                            if (dst is { } kd && !CalleeSaved(kd)) scratch[kd] = combined;
                            else Write(new Register(null, register(n.Op0Reg)), new Immediate(combined));
                            break;
                        }
                        case Arm64Mnemonic.ADRP when dst is { } ad:
                        {
                            var page = (long)(n.Address & ~0xFFFUL) + n.Op1Imm;
                            if (!CalleeSaved(ad)) scratch[ad] = page; else Write(new Register(null, register(n.Op0Reg)), new Immediate(page));
                            break;
                        }
                        case Arm64Mnemonic.ADD or Arm64Mnemonic.SUB when n.Op2Kind == Arm64OperandKind.Immediate && dst is { } sd && !CalleeSaved(sd)
                                                                       && n.Op1Reg is Arm64Register.X29 or Arm64Register.X31:
                            scratch[sd] = (n.Op1Reg, n.Mnemonic == Arm64Mnemonic.ADD ? n.Op2Imm : -n.Op2Imm);
                            break;
                        case Arm64Mnemonic.LDR or Arm64Mnemonic.LDUR when n.Op1Kind == Arm64OperandKind.Memory:
                        {
                            // a register's own adrp page + offset: a constant (GOT) slot
                            IOperand? source = Gpr(n.MemBase) is { } mb && CalleeSaved(mb) && written.TryGetValue(Key(new Register(null, register(n.MemBase))), out var basePage)
                                               && basePage.Item2 is Immediate bp && !n.MemIsPreIndexed
                                ? new MemoryOperand(addend: bp.Value + n.MemOffset) : Memory(n);
                            if (source == null) { why = "a fix-up loads through an unknown or escaping address"; return null; }
                            if (dst is { } ld && !CalleeSaved(ld)) { why = "a fix-up loads into a scratch register"; return null; }
                            Write(new Register(null, register(n.Op0Reg)), source);
                            break;
                        }
                        case Arm64Mnemonic.STR or Arm64Mnemonic.STUR when n.Op1Kind == Arm64OperandKind.Memory:
                        {
                            if (Memory(n) is not { } slot || Read(n.Op0Reg) is not { } value) { why = "a fix-up stores to an unknown slot"; return null; }
                            Write(slot, value);
                            break;
                        }
                        default:
                            why = $"fix-up {Canonical(n)}"; return null;
                    }
                }
                return written;
            }
            var maps = new Dictionary<ulong, Dictionary<string, (IOperand Location, IOperand Value)>>();
            foreach (var pad in group.Select(s => s.LandingPad).Distinct())
            {
                if (Evaluate(pads[pad], out var why) is not { } map) return why;
                maps[pad] = map;
            }
            var locations = maps.Values.SelectMany(m => m.Values.Select(v => v.Location)).GroupBy(Key).Select(g => g.First()).ToList();
            if (locations.Count == 0) return "no location";
            shadows = [];
            foreach (var location in locations) shadows.Add((location, -0x100000 - 0x10 * shadowCount++));
            stores = [];
            foreach (var site in group)
                for (var a = site.Start; a < site.Start + site.Length; a += 4)
                    if (Ins(a) is { } n && Throws(n))
                    {
                        var list = shadows.Select(sh => (sh.Item2, maps[site.LandingPad].TryGetValue(Key(sh.Item1), out var w) ? w.Value : sh.Item1)).ToList();
                        var pushed = depth.GetValueOrDefault(a);
                        if (pushed != 0)
                        {
                            if (list.Any(st => st.Item2 is StackOffset) || shadows.Any(sh => sh.Item1 is StackOffset))
                                return "an sp-relative fix-up at a call with pushed stack arguments";
                            // the lift names sp-relative slots from the current depth: the same shadow slot from a pushed one
                            list = list.Select(st => (unchecked((int)(st.Item1 - pushed)), st.Item2)).ToList();
                        }
                        stores[a] = list;
                    }
            return null;
        }

        // one region from a group of call sites (all of one catch); null when formed (added to regions)
        string? Form(List<NativeExceptionHandlers.CallSite> group, NativeGraph graph, bool perPad)
        {
            var start = group.Min(s => s.Start);
            var stop = group.Max(s => s.Start + s.Length);
            var first = pads[group.First().LandingPad];
            var (catchAt, exception, cont, beginAt) = first;
            // every pad of the region must rebuild the same handler state (no fix-ups, or the same ones): the handler path then
            // runs one representative pad's fix-ups, exactly what every pad runs
            var restores = group.Select(s => pads[s.LandingPad].Restore).Distinct().ToList();
            List<(IOperand, int)>? shadows = null;
            Dictionary<ulong, List<(int, IOperand)>>? stores = null;
            if (restores.Count > 1)
            {
                // the handler state at the throw, per call site: shadow slots (ShadowFixUps)
                var why = ShadowFixUps(group, out shadows, out stores);
                if (why != null)
                    return $"Native exception handlers: the pads of catch 0x{catchAt:X} restore its state in {restores.Count} ways ({string.Join(" | ", restores.Select(r => r == "" ? "none" : r))}); {why}";
                first = first with { Restore = "" };
            }
            var region = new Region(regions.Count, start, stop, catchAt, cont, exception, beginAt)
                { HandlerEntry = first.Restore == "" ? catchAt : first.Body, Shadows = shadows, ShadowStores = stores };
            var path = new HashSet<int>();
            if (perPad)
            {
                // a handler of its own, at the representative pad: [fix-ups], caught, jump CONT - the shared catch block's
                // begin_catch/load/end_catch, without any scheduled frame address it may also compute (then refused)
                if (catchAt != beginAt) return $"Native exception handlers: catch 0x{catchAt:X} shared by separate regions computes frame addresses";
                var padAt = group.First().LandingPad;
                var via = first.Restore == "" ? padAt : first.Branch;
                if (regions.Any(r => r.HandlerVia == via || r.HandlerEntry == (first.Restore == "" ? padAt : first.Body)))
                    return $"Native exception handlers: catch 0x{catchAt:X} regions share their pad";
                region = region with { HandlerEntry = first.Restore == "" ? padAt : first.Body, HandlerVia = via };
                for (var a = region.HandlerEntry; a <= via; a += 4) path.Add(at[a]);
            }
            else
            {
                if (region.HandlerEntry != catchAt)
                    for (var a = first.Body; a <= first.Branch; a += 4) path.Add(at[a]);
                for (var a = catchAt; a <= beginAt + 8; a += 4) path.Add(at[a]);
            }
            var members = new HashSet<int>();
            var problem = perPad ? "clusters" : SpanRegion(ref region, members);
            if (problem != null)
            {
                var fallback = DominatorRegion(ref region, group, graph, members);
                if (fallback != null)
                    return $"Native exception handlers: span 0x{start:X}-0x{stop:X} {problem}; as a block set: {fallback}";
            }
            regions.Add(region);
            paths[region.Id] = path;
            memberSets[region.Id] = members;
            return null;
        }

        // the span [Start, End): nothing else may unwind from inside it, and one entry point
        string? SpanRegion(ref Region region, HashSet<int> members)
        {
            var (start, stop, catchAt, cont) = (region.Start, region.End, region.Catch, region.Continuation);
            // nothing else may unwind from inside the span: a call site with another pad (nesting) or none (propagates)
            if (sites.Any(s => s.Start < stop && s.Start + s.Length > start
                               && (s.LandingPad == 0 || pads[s.LandingPad].Catch != catchAt)))
                return "mixes handlers (nested or partly unprotected)";
            if (!at.ContainsKey(start) || !at.ContainsKey(stop))
                return "does not start/end on an instruction";
            if (catchAt >= start && catchAt < stop || cont >= start && cont < stop)
                return $"holds its own catch 0x{catchAt:X}";
            // where control ENTERS the span: a rotated loop (foreach) jumps into its MoveNext test near the end, not to the span's
            // first instruction. One entry point only (CIL enters a try at its first instruction; the layout puts this block first).
            var entries = new HashSet<ulong>();
            foreach (var n in insns)
            {
                if (n.Address >= start && n.Address < stop) continue;
                if (NativeGraph.Target(n) is { } t && t >= start && t < stop) entries.Add(t);
            }
            // (2026-12-02) and a resolved jump table's targets (br x10 into each switch case: one try per case's identical catch)
            if (switches != null)
                foreach (var (index, targets) in switches)
                    if (insns[index].Address < start || insns[index].Address >= stop)
                        foreach (var t in targets)
                            if (t >= start && t < stop) entries.Add(t);
            if (Ins(start - 4) is { } before && NativeGraph.FallsThrough(before))
                entries.Add(start);
            if (entries.Count > 1)
            {
                // the C++ try often encloses the method's own metadata-init guard (`tbnz flag, BODY; bl init; ...; BODY:`), so control
                // enters both at the guard and at BODY. If nothing before the last entry can throw (only quiet calls), the try starts
                // at that join: the guard runs outside it, exactly as nothing in it could have unwound.
                var join = entries.Max();
                var prefix = insns.Where(n => n.Address >= start && n.Address < join).ToList();
                if (prefix.Any(n => n.Mnemonic == Arm64Mnemonic.BLR || n.Mnemonic == Arm64Mnemonic.BL && !quiet.Contains(n.BranchTarget)))
                    return $"has {entries.Count} entry points ({string.Join(",", entries.Select(e => "0x" + e.ToString("X")))})";
                region = region with { Start = join };
                entries = [join];
            }
            region = region with { Entry = entries.Count == 1 ? entries.First() : region.Start };
            for (var a = region.Start; a < region.End; a += 4) members.Add(at[a]);
            return null;
        }

        // (BDSP 2026-12-02) The C++ try as a block set: clang lays out a protected region's blocks freely, so its call sites need
        // not be one contiguous span (a cast-failure throw placed after the epilogue, the finally body between loop blocks), and
        // the span's first call site need not be where control enters (a foreach's MoveNext interface dispatch starts in the
        // middle of an inlined lookup loop). Exact equivalent: E = the nearest common dominator of the region's throwing calls,
        // the region = E plus every instruction on a path from E to one of those calls that does not pass E again. That set is
        // entered only at E (any outside predecessor of a member other than E would give a path to a call that avoids E). It
        // must hold no other throwing call (another pad, or none: those propagate) and no landing-pad or catch code, except a
        // formed region nested whole (its try, entered inside this set, and its handler path); the instructions in it that are
        // not calls cannot throw, so whether they are inside the try does not change what is caught.
        string? DominatorRegion(ref Region region, List<NativeExceptionHandlers.CallSite> group, NativeGraph g, HashSet<int> members)
        {
            members.Clear();
            bool Covered(ulong address) => group.Any(s => address >= s.Start && address < s.Start + s.Length);
            var calls = Enumerable.Range(0, insns.Count).Where(i => Throws(insns[i]) && Covered(insns[i].Address)).ToList();
            if (calls.Count == 0) return "no throwing call";
            if (calls.Any(c => !g.Reachable[c])) return "a protected call is unreachable";
            var e = calls.Aggregate(g.CommonDominator);
            // pull E back over the straight-line scratch work before it (loads into caller-saved registers, compares): the try
            // then never begins inside an idiom the lifter recognises as a whole (an inlined interface lookup `ldr x8, [obj];
            // ldr x1, [iface]; ldrh w9, [x8, #0x126]; cbz x9`). Nothing that survives a call (callee-saved registers, memory) is
            // taken in: the handler may read it, and it must see it as defined before the try
            while (e > 0 && Scratch(insns[e - 1]) && g.Reachable[e - 1]
                   && g.Successors[e - 1] is [var only] && only == e && g.Predecessors[e] is [var single] && single == e - 1)
                e--;
            members.Add(e);
            var work = new Stack<int>(calls);
            while (work.Count > 0)
            {
                var x = work.Pop();
                members.Add(x);
                if (x == e) continue;
                foreach (var p in g.Predecessors[x])
                    if (g.Reachable[p] && !members.Contains(p)) { members.Add(p); work.Push(p); }
            }
            // formed regions inside: taken in whole, their handler paths too
            var nested = new List<Region>();
            for (var grown = true; grown;)
            {
                grown = false;
                foreach (var r in regions)
                    if (!nested.Contains(r) && memberSets[r.Id].Overlaps(members))
                    {
                        if (!members.Contains(at[r.Entry]) || !g.Dominates(e, at[r.Entry]))
                            return $"overlaps the region at 0x{r.Entry:X}";
                        nested.Add(r);
                        members.UnionWith(memberSets[r.Id]);
                        members.UnionWith(paths[r.Id]);
                        grown = true;
                    }
            }
            bool InNested(int m) => nested.Any(r => memberSets[r.Id].Contains(m) || paths[r.Id].Contains(m));
            foreach (var m in members)
            {
                var n = insns[m];
                if (Throws(n) && !Covered(n.Address) && !InNested(m))
                    return $"mixes handlers (call 0x{n.Address:X} not protected by this catch)";
                if (n.Mnemonic == Arm64Mnemonic.BR && !(switches?.ContainsKey(m) ?? false)) return $"indirect jump 0x{n.Address:X}";
                if (!InNested(m) && pads.Any(p => p.Key == n.Address || p.Value.Catch <= n.Address && n.Address <= p.Value.Begin + 8
                                                  || p.Value.Body <= n.Address && n.Address <= p.Value.Branch))
                    return $"holds handler code 0x{n.Address:X}";
            }
            var intervals = new List<(ulong Start, ulong End)>();
            foreach (var m in members.OrderBy(m => m))
                if (intervals.Count > 0 && intervals[^1].End == insns[m].Address) intervals[^1] = (intervals[^1].Start, insns[m].Address + 4);
                else intervals.Add((insns[m].Address, insns[m].Address + 4));
            region = region with { Members = intervals, Entry = insns[e].Address };
            if (region.Contains(region.Catch) || region.Contains(region.Continuation) || region.Contains(region.HandlerEntry))
                return $"holds its own catch 0x{region.Catch:X}";
            return null;
        }

        // a group's throwing calls split where only other throwing calls connect them (each cluster's call sites)
        List<List<NativeExceptionHandlers.CallSite>>? Clusters(List<NativeExceptionHandlers.CallSite> group, NativeGraph g)
        {
            bool Covered(ulong address) => group.Any(s => address >= s.Start && address < s.Start + s.Length);
            var calls = Enumerable.Range(0, insns.Count).Where(i => Throws(insns[i]) && Covered(insns[i].Address)).ToList();
            if (calls.Count < 2 || calls.Any(c => !g.Reachable[c])) return null;
            bool Blocked(int i) => Throws(insns[i]) && !Covered(insns[i].Address) && !regions.Any(r => memberSets[r.Id].Contains(i));
            var cluster = calls.ToDictionary(c => c, c => c);
            int Find(int c) => cluster[c] == c ? c : cluster[c] = Find(cluster[c]);
            foreach (var c in calls)
            {
                var seen = new HashSet<int> { c };
                var work = new Stack<int>(g.Successors[c]);
                while (work.Count > 0)
                {
                    var x = work.Pop();
                    if (!seen.Add(x) || Blocked(x)) continue;
                    if (cluster.ContainsKey(x)) cluster[Find(x)] = Find(c);
                    foreach (var s in g.Successors[x]) work.Push(s);
                }
            }
            return calls.GroupBy(Find).Select(k => group.Where(s => k.Any(c => insns[c].Address >= s.Start && insns[c].Address < s.Start + s.Length)).ToList())
                .Where(l => l.Count > 0).ToList();
        }

        var plan = new Plan();
        plan.Regions.AddRange(regions);
        // markers at one entry: the enclosing region's first
        int Depth(Region r) { var d = 0; for (var p = r.Parent; p >= 0; p = regions.First(x => x.Id == p).Parent) d++; return d; }
        foreach (var region in regions.OrderBy(Depth))
        {
            var flag = new Register(null, "EHT" + region.Id);
            if (!plan.Prefix.TryGetValue(region.Entry, out var prefix)) plan.Prefix[region.Entry] = prefix = [];
            prefix.Add(new Instruction(0, OpCode.Call, new StringLiteral(TryMarker), flag, new Immediate(region.Id)));
            prefix.Add(new Instruction(0, OpCode.ConditionalJump, new Immediate(unchecked((long)region.HandlerEntry)), flag));
            var caught = new List<Instruction>
            {
                new(0, OpCode.Call, new StringLiteral(CaughtMarker), new Register(null, region.ExceptionRegister), new Immediate(region.Id)),
                new(0, OpCode.Jump, new Immediate(unchecked((long)region.Continuation))),
            };
            if (region.Shadows is { } shadows)
            {
                // shadows: set at the entry (before the markers), stored before each protected call, copied back by the handler
                var temp = new Register(null, "EHS" + region.Id);
                List<Instruction> Store(int slot, IOperand value) => value is Register or Immediate
                    ? [new Instruction(0, OpCode.Move, new StackOffset(slot), value)]
                    : [new Instruction(0, OpCode.Move, temp, value), new Instruction(0, OpCode.Move, new StackOffset(slot), temp)];
                // the entry value is never seen (every protected throwing call stores first): the location itself when the code
                // before the try writes it, else 0 (a callee-saved register first written inside the try would be an unassigned
                // read; a 0 into a byref or struct local would not be one of its values)
                bool WrittenBefore(IOperand location) => location switch
                {
                    Register { Name: var name } => RegisterWrittenBefore(name),
                    // a frame slot: a store to it (str/stur/stp at its sp- or x29-relative offset)
                    StackOffset so => SlotWrittenBefore(Arm64Register.X31, so.Offset),
                    MemoryOperand { Base: Register { Name: "X29" } } m => SlotWrittenBefore(Arm64Register.X29, m.Addend),
                    _ => false,
                };
                bool SlotWrittenBefore(Arm64Register frame, long offset) => insns.Any(n => n.Address < region.Entry
                    && n.Mnemonic.ToString().StartsWith("ST") && n.MemBase == frame && n.MemIndexMode == Arm64MemoryIndexMode.Offset
                    && (n.MemOffset == offset || n.Mnemonic.ToString().StartsWith("STP") && n.MemOffset + (n.Op0Reg is >= Arm64Register.X0 and <= Arm64Register.X30 ? 8 : 4) == offset));
                bool RegisterWrittenBefore(string name) => insns.Any(n => n.Address < region.Entry
                    && !n.Mnemonic.ToString().StartsWith("ST") && n.Mnemonic is not (Arm64Mnemonic.CMP or Arm64Mnemonic.CMN or Arm64Mnemonic.TST
                        or Arm64Mnemonic.FCMP or Arm64Mnemonic.B or Arm64Mnemonic.BL or Arm64Mnemonic.BLR or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ
                        or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ or Arm64Mnemonic.RET)
                    && (n.Op0Reg != Arm64Register.INVALID && register(n.Op0Reg) == name
                        || n.Mnemonic.ToString().StartsWith("LDP") && n.Op1Reg != Arm64Register.INVALID && register(n.Op1Reg) == name));
                prefix.InsertRange(0, shadows.SelectMany(sh => Store(sh.Slot, WrittenBefore(sh.Location) ? sh.Location : new Immediate(0))));
                foreach (var (call, list) in region.ShadowStores!)
                {
                    if (!plan.Prefix.TryGetValue(call, out var before)) plan.Prefix[call] = before = [];
                    before.AddRange(list.SelectMany(st => Store(st.Slot, st.Value)));
                }
                var back = new List<Instruction>();
                foreach (var (location, slot) in shadows)
                    if (location is Register)
                        back.Add(new Instruction(0, OpCode.Move, location, new StackOffset(slot)));
                    else
                    {
                        back.Add(new Instruction(0, OpCode.Move, temp, new StackOffset(slot)));
                        back.Add(new Instruction(0, OpCode.Move, location, temp));
                    }
                caught.InsertRange(1, back);
            }
            var representative = pads.Values.FirstOrDefault(p => p.Body == region.HandlerEntry && p.Restore != "");
            // the handler path enters at the representative pad: its fix-ups stay, its unwinder moves and selector test go
            if (representative != null)
                foreach (var address in representative.Erase) plan.Replace[address] = [new Instruction(0, OpCode.Nop)];
            if (region.HandlerVia != 0)
            {
                // a handler of its own at the pad (one catch block, several regions): caught + jump CONT replace the selector
                // branch (after fix-ups) or the pad's first instruction
                plan.Replace[region.HandlerVia] = caught;
                continue;
            }
            // its selector branch becomes the jump into the catch block
            if (representative != null)
                plan.Replace[representative.Branch] = [new Instruction(0, OpCode.Jump, new Immediate(unchecked((long)region.Catch)))];
            var beginCall = region.Begin != 0 ? region.Begin : region.Catch;
            plan.Replace[beginCall] = caught;
            if (pads.Values.FirstOrDefault(p => p.Catch == region.Catch && p.Typed != null) == null)
            {
                plan.Replace[beginCall + 4] = [new Instruction(0, OpCode.Nop)];
                plan.Replace[beginCall + 8] = [new Instruction(0, OpCode.Nop)];
            }
        }
        // typed catches: their test and rethrow, once per catch block
        foreach (var typed in pads.Values.Where(p => p.Typed != null && regions.Any(r => r.Catch == p.Catch)).GroupBy(p => p.Catch).Select(g => g.First().Typed!))
            foreach (var (address, replacement) in typed)
                plan.Replace[address] = replacement;
        return plan;
    }

    // The handler sees the state at its span's ENTRY (one exceptional edge from the marker). Sound only if no register or frame
    // slot the handler path reads before writing is redefined inside the span (the real value at the throwing call could differ).
    // Address-taken frame slots (lockTaken passed by ref to Monitor.Enter) stay IL locals and are not SSA-renamed. Run on the raw
    // CFG, before stack/SSA recovery: operands are still native registers and sp/x29-relative slots.
    public static void CheckEntryState(MethodAnalysisContext method)
    {
        if (method.NativeTryRegions is not { Count: > 0 } regions || method.ControlFlowGraph is not { } cfg) return;
        // frame slots: the lifter gives sp-relative accesses as stack[k] (StackOffset) and the frame pointer as
        // `Move X29, &stack[K]`, so [x29+o] is the slot stack[K+o]
        long? frame = null;
        foreach (var i in cfg.Instructions)
            if (i is { OpCode: OpCode.Move, Operands: [Register { Name: "X29" }, AddressOf { Target: StackOffset k }] }) { frame = k.Offset; break; }
        string? Var(IOperand operand) => operand switch
        {
            Register r => r.Name,
            StackOffset o => "S+" + o.Offset,
            MemoryOperand { Base: Register { Name: "X29" }, Index: null } m when frame is { } f => "S+" + (m.Addend + f),
            MemoryOperand { Base: Register { Name: "SP" }, Index: null } m => "S+" + m.Addend,
            _ => null,
        };
        // frame slots whose address is taken anywhere: a call may write them through it
        var escaped = new HashSet<string>();
        foreach (var i in cfg.Instructions)
            foreach (var operand in i.Operands)
                if (operand is AddressOf { Target: StackOffset o } && !(i.Operands[0] is Register { Name: "X29" }))
                    escaped.Add("S+" + o.Offset);
        void Reads(IOperand operand, HashSet<string> into)
        {
            if (Var(operand) is { } v) into.Add(v);
            if (operand is MemoryOperand m)
            {
                if (m.Base is Register b) into.Add(b.Name);
                if (m.Index is Register x) into.Add(x.Name);
            }
        }
        int DestinationIndex(Instruction i)
        {
            if (i.Destination is not { } d) return -1;
            for (var n = 0; n < i.Operands.Count; n++) if (Equals(i.Operands[n], d)) return n;
            return -1;
        }
        // per block: upward-exposed uses and definitions
        var use = new Dictionary<Graphs.Block, HashSet<string>>();
        var def = new Dictionary<Graphs.Block, HashSet<string>>();
        foreach (var block in cfg.Blocks) UseDef(block);
        void UseDef(Graphs.Block block)
        {
            var u = new HashSet<string>(); var d = new HashSet<string>();
            foreach (var i in block.Instructions)
            {
                var dest = DestinationIndex(i);
                var reads = new HashSet<string>();
                for (var n = 0; n < i.Operands.Count; n++)
                {
                    if (n == dest)
                    {
                        // a store's address registers are read; the slot/register itself is written
                        if (i.Operands[n] is MemoryOperand m) { if (m.Base is Register b) reads.Add(b.Name); if (m.Index is Register x) reads.Add(x.Name); }
                        continue;
                    }
                    Reads(i.Operands[n], reads);
                }
                foreach (var r in reads) if (!d.Contains(r)) u.Add(r);
                if (dest >= 0 && Var(i.Operands[dest]) is { } w) d.Add(w);
            }
            use[block] = u; def[block] = d;
        }
        // a block ending in a call to il2cpp's raise helper has no real successor (the fall-through is the next block of code,
        // often a pad: its reads are not the handler's)
        var raises = Raises(method);
        bool Raising(Graphs.Block b) => b.Instructions.LastOrDefault(i => i.OpCode != OpCode.Nop) is { OpCode: OpCode.Call or OpCode.CallVoid } call
            && call.Operands.FirstOrDefault() is Immediate { Value: var target } && raises.Contains(unchecked((ulong)target));
        var liveIn = cfg.Blocks.ToDictionary(b => b, b => new HashSet<string>(use[b]));
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var block in cfg.Blocks)
            {
                var outSet = new HashSet<string>();
                if (!Raising(block))
                    foreach (var next in block.Successors) outSet.UnionWith(liveIn[next]);
                outSet.ExceptWith(def[block]);
                outSet.UnionWith(use[block]);
                if (!outSet.SetEquals(liveIn[block])) { liveIn[block] = outSet; changed = true; }
            }
        }
        // (2026-12-02) What the handler path reads before writing, on its feasible paths only: the caught exception object is
        // never null, so a test of its register for null (cbz/cbnz on it, as the shared finally code does to choose between
        // rethrow and the normal exit) takes one way only until that register is written again. Liveness over (block, the
        // register still holds the caught object) pairs reached from the handler.
        HashSet<string> HandlerReads(Graphs.Block handler, string exception)
        {
            List<Graphs.Block> Next(Graphs.Block b, bool caught)
            {
                if (Raising(b)) return [];
                if (!caught) return b.Successors;
                var real = b.Instructions.Where(i => i.OpCode != OpCode.Nop).ToList();
                if (real.Count < 2 || real[^1] is not { OpCode: OpCode.ConditionalJump } jump || jump.Operands.Count < 2) return b.Successors;
                var negated = real[^2] is { OpCode: OpCode.Not } not && Equals(not.Operands[0], jump.Operands[1]) && Equals(not.Operands[1], jump.Operands[1]);
                var testAt = real.Count - (negated ? 3 : 2);
                if (testAt < 0 || real[testAt] is not { OpCode: OpCode.CheckEqual, Operands: [var flag, Register { Name: var tested }, Immediate { Value: 0 }] }
                    || !Equals(flag, jump.Operands[1]) || tested != exception)
                    return b.Successors;
                var target = jump.Operands[0] switch
                {
                    Instruction t => b.Successors.FirstOrDefault(x => x.Instructions.Contains(t)),
                    Graphs.Block t => t,
                    _ => null,
                };
                if (target == null || b.Successors.Count != 2) return b.Successors;
                // cbz: the jump needs the object to be null; cbnz (negated): it is always taken
                return negated ? [target] : b.Successors.Where(x => !ReferenceEquals(x, target)).ToList();
            }
            var states = new List<(Graphs.Block Block, bool Caught)>();
            var index = new Dictionary<(Graphs.Block, bool), int>();
            var edges = new List<List<int>>();
            int Visit(Graphs.Block b, bool caught)
            {
                if (index.TryGetValue((b, caught), out var i)) return i;
                i = states.Count; index[(b, caught)] = i; states.Add((b, caught)); edges.Add([]);
                return i;
            }
            Visit(handler, true);
            for (var i = 0; i < states.Count; i++)
            {
                var (b, caught) = states[i];
                // the handler block itself defines the register (the caught marker); any other write ends the knowledge
                var after = caught && (ReferenceEquals(b, handler) || !def[b].Contains(exception));
                foreach (var next in Next(b, after)) edges[i].Add(Visit(next, after));
            }
            var live = states.Select(st => new HashSet<string>(use[st.Block])).ToList();
            for (var changed = true; changed;)
            {
                changed = false;
                for (var i = states.Count - 1; i >= 0; i--)
                {
                    var outSet = new HashSet<string>();
                    foreach (var j in edges[i]) outSet.UnionWith(live[j]);
                    outSet.ExceptWith(def[states[i].Block]);
                    outSet.UnionWith(use[states[i].Block]);
                    if (!outSet.SetEquals(live[i])) { live[i] = outSet; changed = true; }
                }
            }
            return live[0];
        }

        for (var regionIndex = 0; regionIndex < regions.Count; regionIndex++)
        {
            var region = regions[regionIndex];
            var handler = cfg.Blocks.FirstOrDefault(b => b.Instructions.Any(i => IsMarker(i, CaughtMarker) && MarkerId(i) == region.Id))
                ?? throw new DecompilerException($"Native exception handlers: catch block of span 0x{region.Start:X} not in the CFG");
            // the handler path starts at the representative pad when the pads rebuild state first: its fix-ups read too
            if (region.HandlerEntry != region.Catch)
            {
                // the try marker's branch target (planned instructions carry no native address)
                var jump = cfg.Blocks.SelectMany(b => b.Instructions).FirstOrDefault(i => i.OpCode == OpCode.ConditionalJump
                    && i.Operands.Count >= 2 && i.Operands[1] is Register { Name: var flag } && flag == "EHT" + region.Id);
                handler = jump?.Operands[0] switch
                {
                    Instruction target => cfg.Blocks.FirstOrDefault(b => b.Instructions.Contains(target)),
                    Graphs.Block block => block,
                    _ => null,
                } ?? throw new DecompilerException($"Native exception handlers: handler path of span 0x{region.Start:X} not in the CFG");
            }
            var redefined = new HashSet<string>();
            foreach (var i in cfg.Blocks.SelectMany(b => b.Instructions).Where(i => region.Contains(i.NativeAddress)))
            {
                var dest = DestinationIndex(i);
                if (dest >= 0 && Var(i.Operands[dest]) is { } w) redefined.Add(w);
            }
            // only values that survive a throwing call can matter: callee-saved registers and frame slots. A landing pad receives
            // x0/x1 from the unwinder and nothing else; caller-saved registers are garbage there (their "liveness" here is the raw
            // x0..x7 argument lists every unresolved call carries before analysis).
            static bool Survives(string v) => v.StartsWith("S+")
                || v is "X19" or "X20" or "X21" or "X22" or "X23" or "X24" or "X25" or "X26" or "X27" or "X28" or "X29"
                || v.Length >= 2 && (v[0] is 'D' or 'V' or 'S' or 'Q') && int.TryParse(v[1..], out var n) && n is >= 8 and <= 15;
            // (2026-12-02) shadows the handler path never reads after copying them back: their stores and copies go (a constant-
            // slot load stored to a shadow would only hide the metadata it names)
            // the handler's own blocks end at its jump to the continuation (the caught marker, a call, ends a block first)
            var handlerEnd = handler;
            for (var hops = 0; hops < 4 && handlerEnd.Instructions.LastOrDefault(x => x.OpCode != OpCode.Nop)?.OpCode != OpCode.Jump
                                && handlerEnd.Successors is [var onward]; hops++) handlerEnd = onward;
            if (region.Shadows is { } shadowed && handlerEnd.Successors is [var continuation]
                && handlerEnd.Instructions.LastOrDefault(x => x.OpCode != OpCode.Nop)?.OpCode == OpCode.Jump)
            {
                var after = HandlerReads(continuation, region.ExceptionRegister);
                var dead = shadowed.Where(sh => Var(sh.Location) is not { } v || !after.Contains(v)).ToList();
                if (dead.Count > 0)
                {
                    var deadSlots = dead.Select(sh => sh.Slot).ToHashSet();
                    var temp = "EHS" + region.Id;
                    foreach (var block in cfg.Blocks)
                    {
                        var changed = false;
                        for (var k = 0; k < block.Instructions.Count; k++)
                        {
                            var i = block.Instructions[k];
                            if (i.OpCode != OpCode.Move || !i.Operands.Any(o => o is StackOffset so && deadSlots.Contains(so.Offset))) continue;
                            // the store's temporary (Move EHSn, source) right before it; the copy-back's (Move location, EHSn) right after
                            if (i.Operands[0] is StackOffset && k > 0 && block.Instructions[k - 1] is { OpCode: OpCode.Move, Operands: [Register { Name: var t1 }, ..] } before && t1 == temp
                                && i.Operands[1] is Register { Name: var t2 } && t2 == temp)
                            { before.OpCode = OpCode.Nop; before.SetOperands(); }
                            if (i.Operands[0] is Register { Name: var t3 } && t3 == temp && k + 1 < block.Instructions.Count
                                && block.Instructions[k + 1] is { OpCode: OpCode.Move, Operands: [_, Register { Name: var t4 }] } next && t4 == temp)
                            {
                                if (next.Operands[0] is Register { Name: var copyTarget } && copyTarget != temp) next.SetOperands(next.Operands[0], new Immediate(0));
                                else { next.OpCode = OpCode.Nop; next.SetOperands(); }
                            }
                            // (gap-memory r20) the copy-back into a register: the handler path never reads it on a feasible path, but
                            // without a write there the span's ENTRY value flows on, along the infeasible "caught exception is null"
                            // exit of the shared finally code, into whatever the continuation reads (PokemonMaskController.Register:
                            // x21 held a GOT slot's address before the foreach, the continuation's int index phi took it). A 0 there
                            // is unobservable on every feasible path and ends that flow
                            // (any register the pad restores, redefined in the span or not: x22 held a class slot's address at the
                            // span's entry and the pad reloads the BaseEntity saved in the frame)
                            if (i.Operands[0] is Register { Name: var location } && location != temp
                                && i.Operands.Count == 2 && i.Operands[1] is StackOffset)
                            { i.SetOperands(i.Operands[0], new Immediate(0)); changed = true; continue; }
                            i.OpCode = OpCode.Nop; i.SetOperands();
                            changed = true;
                        }
                        if (changed) UseDef(block);
                    }
                    region = region with { Shadows = shadowed.Except(dead).ToList() is { Count: > 0 } live ? live : null };
                    regions[regionIndex] = region;
                }
            }
            var reads = HandlerReads(handler, region.ExceptionRegister);
            // registers: the handler would see a stale value - refuse
            var conflict = reads.Where(v => !v.StartsWith("S+") && redefined.Contains(v) && v != region.ExceptionRegister && Survives(v)).ToList();
            if (conflict.Count > 0)
            {
                // where the handler path reads it (the first reachable block that uses it before defining it)
                var seen = new HashSet<Graphs.Block> { handler };
                var queue = new Queue<Graphs.Block>(seen);
                var reader = "";
                while (queue.Count > 0 && reader == "")
                {
                    var b = queue.Dequeue();
                    if (use[b].Contains(conflict[0]))
                        reader = b.Instructions.Select(i => i.NativeAddress).FirstOrDefault(a => a != 0).ToString("X");
                    else if (!def[b].Contains(conflict[0]) && !Raising(b))
                        foreach (var next in b.Successors) if (seen.Add(next)) queue.Enqueue(next);
                }
                throw new DecompilerException($"Native exception handlers: span 0x{region.Start:X} redefines {string.Join(",", conflict)}, which its handler reads (at 0x{reader})");
            }
            // frame slots the handler reads that the span writes (directly, or through an escaped address - lockTaken given to
            // Monitor.Enter by ref): pass their addresses to the try marker, so no pass carries a value across it - the handler
            // re-reads the slot itself (an IL local: its real value at the throw)
            var slots = reads.Where(v => v.StartsWith("S+") && (redefined.Contains(v) || escaped.Contains(v)))
                // the shadow slots: stored before each protected call (planned instructions carry no native address)
                .Concat(region.Shadows?.Select(sh => "S+" + sh.Slot) ?? []).Distinct().OrderBy(v => v).ToList();
            if (slots.Count > 0)
            {
                var entry = cfg.Blocks.First(b => b.Instructions.Any(i => IsMarker(i, TryMarker) && MarkerId(i) == region.Id));
                var marker = entry.Instructions.First(i => IsMarker(i, TryMarker) && MarkerId(i) == region.Id);
                var at = entry.Instructions.IndexOf(marker);
                var operands = marker.Operands.ToList();
                for (var n = 0; n < slots.Count; n++)
                {
                    var address = new Register(null, $"EHA{region.Id}_{n}");
                    entry.Instructions.Insert(at++, new Instruction(marker.Index, OpCode.Move, address,
                        new AddressOf(new StackOffset(int.Parse(slots[n][2..])))));
                    operands.Add(address);
                }
                marker.SetOperands(operands);
            }
        }
    }

    // (2026-12-04 gap-boot) a local of a shadow slot (ShadowFixUps' frame slots at -0x100000 and below)
    public static bool IsShadowSlot(LocalVariable local) => ShadowSlotOffset(local.Register.Name) is <= -0x100000;

    private static long? ShadowSlotOffset(string name)
    {
        if (!name.StartsWith("stack_", StringComparison.Ordinal)) return null;
        var text = name[6..];
        var negative = text.StartsWith('-');
        if (negative) text = text[1..];
        if (!long.TryParse(text, System.Globalization.NumberStyles.HexNumber, null, out var value)) return null;
        return negative ? -value : value;
    }

    // after locals exist: the caught value is a managed exception (Il2CppExceptionWrapper.ex is Exception_t*)
    public static void TypeCaughtLocals(MethodAnalysisContext method)
    {
        if (method.NativeTryRegions is not { Count: > 0 } || method.ControlFlowGraph is not { } cfg) return;
        foreach (var i in cfg.Instructions)
            if (IsMarker(i, CaughtMarker) && i.Operands.Count >= 2 && i.Operands[1] is LocalVariable caught
                && (caught.Type == null || caught.Type.FullName is "System.Object" or "System.IntPtr" or "System.Int64" or "System.UInt64"))
                caught.Type = method.AppContext.SystemTypes.SystemExceptionType;
    }

    // the function's native control flow per instruction (calls fall through; landing pads are unreachable: only unwinding
    // enters them) and its dominators (Cooper-Harvey-Kennedy over the reverse postorder)
    private sealed class NativeGraph
    {
        public readonly List<int>[] Successors, Predecessors;
        public readonly bool[] Reachable;
        private readonly int[] _idom, _order;

        // (Disarm's BranchTarget is only defined for B/BL: CBZ/CBNZ carry the offset in Op1Imm, TBZ/TBNZ in Op2Imm)
        public static ulong? Target(Arm64Instruction n) => n.Mnemonic switch
        {
            Arm64Mnemonic.B => n.BranchTarget,
            Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ => unchecked((ulong)((long)n.Address + n.Op1Imm)),
            Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ => unchecked((ulong)((long)n.Address + n.Op2Imm)),
            _ => null,
        };

        public static bool FallsThrough(Arm64Instruction n)
            => !(n.Mnemonic is Arm64Mnemonic.RET or Arm64Mnemonic.BR
                 || n.Mnemonic == Arm64Mnemonic.B && n.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL);

        public NativeGraph(List<Arm64Instruction> insns, Dictionary<ulong, int> at, IReadOnlyDictionary<int, ulong[]>? switches,
            List<(int From, int To)>? extra = null, Dictionary<int, int>? overrides = null, HashSet<ulong>? raises = null)
        {
            var n = insns.Count;
            Successors = new List<int>[n]; Predecessors = new List<int>[n];
            for (var i = 0; i < n; i++) { Successors[i] = []; Predecessors[i] = []; }
            for (var i = 0; i < n; i++)
            {
                if (Target(insns[i]) is { } t && at.TryGetValue(t, out var ti)) Successors[i].Add(ti);
                if (FallsThrough(insns[i]) && i + 1 < n && !Successors[i].Contains(i + 1)
                    && !(insns[i].Mnemonic == Arm64Mnemonic.BL && raises != null && raises.Contains(insns[i].BranchTarget)))
                    Successors[i].Add(i + 1);
                // a recovered jump table's targets (any other indirect jump keeps no successor: a region holding it is refused)
                if (insns[i].Mnemonic == Arm64Mnemonic.BR && switches != null && switches.TryGetValue(i, out var cases))
                    foreach (var c in cases.Distinct())
                        if (at.TryGetValue(c, out var ci) && !Successors[i].Contains(ci)) Successors[i].Add(ci);
                // a handler path's rewritten instruction (selector branch / pad -> catch block or continuation)
                if (overrides != null && overrides.TryGetValue(i, out var to)) Successors[i] = [to];
            }
            // the exceptional edges: try entry -> handler path
            if (extra != null)
                foreach (var (from, to) in extra)
                    if (!Successors[from].Contains(to)) Successors[from].Add(to);
            for (var i = 0; i < n; i++)
                foreach (var s in Successors[i]) Predecessors[s].Add(i);
            // reverse postorder from the function entry (iterative DFS)
            Reachable = new bool[n];
            var post = new List<int>();
            var stack = new Stack<(int Node, int Next)>();
            if (n > 0) { Reachable[0] = true; stack.Push((0, 0)); }
            while (stack.Count > 0)
            {
                var (node, next) = stack.Pop();
                if (next < Successors[node].Count)
                {
                    stack.Push((node, next + 1));
                    var s = Successors[node][next];
                    if (!Reachable[s]) { Reachable[s] = true; stack.Push((s, 0)); }
                }
                else post.Add(node);
            }
            post.Reverse();
            _order = new int[n];
            for (var i = 0; i < post.Count; i++) _order[post[i]] = i;
            _idom = Enumerable.Repeat(-1, n).ToArray();
            if (n == 0) return;
            _idom[0] = 0;
            for (var changed = true; changed;)
            {
                changed = false;
                foreach (var b in post.Skip(1))
                {
                    var best = -1;
                    foreach (var p in Predecessors[b])
                        if (Reachable[p] && _idom[p] >= 0) best = best < 0 ? p : Intersect(p, best);
                    if (best >= 0 && _idom[b] != best) { _idom[b] = best; changed = true; }
                }
            }
        }

        private int Intersect(int a, int b)
        {
            while (a != b)
            {
                while (_order[a] > _order[b]) a = _idom[a];
                while (_order[b] > _order[a]) b = _idom[b];
            }
            return a;
        }

        public int CommonDominator(int a, int b) => Intersect(a, b);

        public bool Dominates(int a, int b)
        {
            if (!Reachable[a] || !Reachable[b]) return false;
            for (var x = b; ; x = _idom[x])
            {
                if (x == a) return true;
                if (x == _idom[x]) return false;
            }
        }
    }

    public static bool IsMarker(Instruction instruction, string marker)
        => instruction is { OpCode: OpCode.Call, Operands: [StringLiteral { Value: var name }, ..] } && name == marker;

    public static int MarkerId(Instruction instruction)
        => instruction.Operands.Count >= 3 && instruction.Operands[2] is Immediate { Value: var id } ? (int)id : -1;
}
