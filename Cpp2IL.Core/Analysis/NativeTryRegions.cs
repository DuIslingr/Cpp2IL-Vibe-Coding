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
    public sealed record Region(int Id, ulong Start, ulong End, ulong Catch, ulong Continuation, string ExceptionRegister, ulong Begin = 0);

    public sealed class Plan
    {
        public readonly List<Region> Regions = [];
        // native address -> what to emit INSTEAD of the instruction there / BEFORE it
        public readonly Dictionary<ulong, List<Instruction>> Replace = [];
        public readonly Dictionary<ulong, List<Instruction>> Prefix = [];
    }

    // __cxa_begin_catch, __cxa_end_catch, _Unwind_Resume of this binary, then any runtime helpers that never throw a managed
    // exception (il2cpp_codegen_initialize_method): CPP2IL_EH_HELPERS="0xBEGIN,0xEND,0xRESUME[,0xQUIET...]"
    private static (ulong Begin, ulong End, ulong Resume)? Helpers()
    {
        var value = Environment.GetEnvironmentVariable("CPP2IL_EH_HELPERS");
        if (value == null) return null;
        var parts = value.Split(',').Select(p => Convert.ToUInt64(p.Trim(), 16)).ToArray();
        return parts.Length >= 3 ? (parts[0], parts[1], parts[2]) : null;
    }

    private static HashSet<ulong> Quiet()
        => (Environment.GetEnvironmentVariable("CPP2IL_EH_HELPERS") ?? "").Split(',').Skip(3)
            .Select(p => Convert.ToUInt64(p.Trim(), 16)).ToHashSet();

    public static bool Enabled => Helpers() != null;

    // null: the method has no landing pads. Throws DecompilerException for a shape this recovery does not prove.
    public static Plan? Build(MethodAnalysisContext method, List<Arm64Instruction> insns, Func<Arm64Register, string> register)
    {
        if (NativeExceptionHandlers.CallSites(method) is not { } sites) return null;
        if (Helpers() is not var (begin, end, resume)) throw new DecompilerException("Native exception handlers: helper addresses unknown");
        var at = insns.Select((n, i) => (n, i)).ToDictionary(p => p.n.Address, p => p.i);
        Arm64Instruction? Ins(ulong address) => at.TryGetValue(address, out var i) ? insns[i] : null;
        // call sites whose only calls go to helpers that cannot throw a managed exception (the method's metadata init, which the
        // native code keeps inside the C++ try scope): nothing can unwind from them - they shape no span
        var quiet = Quiet();
        bool Silent(NativeExceptionHandlers.CallSite site)
        {
            var calls = insns.Where(n => n.Address >= site.Start && n.Address < site.Start + site.Length
                                         && n.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR).ToList();
            return calls.Count > 0 && calls.All(n => n.Mnemonic == Arm64Mnemonic.BL && quiet.Contains(n.BranchTarget));
        }
        sites = sites.Where(s => !Silent(s)).ToList();

        // pad -> (catch block, exception register, continuation)
        var pads = new Dictionary<ulong, (ulong Catch, string Register, ulong Cont, ulong Begin)>();
        foreach (var pad in sites.Where(s => s.LandingPad != 0).Select(s => s.LandingPad).Distinct())
        {
            // (BDSP fork) the pad may first save the unwind pointer (mov xS, x0) or copy the selector (mov x8, x1; cmp w8, #1), with
            // such moves also scheduled between the compare and its branch. The pad itself is never emitted (the handler path
            // enters at the catch block), and these registers hold only the unwind pointer / selector, which the managed handler
            // never reads. Frame reloads or other work before the compare are still refused (the handler would see other values).
            var selector = Arm64Register.W1;
            var saved = new HashSet<Arm64Register> { Arm64Register.X0 };
            var cursor = pad;
            bool SaveOrCopy(Arm64Instruction? n)
            {
                if (n is not { Mnemonic: Arm64Mnemonic.MOV, Op1Kind: Arm64OperandKind.Register } m
                    || m.Op0Reg is < Arm64Register.X2 or > Arm64Register.X28) return false;
                if (m.Op1Reg == Arm64Register.X0) { saved.Add(m.Op0Reg); return true; }
                if (m.Op1Reg == Arm64Register.X1 && selector == Arm64Register.W1) { selector = Arm64Register.W0 + (m.Op0Reg - Arm64Register.X0); return true; }
                return false;
            }
            for (var skipped = 0; skipped < 3 && SaveOrCopy(Ins(cursor)); skipped++) cursor += 4;
            if (Ins(cursor) is not { Mnemonic: Arm64Mnemonic.CMP, Op1Kind: Arm64OperandKind.Immediate, Op1Imm: 1 } compare || compare.Op0Reg != selector)
                throw new DecompilerException($"Native exception handlers: landing pad 0x{pad:X} is not a managed catch (cleanup or unknown shape)");
            cursor += 4;
            for (var skipped = 0; skipped < 2 && SaveOrCopy(Ins(cursor)); skipped++) cursor += 4;
            if (Ins(cursor) is not { Mnemonic: Arm64Mnemonic.B } branch)
                throw new DecompilerException($"Native exception handlers: landing pad 0x{pad:X} is not a managed catch (cleanup or unknown shape)");
            ulong catchAt;
            if (branch.MnemonicConditionCode == Arm64ConditionCode.EQ) catchAt = branch.BranchTarget;
            else if (branch.MnemonicConditionCode == Arm64ConditionCode.NE) catchAt = cursor + 4;
            else throw new DecompilerException($"Native exception handlers: landing pad 0x{pad:X} selector branch");
            // the catch block may restore the unwind pointer first (mov x0, xS): the handler enters at the begin_catch call
            if (Ins(catchAt) is { Mnemonic: Arm64Mnemonic.MOV, Op0Reg: Arm64Register.X0, Op1Kind: Arm64OperandKind.Register } restore
                && saved.Contains(restore.Op1Reg) && restore.Op1Reg != Arm64Register.X0) catchAt += 4;
            // (BDSP fork) up to two frame-address computations scheduled before begin_catch (add x21, sp, #0x30 - used by the
            // handler's cleanup later): they stay in the handler, which still enters at catchAt
            var beginAt = catchAt;
            for (var scheduled = 0; scheduled < 2 && Ins(beginAt) is { Mnemonic: Arm64Mnemonic.ADD or Arm64Mnemonic.SUB,
                     Op1Kind: Arm64OperandKind.Register, Op2Kind: Arm64OperandKind.Immediate } frameAddress
                 && frameAddress.Op1Reg is Arm64Register.X31 or Arm64Register.X29
                 && frameAddress.Op0Reg is >= Arm64Register.X2 and <= Arm64Register.X28; scheduled++) beginAt += 4;
            if (Ins(beginAt) is not { Mnemonic: Arm64Mnemonic.BL } b || b.BranchTarget != begin
                || Ins(beginAt + 4) is not { Mnemonic: Arm64Mnemonic.LDR, Op0Kind: Arm64OperandKind.Register, Op1Kind: Arm64OperandKind.Memory,
                    MemBase: Arm64Register.X0, MemOffset: 0 } load
                || load.Op0Reg is < Arm64Register.X0 or > Arm64Register.X28 || load.MemIsPreIndexed
                || Ins(beginAt + 8) is not { Mnemonic: Arm64Mnemonic.BL } e || e.BranchTarget != end
                || Ins(beginAt + 12) == null)
                throw new DecompilerException($"Native exception handlers: catch block 0x{catchAt:X} is not begin_catch/load/end_catch");
            pads[pad] = (catchAt, register(load.Op0Reg), beginAt + 12, beginAt);
        }

        // regions: the call sites whose pads reach the same catch block, as one contiguous native span
        var regions = new List<Region>();
        foreach (var group in sites.Where(s => s.LandingPad != 0).GroupBy(s => pads[s.LandingPad].Catch).OrderBy(g => g.Min(s => s.Start)))
        {
            var start = group.Min(s => s.Start);
            var stop = group.Max(s => s.Start + s.Length);
            var (catchAt, exception, cont, beginAt) = pads[group.First().LandingPad];
            // nothing else may unwind from inside the span: a call site with another pad (nesting) or none (propagates)
            if (sites.Any(s => s.Start < stop && s.Start + s.Length > start
                               && (s.LandingPad == 0 || pads[s.LandingPad].Catch != catchAt)))
                throw new DecompilerException($"Native exception handlers: span 0x{start:X}-0x{stop:X} mixes handlers (nested or partly unprotected)");
            if (!at.ContainsKey(start) || !at.ContainsKey(stop))
                throw new DecompilerException($"Native exception handlers: span 0x{start:X}-0x{stop:X} does not start/end on an instruction");
            if (catchAt >= start && catchAt < stop || cont >= start && cont < stop)
                throw new DecompilerException($"Native exception handlers: catch 0x{catchAt:X} inside its own span");
            regions.Add(new Region(regions.Count, start, stop, catchAt, cont, exception, beginAt));
        }
        for (var i = 1; i < regions.Count; i++)
            if (regions[i].Start < regions[i - 1].End)
                throw new DecompilerException("Native exception handlers: overlapping spans");
        if (regions.Select(r => r.Catch).Distinct().Count() != regions.Count)
            throw new DecompilerException("Native exception handlers: one catch block for several spans");

        var plan = new Plan();
        plan.Regions.AddRange(regions);
        foreach (var region in regions)
        {
            // where control ENTERS the span: a rotated loop (foreach) jumps into its MoveNext test near the end, not to the span's
            // first instruction. One entry point only (CIL enters a try at its first instruction; the layout puts this block first).
            var entries = new HashSet<ulong>();
            foreach (var n in insns)
            {
                if (n.Address >= region.Start && n.Address < region.End) continue;
                // (Disarm's BranchTarget is only defined for B/BL: CBZ/CBNZ carry the offset in Op1Imm, TBZ/TBNZ in Op2Imm)
                ulong? target = n.Mnemonic switch
                {
                    Arm64Mnemonic.B => n.BranchTarget,
                    Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ => unchecked((ulong)((long)n.Address + n.Op1Imm)),
                    Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ => unchecked((ulong)((long)n.Address + n.Op2Imm)),
                    _ => null,
                };
                if (target is { } t && t >= region.Start && t < region.End) entries.Add(t);
            }
            if (Ins(region.Start - 4) is { } before
                && !(before.Mnemonic is Arm64Mnemonic.RET or Arm64Mnemonic.BR
                     || before.Mnemonic == Arm64Mnemonic.B && before.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL))
                entries.Add(region.Start);
            if (entries.Count > 1)
            {
                // the C++ try often encloses the method's own metadata-init guard (`tbnz flag, BODY; bl init; ...; BODY:`), so control
                // enters both at the guard and at BODY. If nothing before the last entry can throw (only quiet calls), the try starts
                // at that join: the guard runs outside it, exactly as nothing in it could have unwound.
                var join = entries.Max();
                var prefix = insns.Where(n => n.Address >= region.Start && n.Address < join).ToList();
                if (prefix.Any(n => n.Mnemonic == Arm64Mnemonic.BLR || n.Mnemonic == Arm64Mnemonic.BL && !quiet.Contains(n.BranchTarget)))
                    throw new DecompilerException($"Native exception handlers: span 0x{region.Start:X}-0x{region.End:X} has {entries.Count} entry points ({string.Join(",", entries.Select(e => "0x" + e.ToString("X")))})");
                var moved = region with { Start = join };
                plan.Regions[plan.Regions.IndexOf(region)] = moved;
                entries = [join];
            }
            var entryAt = entries.Count == 1 ? entries.First() : region.Start;
            var flag = new Register(null, "EHT" + region.Id);
            plan.Prefix[entryAt] =
            [
                new Instruction(0, OpCode.Call, new StringLiteral(TryMarker), flag, new Immediate(region.Id)),
                new Instruction(0, OpCode.ConditionalJump, new Immediate(unchecked((long)region.Catch)), flag),
            ];
            var beginCall = region.Begin != 0 ? region.Begin : region.Catch;
            plan.Replace[beginCall] =
            [
                new Instruction(0, OpCode.Call, new StringLiteral(CaughtMarker), new Register(null, region.ExceptionRegister), new Immediate(region.Id)),
                new Instruction(0, OpCode.Jump, new Immediate(unchecked((long)region.Continuation))),
            ];
            plan.Replace[beginCall + 4] = [new Instruction(0, OpCode.Nop)];
            plan.Replace[beginCall + 8] = [new Instruction(0, OpCode.Nop)];
        }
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
        foreach (var block in cfg.Blocks)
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
        var liveIn = cfg.Blocks.ToDictionary(b => b, b => new HashSet<string>(use[b]));
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var block in cfg.Blocks)
            {
                var outSet = new HashSet<string>();
                foreach (var next in block.Successors) outSet.UnionWith(liveIn[next]);
                outSet.ExceptWith(def[block]);
                outSet.UnionWith(use[block]);
                if (!outSet.SetEquals(liveIn[block])) { liveIn[block] = outSet; changed = true; }
            }
        }
        foreach (var region in regions)
        {
            var handler = cfg.Blocks.FirstOrDefault(b => b.Instructions.Any(i => IsMarker(i, CaughtMarker) && MarkerId(i) == region.Id))
                ?? throw new DecompilerException($"Native exception handlers: catch block of span 0x{region.Start:X} not in the CFG");
            var redefined = new HashSet<string>();
            foreach (var i in cfg.Blocks.SelectMany(b => b.Instructions).Where(i => i.NativeAddress >= region.Start && i.NativeAddress < region.End))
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
            // registers: the handler would see a stale value - refuse
            var conflict = liveIn[handler].Where(v => !v.StartsWith("S+") && redefined.Contains(v) && v != region.ExceptionRegister && Survives(v)).ToList();
            if (conflict.Count > 0)
                throw new DecompilerException($"Native exception handlers: span 0x{region.Start:X} redefines {string.Join(",", conflict)}, which its handler reads");
            // frame slots the handler reads that the span writes (directly, or through an escaped address - lockTaken given to
            // Monitor.Enter by ref): pass their addresses to the try marker, so no pass carries a value across it - the handler
            // re-reads the slot itself (an IL local: its real value at the throw)
            var slots = liveIn[handler].Where(v => v.StartsWith("S+") && (redefined.Contains(v) || escaped.Contains(v))).OrderBy(v => v).ToList();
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

    // after locals exist: the caught value is a managed exception (Il2CppExceptionWrapper.ex is Exception_t*)
    public static void TypeCaughtLocals(MethodAnalysisContext method)
    {
        if (method.NativeTryRegions is not { Count: > 0 } || method.ControlFlowGraph is not { } cfg) return;
        foreach (var i in cfg.Instructions)
            if (IsMarker(i, CaughtMarker) && i.Operands.Count >= 2 && i.Operands[1] is LocalVariable caught
                && (caught.Type == null || caught.Type.FullName is "System.Object" or "System.IntPtr" or "System.Int64" or "System.UInt64"))
                caught.Type = method.AppContext.SystemTypes.SystemExceptionType;
    }

    public static bool IsMarker(Instruction instruction, string marker)
        => instruction is { OpCode: OpCode.Call, Operands: [StringLiteral { Value: var name }, ..] } && name == marker;

    public static int MarkerId(Instruction instruction)
        => instruction.Operands.Count >= 3 && instruction.Operands[2] is Immediate { Value: var id } ? (int)id : -1;
}
