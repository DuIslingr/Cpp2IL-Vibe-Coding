using System;
using System.Collections.Generic;
using System.Linq;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// (BDSP genfix) Whether a register a native call returned something in still holds it where a later instruction reads it.
/// The IR cannot answer that after copy propagation: a value put back into the register (`ldr s1, [sp, #4]` of a spilled
/// lane, `mov v0.16b, v8.16b` of a callee-saved copy) is then the same local as before the call, under the register's name.
/// </summary>
public static class NativeRegisterFlow
{
    public enum State
    {
        /// <summary>The walk could not prove anything (unreadable code, too long, the reader is not reached).</summary>
        Unknown,
        /// <summary>On no path does anything write the register: the reader sees what the call returned.</summary>
        Intact,
        /// <summary>On every path something writes the register first: the reader sees that, not the call's result.</summary>
        Rewritten,
        /// <summary>Written on some paths only.</summary>
        Mixed,
    }

    private const int MaxVisited = 8192;

    /// <param name="word">The 4 instruction bytes at an address, or null.</param>
    /// <param name="call">The address of the call instruction.</param>
    /// <param name="reader">The address of the instruction that reads the register.</param>
    /// <param name="simd">V/Q/D/S/H/B&lt;number&gt;, else X/W&lt;number&gt;.</param>
    /// <remarks>Calls on the way change nothing here: a caller-saved register read after one was written again after it (else the
    /// compiler could not read it), and a call that never returns leads nowhere.</remarks>
    public static State Since(Func<ulong, byte[]?> word, ulong call, ulong reader, bool simd, int number)
    {
        if (call == 0 || reader == 0 || call % 4 != 0 || reader % 4 != 0) return State.Unknown;
        var visited = new HashSet<(ulong Address, bool Written)>();
        var pending = new Stack<(ulong Address, bool Written)>();
        var decoded = new Dictionary<ulong, Arm64Instruction?>();
        bool intact = false, rewritten = false;
        pending.Push((call + 4, false));
        while (pending.TryPop(out var at))
        {
            if (at.Address == call || !visited.Add(at)) continue;
            if (at.Address == reader) { if (at.Written) rewritten = true; else intact = true; }
            if (visited.Count > MaxVisited) return State.Unknown;
            if (!decoded.TryGetValue(at.Address, out var known)) decoded[at.Address] = known = Decode(word, at.Address);
            if (known is not { } native) return State.Unknown;
            if (native.Mnemonic is Arm64Mnemonic.RET or Arm64Mnemonic.BR or Arm64Mnemonic.BRK) continue;
            if (Writes(native, simd, number) is not { } writes) return State.Unknown;
            var written = at.Written || writes;
            if (BranchTarget(native) is { } target) pending.Push((target, written));
            if (native.Mnemonic != Arm64Mnemonic.B || native.MnemonicConditionCode is not (Arm64ConditionCode.NONE or Arm64ConditionCode.AL))
                pending.Push((at.Address + 4, written));
        }
        return (intact, rewritten) switch
        {
            (true, false) => State.Intact, (false, true) => State.Rewritten, (true, true) => State.Mixed, _ => State.Unknown,
        };
    }

    /// <summary>The one register of the bank the instruction reads as a value; null when it reads none, or several (then which of
    /// them an IR operand stands for is unknown).</summary>
    public static int? SingleSource(Arm64Instruction n, bool simd)
    {
        var mnemonic = n.Mnemonic.ToString();
        Arm64Register[] sources = mnemonic.StartsWith("ST")
            ? (mnemonic.StartsWith("STP") ? [n.Op0Reg, n.Op1Reg] : [n.Op0Reg])
            // compares and inserts read their first operand too: `fcmp s8, s0` compares two values, and s8 may be the copy of
            // the lane's pre-call value (PoketchAppColorChanger.OnUpdateControl compared the call's lane with itself)
            : mnemonic is "FCMP" or "FCMPE" or "FCCMP" or "FCCMPE" or "CMP" or "CMN" or "TST" or "CCMP" or "CCMN"
                or "BFM" or "BFI" or "BFXIL" or "MOVK" ? [n.Op0Reg, n.Op1Reg, n.Op2Reg, n.Op3Reg]
            : [n.Op1Reg, n.Op2Reg, n.Op3Reg];
        var numbers = sources.Select(register => Number(register, simd)).Where(number => number != null).Distinct().ToList();
        return numbers.Count == 1 ? numbers[0] : null;
    }

    private static int? Number(Arm64Register register, bool simd)
    {
        var name = register.ToString();
        return name.Length >= 2 && (simd ? name[0] is 'S' or 'D' or 'V' or 'Q' or 'H' or 'B' : name[0] is 'W' or 'X')
            && int.TryParse(name.AsSpan(1), out var number) ? number : null;
    }

    private static Arm64Instruction? Decode(Func<ulong, byte[]?> word, ulong address)
    {
        if (word(address) is not { Length: >= 4 } bytes) return null;
        try { return Disassembler.Disassemble(bytes, address, new Disassembler.Options(true, true, false)).Single(); }
        catch (Exception) { return null; }
    }

    private static ulong? BranchTarget(Arm64Instruction n) => n.Mnemonic switch
    {
        Arm64Mnemonic.B => n.BranchTarget,
        Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ => (ulong)((long)n.Address + n.Op1Imm),
        Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ => (ulong)((long)n.Address + n.Op2Imm),
        _ => null,
    };

    // null: the instruction writes registers its operands do not all name
    private static bool? Writes(Arm64Instruction n, bool simd, int number)
    {
        bool Is(Arm64Register register) => Number(register, simd) == number;
        // a pre-/post-indexed access writes its base back
        if (!simd && n.MemIndexMode is Arm64MemoryIndexMode.PreIndex or Arm64MemoryIndexMode.PostIndex && Is(n.MemBase)) return true;
        var mnemonic = n.Mnemonic.ToString();
        if (mnemonic is "B" or "BL" or "BLR" or "CBZ" or "CBNZ" or "TBZ" or "TBNZ" or "NOP" or "PRFM" or "CMP" or "CMN" or "TST"
            or "CCMP" or "CCMN" or "FCMP" or "FCMPE" or "FCCMP" or "FCCMPE") return false;
        // (an exclusive store writes its status register, its first operand)
        if (mnemonic.StartsWith("ST") && !mnemonic.StartsWith("STXR") && !mnemonic.StartsWith("STLXR") && !mnemonic.StartsWith("STXP")
            && !mnemonic.StartsWith("STLXP")) return false;
        // LD1..LD4 {v0.., ..} load more registers than the operands list
        if (simd && mnemonic.Length > 2 && mnemonic.StartsWith("LD") && char.IsDigit(mnemonic[2])) return null;
        if (n.Op0Kind != Arm64OperandKind.None && Is(n.Op0Reg)) return true;
        return mnemonic is "LDP" or "LDNP" or "LDPSW" or "LDXP" or "LDAXP" && Is(n.Op1Reg);
    }
}
