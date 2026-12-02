using System.Collections.Generic;
using System.Linq;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.InstructionSets;

// (gap-typetail) The lifter folds `ldr xD, [xP, #off]` into an absolute load when xP holds an ADRP page address. It tracked
// those registers linearly through the method's layout, so a page set in one block leaked into the next block in memory even
// when that block is only reached by a jump from somewhere else (an out-of-line class-init block ending in `b back` followed by
// an unrelated block: `ldr x0, [x21]` became "[4CBC000]"), and a page survived a call or the second register of a load pair.
// This is a forward dataflow over the native instructions: the page registers known at a block's entry are the ones every
// predecessor agrees on (same register, same page); a block with an unknown predecessor (jump-table or handler entry) starts
// with none. Straight-line code inside a block keeps the incremental tracking.
internal static class Arm64PageRegisterFlow
{
    // what a non-ADRP instruction does to the tracked page registers (ADRP itself sets one, in the lifter)
    public static void Invalidate(Arm64Instruction instruction, Dictionary<string, ulong> pages, System.Func<Arm64Register, string> normalize)
    {
        if (pages.Count == 0) return;
        if (instruction.Mnemonic != Arm64Mnemonic.ADRP && instruction.Op0Kind == Arm64OperandKind.Register)
            pages.Remove(normalize(instruction.Op0Reg));
        // a load pair writes its second register too (ldp x21, x22, [sp, #8] after adrp x22, page)
        if (instruction.Mnemonic is Arm64Mnemonic.LDP or Arm64Mnemonic.LDPSW && instruction.Op1Kind == Arm64OperandKind.Register)
            pages.Remove(normalize(instruction.Op1Reg));
        // a call clobbers the caller-saved registers x0-x18 and x30
        if (instruction.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR)
            foreach (var clobbered in pages.Keys.Where(k => k == "X30" || k.Length > 1 && k[0] == 'X'
                         && int.TryParse(k.Substring(1), out var n) && n <= 18).ToList())
                pages.Remove(clobbered);
        if (instruction.MemIndexMode != Arm64MemoryIndexMode.Offset && instruction.MemBase != Arm64Register.INVALID)
            pages.Remove(normalize(instruction.MemBase));
    }

    private static void Transfer(Arm64Instruction instruction, Dictionary<string, ulong> pages, System.Func<Arm64Register, string> normalize)
    {
        if (instruction.Mnemonic == Arm64Mnemonic.ADRP)
        {
            pages[normalize(instruction.Op0Reg)] = (ulong)((long)(instruction.Address & ~0xFFFUL) + instruction.Op1Imm);
            return;
        }
        Invalidate(instruction, pages, normalize);
    }

    private static ulong? BranchTarget(Arm64Instruction n) => n.Mnemonic switch
    {
        Arm64Mnemonic.B => n.BranchTarget,
        Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ => (ulong)((long)n.Address + n.Op1Imm),
        Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ => (ulong)((long)n.Address + n.Op2Imm),
        _ => null,
    };

    private static bool Unconditional(Arm64Instruction n) =>
        n.Mnemonic is Arm64Mnemonic.RET or Arm64Mnemonic.RETAA or Arm64Mnemonic.RETAB or Arm64Mnemonic.BR or Arm64Mnemonic.BRK
            or Arm64Mnemonic.UDF
        || n.Mnemonic == Arm64Mnemonic.B && n.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL;

    // the page registers at the entry of every block leader (address -> state); straight-line code is not listed
    public static Dictionary<ulong, Dictionary<string, ulong>> EntryStates(IReadOnlyList<Arm64Instruction> insns,
        IEnumerable<(int BranchIndex, ulong[] Targets)> tables, ISet<ulong> noReturnCalls, System.Func<Arm64Register, string> normalize)
    {
        var result = new Dictionary<ulong, Dictionary<string, ulong>>();
        if (insns.Count == 0) return result;
        var indexOf = new Dictionary<ulong, int>();
        for (var i = 0; i < insns.Count; i++) indexOf.TryAdd(insns[i].Address, i);

        // leaders and edges
        var leaders = new SortedSet<int> { 0 };
        // a jump table's targets are reached from its indirect branch: edges from that branch's block (a table whose branch
        // is not known leaves its targets with nothing known)
        var tableEdges = new Dictionary<int, List<int>>();
        var opaque = new HashSet<int>();
        foreach (var (branchIndex, targets) in tables)
            foreach (var t in targets)
                if (indexOf.TryGetValue(t, out var ti))
                {
                    leaders.Add(ti);
                    if (branchIndex >= 0 && branchIndex < insns.Count)
                    {
                        if (!tableEdges.TryGetValue(branchIndex, out var list)) tableEdges[branchIndex] = list = new List<int>();
                        list.Add(ti);
                        if (branchIndex + 1 < insns.Count) leaders.Add(branchIndex + 1);
                    }
                    else opaque.Add(ti);
                }
        for (var i = 0; i < insns.Count; i++)
        {
            var n = insns[i];
            if (BranchTarget(n) is { } target && indexOf.TryGetValue(target, out var ti)) leaders.Add(ti);
            if ((BranchTarget(n) != null || Unconditional(n) || n.Mnemonic is Arm64Mnemonic.BL && noReturnCalls.Contains(n.BranchTarget))
                && i + 1 < insns.Count) leaders.Add(i + 1);
        }
        var leaderList = leaders.ToList();
        var blockOf = new int[insns.Count];
        for (var b = 0; b < leaderList.Count; b++)
        {
            var end = b + 1 < leaderList.Count ? leaderList[b + 1] : insns.Count;
            for (var i = leaderList[b]; i < end; i++) blockOf[i] = b;
        }
        var successors = new List<int>[leaderList.Count];
        for (var b = 0; b < leaderList.Count; b++)
        {
            successors[b] = new List<int>();
            var last = (b + 1 < leaderList.Count ? leaderList[b + 1] : insns.Count) - 1;
            var n = insns[last];
            if (BranchTarget(n) is { } target)
            {
                if (indexOf.TryGetValue(target, out var ti)) successors[b].Add(blockOf[ti]);
            }
            if (tableEdges.TryGetValue(last, out var tableTargets))
                foreach (var ti in tableTargets) successors[b].Add(blockOf[ti]);
            var fallsThrough = !Unconditional(n) && !(n.Mnemonic is Arm64Mnemonic.BL && noReturnCalls.Contains(n.BranchTarget));
            if (fallsThrough && last + 1 < insns.Count) successors[b].Add(blockOf[last + 1]);
        }

        // forward dataflow: null = not reached yet (top); meet = entries equal in every predecessor
        var entry = new Dictionary<string, ulong>?[leaderList.Count];
        entry[0] = new Dictionary<string, ulong>();
        foreach (var o in opaque) entry[blockOf[o]] = new Dictionary<string, ulong>();
        var work = new Queue<int>();
        var queued = new bool[leaderList.Count];
        for (var b = 0; b < leaderList.Count; b++) if (entry[b] != null) { work.Enqueue(b); queued[b] = true; }
        var guard = 0;
        while (work.Count > 0 && guard++ < 100000)
        {
            var b = work.Dequeue(); queued[b] = false;
            var state = new Dictionary<string, ulong>(entry[b]!);
            var end = b + 1 < leaderList.Count ? leaderList[b + 1] : insns.Count;
            for (var i = leaderList[b]; i < end; i++) Transfer(insns[i], state, normalize);
            foreach (var s in successors[b])
            {
                bool changed;
                if (entry[s] == null) { entry[s] = new Dictionary<string, ulong>(state); changed = true; }
                else
                {
                    var before = entry[s]!.Count;
                    foreach (var k in entry[s]!.Keys.ToList())
                        if (!state.TryGetValue(k, out var v) || v != entry[s]![k]) entry[s]!.Remove(k);
                    changed = entry[s]!.Count != before;
                }
                if (changed && !queued[s]) { work.Enqueue(s); queued[s] = true; }
            }
        }
        if (guard >= 100000) // did not settle: track nothing across blocks
            for (var b = 0; b < leaderList.Count; b++) entry[b] = new Dictionary<string, ulong>();

        for (var b = 0; b < leaderList.Count; b++)
            result[insns[leaderList[b]].Address] = entry[b] ?? new Dictionary<string, ulong>(); // unreachable: nothing known
        return result;
    }
}
