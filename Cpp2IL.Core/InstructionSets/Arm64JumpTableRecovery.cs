using System;
using System.Buffers.Binary;
using System.Collections.Generic;
using System.Linq;
using Disarm;
using Disarm.InternalDisassembly;
using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.InstructionSets;

public static class Arm64JumpTableRecovery
{
    public sealed record Table(int LoadIndex, int BranchIndex, Arm64Register Selector,
        Arm64Register Destination, ulong[] Targets, int AddIndex = -1, int GuardIndex = -1);

    // (2026-12-04 gap-boot) the index snapshot alone, taken before the scheduled work after the table load (which may reuse the
    // index register); Emit with snapshotTaken then emits only the cases
    public static void Snapshot(Table table, ulong nativeAddress, List<Instruction> instructions, List<ulong> addresses)
    {
        addresses.Add(nativeAddress);
        instructions.Add(new(instructions.Count, OpCode.Move, new Register(null, "jump_table_selector_" + nativeAddress),
            new Register(null, "X" + (table.Selector - Arm64Register.X0))));
    }

    public static void Emit(Table table, ulong nativeAddress, List<Instruction> instructions, List<ulong> addresses, bool snapshotTaken = false)
    {
        Register Reg(Arm64Register register) => new(null, "X" + (register - Arm64Register.X0));
        var selector = new Register(null, "jump_table_selector_" + nativeAddress);
        void Add(OpCode op, params List<IOperand> operands)
        {
            addresses.Add(nativeAddress);
            instructions.Add(new(instructions.Count, op, operands));
        }
        if (!snapshotTaken) Add(OpCode.Move, selector, Reg(table.Selector));
        for (var entry = 0; entry < table.Targets.Length; entry++)
        {
            Add(OpCode.Move, Reg(table.Destination), new Immediate(unchecked((long)table.Targets[entry])));
            if (entry == table.Targets.Length - 1)
                Add(OpCode.Jump, new Immediate(unchecked((long)table.Targets[entry])));
            else
            {
                var condition = new Register(null, "jump_table_case_" + nativeAddress + "_" + entry);
                Add(OpCode.CheckEqual, condition, selector, new Immediate(entry));
                Add(OpCode.ConditionalJump, new Immediate(unchecked((long)table.Targets[entry])), condition);
            }
        }
    }

    // (gap-boot r2) BR at `index` whose register was last set by a load through a register other than SP / X29 (a vtable slot),
    // with the frame record (x29, x30) restored after that load and before the BR - nothing between it and the BR but loads,
    // moves and frame restores
    private static bool IsTailCall(IReadOnlyList<Arm64Instruction> body, int index)
    {
        var branch = body[index];
        bool restored = false, loaded = false;
        for (var k = index - 1; k >= 0 && k >= index - 12 && !(restored && loaded); k--)
        {
            var i = body[k];
            if (i.Address + (ulong)(4 * (index - k)) != branch.Address) return false;
            if (i.Mnemonic is Arm64Mnemonic.B or Arm64Mnemonic.BL or Arm64Mnemonic.BLR or Arm64Mnemonic.BR or Arm64Mnemonic.RET
                or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ) return false;
            if (i.Mnemonic == Arm64Mnemonic.LDP && i.Op0Reg == Arm64Register.X29 && i.Op1Reg == Arm64Register.X30) { restored = true; continue; }
            if (!loaded && i.Op0Kind == Arm64OperandKind.Register && i.Op0Reg == branch.Op0Reg)
            {
                if (i.Mnemonic != Arm64Mnemonic.LDR || i.MemBase is Arm64Register.X31 or Arm64Register.X29 || i.MemIndexMode != Arm64MemoryIndexMode.Offset) return false;
                loaded = true;
            }
        }
        return restored && loaded;
    }

    // Recognize actual machine instructions before CFG removes switch arms.
    // The callback must read only immutable, file-backed native image bytes.
    public static Table? Recognize(IReadOnlyList<Arm64Instruction> body, int start,
        Func<ulong, int, byte[]?> readOnlyData)
        => RecognizeContiguous(body,start,readOnlyData) ?? RecognizeScheduled(body,start,readOnlyData)
            ?? RecognizeCompressed(body,start,readOnlyData);

    // Multiple computed jumps are safe only as a CLOSED set: every BR must be
    // a fully range/data/target-proven table, and none may enter another
    // dispatch after its guard. One unresolved indirect entry rejects the set.
    public static IReadOnlyList<Table> RecognizeAll(IReadOnlyList<Arm64Instruction> body,
        Func<ulong,int,byte[]?> readOnlyData)
    {
        var tables=new List<Table>();
        for(var start=0;start<body.Count;start++)
            if((RecognizeContiguous(body,start,readOnlyData,false)
                ?? RecognizeScheduled(body,start,readOnlyData,false)
                ?? RecognizeCompressed(body,start,readOnlyData,false)
                ?? RecognizeOutOfLine(body,start,readOnlyData)) is { } table)tables.Add(table);
        if(tables.Count==0)return tables;
        // (2026-12-04 gap-boot r2) a virtual tail call (`ldp x29, x30, [sp, ..]` restoring the frame, the target loaded from a
        // vtable slot, `br x3`) leaves the method: no dispatch inside it (XMenuTop.<>c__DisplayClass40_0.<OpenItem>b__0's last case)
        var branches=body.Select((i,n)=>(i,n)).Where(p=>p.i.Mnemonic==Arm64Mnemonic.BR && !IsTailCall(body,p.n)).Select(p=>p.n).ToHashSet();
        var traceAll=Environment.GetEnvironmentVariable("CPP2IL_TRACE_JUMPTABLE")=="1";
        if(!branches.SetEquals(tables.Select(t=>t.BranchIndex))
            || tables.Select(t=>t.BranchIndex).Distinct().Count()!=tables.Count)
        {if(traceAll)Console.Error.WriteLine($"jump tables @{body[0].Address:X}: {tables.Count} tables for {branches.Count} BRs");return [];}
        foreach(var table in tables)
            foreach(var other in tables.Where(t=>!ReferenceEquals(t,table)))
            {
                if(table.GuardIndex<=other.BranchIndex && other.GuardIndex<=table.BranchIndex)
                {if(traceAll)Console.Error.WriteLine($"jump tables @{body[0].Address:X}: overlap {body[table.GuardIndex].Address:X} / {body[other.GuardIndex].Address:X}");return [];}
                var from=body[other.GuardIndex].Address;var through=body[other.BranchIndex].Address;
                // (2026-12-04 gap-boot) a case entering the other dispatch AT its CMP runs that whole guarded dispatch (a nested
                // switch: BTL_SERVER.seq_EXIT_SWITCH's first table jumps to the second's `cmp w21, #7`) - when that dispatch's
                // index needs no proof from the instruction before its CMP: a zero-extending copy of the selector, or a 64-bit
                // selector bounded whole
                var otherCmp=body[other.GuardIndex];
                var selfContained=otherCmp.Op0Reg is >= Arm64Register.X0 and <= Arm64Register.X30
                    || otherCmp.Op0Reg is >= Arm64Register.W0 and <= Arm64Register.W30
                       && other.Selector!=Arm64Register.X0+(otherCmp.Op0Reg-Arm64Register.W0);
                if(table.Targets.Any(target=>(selfContained ? target>from : target>=from) && target<=through))
                {if(traceAll)Console.Error.WriteLine($"jump tables @{body[0].Address:X}: {body[table.GuardIndex].Address:X} enters {from:X}..{through:X} (self-contained {selfContained})");return [];}
            }
        return tables;
    }

    private static Table? RecognizeContiguous(IReadOnlyList<Arm64Instruction> body, int start,
        Func<ulong, int, byte[]?> readOnlyData, bool rejectOtherComputedJumps=true)
    {
        if (start < 1 || start + 6 >= body.Count) return null;
        var cmp = body[start]; var guard = body[start + 1];
        var page = body[start + 2]; var address = body[start + 3];
        var load = body[start + 4]; var add = body[start + 5]; var branch = body[start + 6];
        if (Enumerable.Range(1, 6).Any(i => body[start + i].Address != cmp.Address + (ulong)(4 * i))) return null;
        if (cmp.Mnemonic != Arm64Mnemonic.CMP || cmp.Op0Reg is < Arm64Register.W0 or > Arm64Register.W30
            || cmp.Op1Kind != Arm64OperandKind.Immediate || cmp.Op1Imm is < 1 or > 4095
            || guard.Mnemonic != Arm64Mnemonic.B || guard.MnemonicConditionCode != Arm64ConditionCode.HI
            || page.Mnemonic != Arm64Mnemonic.ADRP || page.Op0Reg is < Arm64Register.X0 or > Arm64Register.X30
            || address.Mnemonic != Arm64Mnemonic.ADD || address.Op0Reg != page.Op0Reg || address.Op1Reg != page.Op0Reg
            || address.Op2Kind != Arm64OperandKind.Immediate || address.Op2Imm is < 0 or > 4095
            || address.Op3Kind == Arm64OperandKind.Immediate && address.Op3Imm != 0
            || load.Mnemonic != Arm64Mnemonic.LDRSW || load.MemBase != page.Op0Reg
            || load.MemIndexMode != Arm64MemoryIndexMode.Offset || load.MemOffset != 0
            || load.MemExtendOrShiftAmount != 2 || load.Op0Reg is < Arm64Register.X0 or > Arm64Register.X30
            || load.MemAddendReg != Arm64Register.X0 + (cmp.Op0Reg - Arm64Register.W0)
            || page.Op0Reg == load.MemAddendReg || page.Op0Reg == load.Op0Reg
            || add.Mnemonic != Arm64Mnemonic.ADD || add.Op0Reg != load.Op0Reg || add.Op1Reg != load.Op0Reg
            || add.Op2Kind != Arm64OperandKind.Register || add.Op2Reg != page.Op0Reg
            || add.Op3Kind == Arm64OperandKind.Immediate && add.Op3Imm != 0
            || add.FinalOpExtendType != Arm64ExtendType.NONE
            || branch.Mnemonic != Arm64Mnemonic.BR || branch.Op0Reg != load.Op0Reg) return null;
        // CMP Wn alone does not prove the Xn index's high bits are zero.
        var seed = body[start - 1];
        if (seed.Address + 4 != cmp.Address || seed.Op0Reg != cmp.Op0Reg
            || seed.Mnemonic is not (Arm64Mnemonic.LDR or Arm64Mnemonic.LDUR or Arm64Mnemonic.MOV
                // Byte/halfword loads into Wn also clear the upper half of
                // Xn, even when sign-extending the loaded value to 32 bits.
                // The existing unsigned HI guard rejects negative selectors.
                // Preserve the native load itself;
                // only the already-bounded immutable table dispatch changes.
                or Arm64Mnemonic.LDRB or Arm64Mnemonic.LDRH or Arm64Mnemonic.LDURB or Arm64Mnemonic.LDURH
                or Arm64Mnemonic.LDRSB or Arm64Mnemonic.LDRSH or Arm64Mnemonic.LDURSB or Arm64Mnemonic.LDURSH
                or Arm64Mnemonic.MOVZ or Arm64Mnemonic.ADD or Arm64Mnemonic.SUB
                or Arm64Mnemonic.AND or Arm64Mnemonic.ORR or Arm64Mnemonic.EOR)) return null;
        var nativeAddresses = body.Select(i => i.Address).ToHashSet();
        if (!nativeAddresses.Contains(guard.BranchTarget) || guard.BranchTarget <= branch.Address) return null;
        // A second computed jump or any entry into the middle defeats this
        // local range-check proof. Reject instead of silently losing an edge.
        for (var i = 0; i < body.Count; i++)
        {
            var instruction = body[i];
            if (rejectOtherComputedJumps && instruction.Mnemonic == Arm64Mnemonic.BR && i != start + 6) return null;
            ulong? target = instruction.Mnemonic switch
            {
                Arm64Mnemonic.B or Arm64Mnemonic.BL => instruction.BranchTarget,
                Arm64Mnemonic.BC => instruction.Op0PcRelImm,
                Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ => unchecked((ulong)((long)instruction.Address + instruction.Op1Imm)),
                Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ => unchecked((ulong)((long)instruction.Address + instruction.Op2Imm)),
                _ => null,
            };
            if (target >= cmp.Address && target <= branch.Address) return null;
        }
        var tableAddress = unchecked((ulong)((long)(page.Address & ~0xfffUL) + page.Op1Imm + address.Op2Imm));
        var count = checked((int)cmp.Op1Imm + 1);
        var bytes = readOnlyData(tableAddress, count * 4);
        if (bytes == null || bytes.Length != count * 4) return null;
        var targets = new ulong[count];
        for (var i = 0; i < count; i++)
        {
            var offset = BinaryPrimitives.ReadInt32LittleEndian(bytes.AsSpan(i * 4, 4));
            var target = unchecked((ulong)((long)tableAddress + offset));
            if ((target & 3) != 0 || !nativeAddresses.Contains(target)
                || target >= cmp.Address && target <= branch.Address) return null;
            targets[i] = target;
        }
        return new(start + 4, start + 6, load.MemAddendReg, load.Op0Reg, targets,GuardIndex:start);
    }

    // Original ApplyCurve uses CMP W1 followed by an explicit MOV W8,W1,
    // and schedules an FMOV between the immutable table read and target ADD.
    // Keep those independent instructions; never infer the high Xn bits from
    // CMP Wn alone or silently skip calls/loads/stores while matching a table.
    private static Table? RecognizeScheduled(IReadOnlyList<Arm64Instruction> body,int start,
        Func<ulong,int,byte[]?> readOnlyData,bool rejectOtherComputedJumps=true)
    {
        if(start<0 || start+7>=body.Count)return null;
        var cmp=body[start];var guard=body[start+1];
        if(cmp.Mnemonic!=Arm64Mnemonic.CMP || cmp.Op0Reg is < Arm64Register.W0 or > Arm64Register.W30
            || cmp.Op1Kind!=Arm64OperandKind.Immediate || cmp.Op1Imm is <1 or >4095
            || guard.Address!=cmp.Address+4
            || guard.Mnemonic!=Arm64Mnemonic.B || guard.MnemonicConditionCode!=Arm64ConditionCode.HI)return null;
        Arm64Instruction? page=null,address=null;var copied=Arm64Register.INVALID;var loadIndex=-1;
        var at=start+2;
        for(;at<body.Count && at<=start+8;at++)
        {
            var i=body[at];
            if(i.Address!=cmp.Address+(ulong)(4*(at-start)))return null;
            if(i.Mnemonic==Arm64Mnemonic.LDRSW){loadIndex=at;break;}
            if(IndependentConstant(i))continue;
            if(page==null && i.Mnemonic==Arm64Mnemonic.ADRP
                && i.Op0Reg is >= Arm64Register.X0 and <= Arm64Register.X30){page=i;continue;}
            if(address==null && page!=null && i.Mnemonic==Arm64Mnemonic.ADD
                && i.Op0Reg==page.Value.Op0Reg && i.Op1Reg==page.Value.Op0Reg
                && i.Op2Kind==Arm64OperandKind.Immediate && i.Op2Imm is >=0 and <=4095
                && !(i.Op3Kind==Arm64OperandKind.Immediate && i.Op3Imm!=0)){address=i;continue;}
            if(copied==Arm64Register.INVALID && i.Mnemonic==Arm64Mnemonic.MOV
                && i.Op0Reg is >= Arm64Register.W0 and <= Arm64Register.W30
                && i.Op1Kind==Arm64OperandKind.Register && i.Op1Reg==cmp.Op0Reg)
            {copied=Arm64Register.X0+(i.Op0Reg-Arm64Register.W0);continue;}
            return null;
        }
        if(loadIndex<0 || page==null || address==null || copied==Arm64Register.INVALID)return null;
        var load=body[loadIndex];
        if(load.MemBase!=page.Value.Op0Reg || load.MemIndexMode!=Arm64MemoryIndexMode.Offset
            || load.MemOffset!=0 || load.MemExtendOrShiftAmount!=2
            || load.MemAddendReg!=copied || load.Op0Reg is < Arm64Register.X0 or > Arm64Register.X30
            || page.Value.Op0Reg==copied || page.Value.Op0Reg==load.Op0Reg
            || page.Value.Op0Reg==Arm64Register.X0+(cmp.Op0Reg-Arm64Register.W0))return null;
        var addIndex=-1;var branchIndex=-1;
        for(at=loadIndex+1;at<body.Count && at<=loadIndex+5;at++)
        {
            var i=body[at];
            if(i.Address!=cmp.Address+(ulong)(4*(at-start)))return null;
            if(IndependentConstant(i))continue;
            if(addIndex<0 && i.Mnemonic==Arm64Mnemonic.ADD && i.Op0Reg==load.Op0Reg && i.Op1Reg==load.Op0Reg
                && i.Op2Kind==Arm64OperandKind.Register && i.Op2Reg==page.Value.Op0Reg
                && !(i.Op3Kind==Arm64OperandKind.Immediate && i.Op3Imm!=0)
                && i.FinalOpExtendType==Arm64ExtendType.NONE){addIndex=at;continue;}
            if(addIndex>=0 && i.Mnemonic==Arm64Mnemonic.BR && i.Op0Reg==load.Op0Reg){branchIndex=at;break;}
            return null;
        }
        if(branchIndex<0)return null;
        var branch=body[branchIndex];var nativeAddresses=body.Select(i=>i.Address).ToHashSet();
        if(!nativeAddresses.Contains(guard.BranchTarget) || guard.BranchTarget<=branch.Address)return null;
        foreach(var i in body)
        {
            if(rejectOtherComputedJumps && i.Mnemonic==Arm64Mnemonic.BR && i.Address!=branch.Address)return null;
            ulong? target=i.Mnemonic switch
            {
                Arm64Mnemonic.B or Arm64Mnemonic.BL=>i.BranchTarget,
                Arm64Mnemonic.BC=>i.Op0PcRelImm,
                Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ=>unchecked((ulong)((long)i.Address+i.Op1Imm)),
                Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ=>unchecked((ulong)((long)i.Address+i.Op2Imm)),
                _=>null
            };
            if(target>=cmp.Address && target<=branch.Address)return null;
        }
        var tableAddress=unchecked((ulong)((long)(page.Value.Address&~0xfffUL)+page.Value.Op1Imm+address.Value.Op2Imm));
        var count=checked((int)cmp.Op1Imm+1);var bytes=readOnlyData(tableAddress,count*4);
        if(bytes==null || bytes.Length!=count*4)return null;
        var targets=new ulong[count];
        for(var n=0;n<count;n++)
        {
            var target=unchecked((ulong)((long)tableAddress+BinaryPrimitives.ReadInt32LittleEndian(bytes.AsSpan(n*4,4))));
            if((target&3)!=0 || !nativeAddresses.Contains(target) || target>=cmp.Address && target<=branch.Address)return null;
            targets[n]=target;
        }
        return new(loadIndex,branchIndex,copied,load.Op0Reg,targets,addIndex,start);
    }

    // (BDSP fork) clang's compressed tables: byte/halfword entries counted in
    // instructions from an ADR base (cases within 1 KiB / 256 KiB of it):
    //   cmp wS,#N; b.hi default; adrp xT,page; add xT,xT,#lo; adr xB,base
    //   ldrb wE,[xT,xS] | ldrh wE,[xT,xS,lsl #1]; add xB,xB,xE,lsl #2; br xB
    // Same proofs as the word tables: bounded selector with zero high bits,
    // immutable file-backed entries, every target a real instruction outside
    // the dispatch, no branch into it, and (when asked) no other computed jump.
    private static Table? RecognizeCompressed(IReadOnlyList<Arm64Instruction> body,int start,
        Func<ulong,int,byte[]?> readOnlyData,bool rejectOtherComputedJumps=true)
    {
        // (BDSP fork) the dispatch may open the function (`cmp w1,#4; b.hi; mov w8,w1; ...` - a switch on an argument as the
        // whole body): start 0 is fine, since an un-copied selector still needs ZeroExtendedSeed, which has no path to prove there
        if(start<0 || start+7>=body.Count)return null;
        // (BDSP fork) clang may schedule plain stores between the CMP and its B.HI (`cmp w9,#0x22; stp xzr,xzr,[sp]; b.hi`):
        // a store without writeback changes neither the flags nor any register, so the bound still holds at the B.HI
        // (gap-calls) a 64-bit CMP Xn selector bounds the whole index itself (b.hi is unsigned)
        var cmp=body[start];
        if(cmp.Mnemonic!=Arm64Mnemonic.CMP
            || !(cmp.Op0Reg is >= Arm64Register.W0 and <= Arm64Register.W30 or >= Arm64Register.X0 and <= Arm64Register.X30)
            || cmp.Op1Kind!=Arm64OperandKind.Immediate || cmp.Op1Imm is <1 or >4095)return null;
        static Arm64Register X(Arm64Register w)=>w is >= Arm64Register.W0 and <= Arm64Register.W30
            ? Arm64Register.X0+(w-Arm64Register.W0) : w;
        var selector=X(cmp.Op0Reg);
        // (gap-calls) ... and plain loads (ldr s4, [x9, #0x90]) that do not write the selector: flag-neutral too. They are lifted
        // in order; the scheduled-work check below proves they write no register the dispatch reads.
        var guardAt=start+1;
        // (up to 64: a struct copied field by field between them - ldp s15, s4, [x9, #0x30]; ldr s4, [x9, #0x78];
        // stur s4, [x29, #-0x98]; ...)
        while(guardAt<body.Count && guardAt<=start+64
              && (PlainStore(body[guardAt]) || ScheduledLoad(body[guardAt]) && X(body[guardAt].Op0Reg)!=selector
                  || FloatingPointLoadPair(body[guardAt])))guardAt++;
        if(guardAt>=body.Count)return null;
        var guard=body[guardAt];
        if(Enumerable.Range(start+1,guardAt-start).Any(n=>body[n].Address!=cmp.Address+(ulong)(4*(n-start)))
            || guard.Mnemonic!=Arm64Mnemonic.B || guard.MnemonicConditionCode!=Arm64ConditionCode.HI)return null;
        Arm64Instruction? page=null,address=null,baseAdr=null;var copied=Arm64Register.INVALID;
        int loadIndex=-1,addIndex=-1,branchIndex=-1;
        var scheduledMoves=new List<Arm64Instruction>();
        for(var n=start+1;n<guardAt;n++)if(ScheduledLoad(body[n]))scheduledMoves.Add(body[n]);
        var copyIndex=-1;
        Arm64Instruction? maskCopySeed=null;
        // (gap-e2e) up to 20: clang schedules metadata GOT loads (adrp/ldr pairs) and a field load into the dispatch (TimeLineBinder
        // OpLoadAssets MoveNext: br at guard+13); every one is still proved below to write no register the dispatch reads
        for(var at=guardAt+1;at<body.Count && at<=guardAt+20;at++)
        {
            var i=body[at];
            if(i.Address!=cmp.Address+(ulong)(4*(at-start)))return null;
            if(IndependentConstant(i))continue;
            if(loadIndex<0)
            {
                // (BDSP fork) `and x8, x25, #0xffffffff` (UXTW) is the same zero-extending copy as `mov w8, w25`
                if(copied==Arm64Register.INVALID && i.Mnemonic==Arm64Mnemonic.AND
                    && i.Op0Reg is >= Arm64Register.X0 and <= Arm64Register.X30 && i.Op1Kind==Arm64OperandKind.Register
                    && i.Op1Reg==selector && i.Op2Kind==Arm64OperandKind.Immediate && (ulong)i.Op2Imm==0xFFFFFFFFUL
                    && i.Op3Kind!=Arm64OperandKind.Immediate){copied=i.Op0Reg;copyIndex=at;continue;}
                // (2026-12-04 gap-boot) the same mask taken again from the selector's own source (`and w9, w8, #0xff; cmp w9, #0x31;
                // b.hi; and x8, x8, #0xff; ldrh w10, [x22, x8, lsl #1]` - BTL_SERVER.updateSeq): the index equals the zero-extended
                // selector when the source is not written in between
                // (the mask may come a few straight-line instructions before the CMP: `and w9, w2, #0xff; cmp w9, #0x63; ...; b.hi;
                // cmp w9, #0x47; b.hi; and x9, x2, #0xff` - ServerCommandQueue.put_core's second-level dispatch)
                if(copied==Arm64Register.INVALID && i.Mnemonic==Arm64Mnemonic.AND
                    && i.Op0Reg is >= Arm64Register.X0 and <= Arm64Register.X30 && i.Op1Kind==Arm64OperandKind.Register
                    && i.Op1Reg is >= Arm64Register.X0 and <= Arm64Register.X30 && i.Op2Kind==Arm64OperandKind.Immediate
                    && i.Op3Kind!=Arm64OperandKind.Immediate && i.Op2Imm is > 0 and <= 0xFFFFFFFFL
                    && MaskSeed(body,start,cmp.Op0Reg) is { } seedAt && body[seedAt] is var maskSeed
                    && X(maskSeed.Op1Reg)==i.Op1Reg && maskSeed.Op2Imm==i.Op2Imm
                    && Enumerable.Range(seedAt+1,at-seedAt-1).All(n=>!Writes(body[n],i.Op1Reg)))
                {copied=i.Op0Reg;copyIndex=at;maskCopySeed=maskSeed;continue;}
                if(page==null && i.Mnemonic==Arm64Mnemonic.ADRP && i.Op0Reg is >= Arm64Register.X0 and <= Arm64Register.X30){page=i;continue;}
                // (gap-calls) an earlier ADRP that got no ADD was a scheduled metadata load (adrp x21, page; ldr x21, [x21, #lo]),
                // not the table's page: it is lifted in order like any statement, and this ADRP is the candidate
                if(page!=null && address==null && i.Mnemonic==Arm64Mnemonic.ADRP && i.Op0Reg is >= Arm64Register.X0 and <= Arm64Register.X30)
                {scheduledMoves.Add(page.Value);page=i;continue;}
                if(address==null && page!=null && i.Mnemonic==Arm64Mnemonic.ADD
                    && i.Op0Reg==page.Value.Op0Reg && i.Op1Reg==page.Value.Op0Reg
                    && i.Op2Kind==Arm64OperandKind.Immediate && i.Op2Imm is >=0 and <=4095
                    && !(i.Op3Kind==Arm64OperandKind.Immediate && i.Op3Imm!=0)){address=i;continue;}
                if(copied==Arm64Register.INVALID && i.Mnemonic==Arm64Mnemonic.MOV
                    && i.Op0Reg is >= Arm64Register.W0 and <= Arm64Register.W30
                    && i.Op1Kind==Arm64OperandKind.Register && i.Op1Reg==cmp.Op0Reg){copied=X(i.Op0Reg);copyIndex=at;continue;}
                // (gap-battlelogic) or of a W register proven equal to the compared one (`mov w24, w0; cmp w0, #3; b.hi; mov w8, w24`
                // - BattleStr.get_setStrID_Poke2 / mkstr_set_poke2): nothing between that alias's copy and here writes either
                if(copied==Arm64Register.INVALID && i.Mnemonic==Arm64Mnemonic.MOV
                    && i.Op0Reg is >= Arm64Register.W0 and <= Arm64Register.W30 && i.Op1Kind==Arm64OperandKind.Register
                    && i.Op1Reg is >= Arm64Register.W0 and <= Arm64Register.W30 && i.Op1Reg!=cmp.Op0Reg
                    && SelectorAlias(body,start,X(i.Op1Reg),cmp.Op0Reg)!=null
                    && Enumerable.Range(start+1,at-start-1).All(n=>!Writes(body[n],X(i.Op1Reg)))){copied=X(i.Op0Reg);copyIndex=at;continue;}
            }
            if(baseAdr==null && i.Mnemonic==Arm64Mnemonic.ADR && i.Op0Reg is >= Arm64Register.X0 and <= Arm64Register.X30){baseAdr=i;continue;}
            // (BDSP) a table base hoisted out of a loop: the base register's only writes in the function are ADRP + ADD #imm
            if(loadIndex<0 && page==null && i.Mnemonic is Arm64Mnemonic.LDRB or Arm64Mnemonic.LDRH
                && (HoistedBase(body,i.MemBase) ?? ReachingBase(body,at,i.MemBase)) is var (hoistedPage,hoistedAdd)){page=hoistedPage;address=hoistedAdd;}
            // (gap-battlelogic) the index an X register a `mov wR, wSel` zero-extended before the CMP and nothing wrote since
            // (`mov w21, w19` ahead of other code, then `cmp w19, #6; b.hi; ...; ldrb w10, [x8, x21]` - AiScript.CreateScriptBase)
            if(loadIndex<0 && page!=null && address!=null && copied==Arm64Register.INVALID && i.Mnemonic is Arm64Mnemonic.LDRB or Arm64Mnemonic.LDRH
                && i.MemBase==page.Value.Op0Reg && i.MemIndexMode==Arm64MemoryIndexMode.Offset && i.MemOffset==0
                && i.MemExtendOrShiftAmount==(i.Mnemonic==Arm64Mnemonic.LDRB?0:1)
                && i.MemAddendReg is >= Arm64Register.X0 and <= Arm64Register.X30 && i.MemAddendReg!=selector
                && i.Op0Reg is >= Arm64Register.W0 and <= Arm64Register.W30
                && SelectorAlias(body,start,i.MemAddendReg,cmp.Op0Reg) is { } aliasAt
                && Enumerable.Range(start+1,at-start-1).All(n=>!Writes(body[n],i.MemAddendReg)))
            {copied=i.MemAddendReg;copyIndex=aliasAt;loadIndex=at;continue;}
            if(loadIndex<0 && page!=null && address!=null && i.Mnemonic is Arm64Mnemonic.LDRB or Arm64Mnemonic.LDRH
                && i.MemBase==page.Value.Op0Reg && i.MemIndexMode==Arm64MemoryIndexMode.Offset && i.MemOffset==0
                && i.MemExtendOrShiftAmount==(i.Mnemonic==Arm64Mnemonic.LDRB?0:1)
                && i.MemAddendReg==(copied!=Arm64Register.INVALID?copied:selector)
                && i.Op0Reg is >= Arm64Register.W0 and <= Arm64Register.W30){loadIndex=at;continue;}
            if(loadIndex>=0 && baseAdr!=null && addIndex<0 && i.Mnemonic==Arm64Mnemonic.ADD
                && i.Op0Reg==baseAdr.Value.Op0Reg && i.Op1Reg==baseAdr.Value.Op0Reg
                && i.Op2Kind==Arm64OperandKind.Register && i.Op2Reg==X(body[loadIndex].Op0Reg)
                && i.FinalOpExtendType==Arm64ExtendType.NONE && i.FinalOpShiftType==Arm64ShiftType.LSL
                && i.Op3Kind==Arm64OperandKind.Immediate && i.Op3Imm==2){addIndex=at;continue;}
            if(addIndex>=0 && i.Mnemonic==Arm64Mnemonic.BR && i.Op0Reg==baseAdr!.Value.Op0Reg){branchIndex=at;break;}
            // (BDSP) clang schedules unrelated register copies into the dispatch (mov x19,x0 before br). They are
            // emitted in order (before the load: normally; after it: as scheduled instructions); proved below
            // not to write a register the dispatch reads.
            // (gap-calls) also from the zero register (mov w0, wzr), and SIMD/FP register copies (mov v8.16b, v0.16b), which never
            // touch a general register of the dispatch
            if(i.Mnemonic==Arm64Mnemonic.MOV && i.Op1Kind==Arm64OperandKind.Register
                && (i.Op0Reg is >= Arm64Register.X0 and <= Arm64Register.X30 && i.Op1Reg is >= Arm64Register.X0 and <= Arm64Register.X31
                    || i.Op0Reg is >= Arm64Register.W0 and <= Arm64Register.W30 && i.Op1Reg is >= Arm64Register.W0 and <= Arm64Register.W31
                    || i.Op0Reg is >= Arm64Register.V0 and <= Arm64Register.V31 && i.Op1Reg is >= Arm64Register.V0 and <= Arm64Register.V31))
            {scheduledMoves.Add(i);continue;}
            // (gap-calls) ... and a plain load into a SIMD/FP register (ldr s0, [x19, #0x34]) or scalar FP arithmetic between FP
            // registers (fmul s0, s12, s0), fmov s11, wzr / fmov d0, d1: they write no general register
            if((ScheduledLoad(i) || ScalarFloatingPoint(i)
                    || i.Mnemonic==Arm64Mnemonic.FMOV && i.Op1Kind==Arm64OperandKind.Register
                       && i.Op1Reg is Arm64Register.W31 or Arm64Register.X31 or >= Arm64Register.S0 and <= Arm64Register.S31 or >= Arm64Register.D0 and <= Arm64Register.D31)
                && i.Op0Reg is >= Arm64Register.S0 and <= Arm64Register.S31 or >= Arm64Register.D0 and <= Arm64Register.D31)
            {scheduledMoves.Add(i);continue;}
            // (gap-calls r3) ... and a plain store (str x21, [sp, #0x20] - AssetManager.ProcessRequestItem): it writes no register;
            // lifted in order (before the load) or as scheduled work (after it)
            if(PlainStore(i))continue;
            // (gap-calls) ... and another page address (adrp x9, page) for a later use once the table's own page is known
            if(page!=null && i.Mnemonic==Arm64Mnemonic.ADRP && i.Op0Reg is >= Arm64Register.X0 and <= Arm64Register.X30
                && i.Op0Reg!=page.Value.Op0Reg)
            {scheduledMoves.Add(i);continue;}
            // (BDSP) ... and constant materializations (mov w0, #7 - the shared return value of several arms) and plain
            // register ALU work (and w20, w20, w9): lifted in order like any other statement
            // (gap-calls) ... including a constant's upper half (mov w19, #0xd662; movk w19, #0x2107, lsl #16)
            if((i.Mnemonic is Arm64Mnemonic.MOV or Arm64Mnemonic.MOVK && i.Op1Kind==Arm64OperandKind.Immediate || ScheduledAlu(i))
                && i.Op0Reg is >= Arm64Register.X0 and <= Arm64Register.X30 or >= Arm64Register.W0 and <= Arm64Register.W30)
            {scheduledMoves.Add(i);continue;}
            if(Environment.GetEnvironmentVariable("CPP2IL_TRACE_JUMPTABLE")=="1")
                Console.Error.WriteLine($"compressed-scan @{cmp.Address:X}: stop at {i} (page={page!=null} addr={address!=null} adr={baseAdr!=null} load={loadIndex} add={addIndex}) mem {i.MemBase}+{i.MemAddendReg} amt {i.MemExtendOrShiftAmount} sel {selector} copied {copied}");
            return null;
        }
        var trace=Environment.GetEnvironmentVariable("CPP2IL_TRACE_JUMPTABLE")=="1";
        if(trace)Console.Error.WriteLine($"compressed @{cmp.Address:X}: page={page!=null} addr={address!=null} adr={baseAdr!=null} load={loadIndex} add={addIndex} br={branchIndex}");
        if(branchIndex<0 || page==null || address==null || baseAdr==null)return null;
        var load=body[loadIndex];var entryReg=X(load.Op0Reg);var target=baseAdr.Value.Op0Reg;
        var index=copied!=Arm64Register.INVALID?copied:selector;
        var registers=new[]{page.Value.Op0Reg,target,entryReg,index};
        // (2026-12-04 gap-boot) with a copied index the selector register itself may be reused after the copy (adr x9 over the
        // compared w9 in BTL_SERVER.updateSeq): the dispatch reads only the copy
        var selectorDead=copied!=Arm64Register.INVALID && copyIndex>=0
            && (selector!=target || baseAdr.Value.Address>body[copyIndex].Address)
            && (selector!=page.Value.Op0Reg || page.Value.Address>body[copyIndex].Address);
        if(registers.Distinct().Count()!=registers.Length || !selectorDead && (selector==page.Value.Op0Reg || selector==target)){if(trace)Console.Error.WriteLine(" regs");return null;}
        // (gap-calls r3) scheduled work may write a dispatch register only BEFORE the dispatch defines it (ldr x9, [x0, #0xb8];
        // ldr x20, [x9, #0x10]; adrp x9, table: EvDataManager.EvCmdSeedSetWater); the selector never
        var pageReg=page.Value.Op0Reg;var copyAt=copyIndex;var pageAt=page.Value.Address;var adrAt=baseAdr.Value.Address;
        ulong Definition(Arm64Register r)=>r==pageReg?pageAt:r==target?adrAt:r==entryReg?load.Address
            :copyAt>=0?body[copyAt].Address:cmp.Address;
        // (2026-12-04 gap-boot) exactly while the dispatch still needs the register: the index from its definition to the
        // table load (the lifter snapshots the index before the scheduled work after the load: NewArmV8InstructionSet), the
        // compared selector up to its copy, the page up to the load, the entry up to the add, the target up to the branch
        // (`mov w9, w8` over the index after the ldrb - WeatherWork.GetBtlWeatherID; `mov x27, x24` over the compared w27
        // after its copy - BTL_POKEPARAM.doryoku_InitParam)
        var loadAt=load.Address;var addAt=body[addIndex].Address;var brAt=body[branchIndex].Address;
        bool Harmful(Arm64Instruction m)
        {
            var r=X(m.Op0Reg);var a=m.Address;
            if(r==index && a>Definition(index) && a<=loadAt)return true;
            if(r==selector && (copied==Arm64Register.INVALID ? a<=loadAt : a<=body[copyIndex].Address) && a>cmp.Address)return true;
            if(r==pageReg && a>pageAt && a<=loadAt)return true;
            if(r==entryReg && a>loadAt && a<=addAt)return true;
            if(r==target && a>adrAt && a<=brAt)return true;
            return false;
        }
        if(scheduledMoves.Any(Harmful))
        {if(trace)Console.Error.WriteLine(" scheduled move");return null;}
        var wideSelector=cmp.Op0Reg is >= Arm64Register.X0 and <= Arm64Register.X30;
        if(copied==Arm64Register.INVALID && !wideSelector && !ZeroExtendedSeed(body,start,cmp.Op0Reg) && !ZeroExtendedAllPaths(body,start,cmp.Op0Reg)){if(trace)Console.Error.WriteLine(" seed");return null;}
        var branch=body[branchIndex];var nativeAddresses=body.Select(i=>i.Address).ToHashSet();
        // (the default may be laid out before the dispatch; it must only not land inside it)
        // (a default that branches back to the CMP itself - `b.hi <cmp>` - re-runs the whole guarded dispatch: allowed)
        if(!nativeAddresses.Contains(guard.BranchTarget)
            || guard.BranchTarget>cmp.Address && guard.BranchTarget<=branch.Address){if(trace)Console.Error.WriteLine(" guard");return null;}
        for(var n=0;n<body.Count;n++)
        {
            var i=body[n];
            if(rejectOtherComputedJumps && i.Mnemonic==Arm64Mnemonic.BR && i.Address!=branch.Address)return null;
            ulong? into=i.Mnemonic switch
            {
                Arm64Mnemonic.B or Arm64Mnemonic.BL=>i.BranchTarget,
                Arm64Mnemonic.BC=>i.Op0PcRelImm,
                Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ=>unchecked((ulong)((long)i.Address+i.Op1Imm)),
                Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ=>unchecked((ulong)((long)i.Address+i.Op2Imm)),
                _=>null
            };
            // Re-entering at the CMP (a switch inside a loop) re-runs the whole guarded dispatch.
            // (gap-calls) So does entering right after the guard from a copy of it (clang's loop rotation: ldr w8, [x19, #0x1b4];
            // cmp w8, #0xe; b.ls <after b.hi>): the same selector register, a bound no larger, the selector a fresh 32-bit write
            // (or a 64-bit selector, bounded whole).
            if(into==guard.Address+4 && n>=1 && i.Mnemonic==Arm64Mnemonic.B && i.MnemonicConditionCode==Arm64ConditionCode.LS
                && body[n-1] is { Mnemonic: Arm64Mnemonic.CMP, Op1Kind: Arm64OperandKind.Immediate } copy
                && copy.Address+4==i.Address && copy.Op0Reg==cmp.Op0Reg && copy.Op1Imm>=0 && copy.Op1Imm<=cmp.Op1Imm
                && (wideSelector || ZeroExtendedSeed(body,n-1,cmp.Op0Reg)))
                continue;
            // (BDSP fork) clang also duplicates the bound check into a predecessor: `cmp w8,#3; b.ls <the copy>` enters past
            // the guard with the same register proven in range by its own compare (LS: <= imm, LO: < imm + 1); the zero-
            // extending copy and everything after it run on that path too
            if(into>cmp.Address && into<=branch.Address && !(copyIndex>=0 && into>guard.Address && into<=body[copyIndex].Address
                && DuplicatedGuard(body,i,cmp,maskCopySeed)))
            {if(trace)Console.Error.WriteLine(" into from "+i);return null;}
        }
        var tableAddress=unchecked((ulong)((long)(page.Value.Address&~0xfffUL)+page.Value.Op1Imm+address.Value.Op2Imm));
        if(trace)Console.Error.WriteLine($" table {tableAddress:X}");
        var baseAddress=unchecked((ulong)((long)baseAdr.Value.Address+baseAdr.Value.Op1Imm));
        var width=load.Mnemonic==Arm64Mnemonic.LDRB?1:2;
        var count=checked((int)cmp.Op1Imm+1);var bytes=readOnlyData(tableAddress,count*width);
        if(bytes==null || bytes.Length!=count*width){if(trace)Console.Error.WriteLine(" bytes");return null;}
        var targets=new ulong[count];
        for(var n=0;n<count;n++)
        {
            ulong entry=width==1?bytes[n]:BinaryPrimitives.ReadUInt16LittleEndian(bytes.AsSpan(n*2,2));
            var to=baseAddress+entry*4;
            if(!nativeAddresses.Contains(to) || to>cmp.Address && to<=branch.Address){if(trace)Console.Error.WriteLine($" target {to:X}");return null;}
            targets[n]=to;
        }
        return new(loadIndex,branchIndex,index,target,targets,addIndex,start);
    }

    // (gap-battlelogic r2) a compressed dispatch laid out away from its guard (a switch split into ranges: `sub x9, x8, #0xdd;
    // cmp x9, #0x50; b.ls D` with D = `adrp p; add p, p, #lo; adr b; ldrb w, [p, x9]; add b, b, w, lsl #2; br b` after an
    // unconditional branch - BtlAiDouble.DoubleAI_Enemy_Seq_301_sub4's second table). Proof: nothing falls into D, the only branch
    // into D's six instructions is that b.ls to its first one, right after a 64-bit CMP of the index register (unsigned: 0..imm),
    // and D's first two writes are neither the index nor each other's registers.
    // (gap-battlelogic r3) ... optionally opened by `and xI, xS, #0xffffffff` (the index the zero-extended W half of xS), and guarded
    // by `cmp wS|xS, #K; b.ls D` or `cmp xS, #K'; ccmp wS, #K, #2, ls; b.ls D` (BtlAiDouble.DoubleAI_Friend_Main: both bounds hold
    // when the branch is taken, the ccmp's flags otherwise read HI): the index is at most the smallest bound of a compare that
    // bounds it (a W compare only through the zero-extending opener).
    private static Table? RecognizeOutOfLine(IReadOnlyList<Arm64Instruction> body,int start,Func<ulong,int,byte[]?> readOnlyData)
    {
        if(start<1 || start+5>=body.Count)return null;
        static Arm64Register X(Arm64Register w)=>w is >= Arm64Register.W0 and <= Arm64Register.W30 ? Arm64Register.X0+(w-Arm64Register.W0) : w;
        var entry=body[start];
        Arm64Register? zeroExtendedFrom=null;var d=start;
        if(entry.Mnemonic==Arm64Mnemonic.AND && entry.Op0Reg is >= Arm64Register.X0 and <= Arm64Register.X30 && entry.Op1Kind==Arm64OperandKind.Register
            && entry.Op1Reg is >= Arm64Register.X0 and <= Arm64Register.X30 && entry.Op2Kind==Arm64OperandKind.Immediate && (ulong)entry.Op2Imm==0xFFFFFFFFUL
            && entry.Op3Kind!=Arm64OperandKind.Immediate)
        {zeroExtendedFrom=entry.Op1Reg;d=start+1;if(d+5>=body.Count)return null;}
        var page=body[d];var address=body[d+1];var baseAdr=body[d+2];var load=body[d+3];var add=body[d+4];var branch=body[d+5];
        if(Enumerable.Range(start+1,d+5-start).Any(k=>body[k].Address!=entry.Address+(ulong)(4*(k-start))))return null;
        if(page.Mnemonic!=Arm64Mnemonic.ADRP || page.Op0Reg is < Arm64Register.X0 or > Arm64Register.X30
            || address.Mnemonic!=Arm64Mnemonic.ADD || address.Op0Reg!=page.Op0Reg || address.Op1Reg!=page.Op0Reg
            || address.Op2Kind!=Arm64OperandKind.Immediate || address.Op2Imm is < 0 or > 4095
            || address.Op3Kind==Arm64OperandKind.Immediate && address.Op3Imm!=0
            || baseAdr.Mnemonic!=Arm64Mnemonic.ADR || baseAdr.Op0Reg is < Arm64Register.X0 or > Arm64Register.X30
            || load.Mnemonic is not (Arm64Mnemonic.LDRB or Arm64Mnemonic.LDRH) || load.MemBase!=page.Op0Reg
            || load.MemIndexMode!=Arm64MemoryIndexMode.Offset || load.MemOffset!=0
            || load.MemExtendOrShiftAmount!=(load.Mnemonic==Arm64Mnemonic.LDRB?0:1)
            || load.MemAddendReg is < Arm64Register.X0 or > Arm64Register.X30
            || load.Op0Reg is < Arm64Register.W0 or > Arm64Register.W30
            || add.Mnemonic!=Arm64Mnemonic.ADD || add.Op0Reg!=baseAdr.Op0Reg || add.Op1Reg!=baseAdr.Op0Reg
            || add.Op2Kind!=Arm64OperandKind.Register || add.Op2Reg!=X(load.Op0Reg)
            || add.FinalOpExtendType!=Arm64ExtendType.NONE || add.FinalOpShiftType!=Arm64ShiftType.LSL
            || add.Op3Kind!=Arm64OperandKind.Immediate || add.Op3Imm!=2
            || branch.Mnemonic!=Arm64Mnemonic.BR || branch.Op0Reg!=baseAdr.Op0Reg)return null;
        var index=load.MemAddendReg;
        if(zeroExtendedFrom!=null && entry.Op0Reg!=index)return null;
        var registers=new[]{page.Op0Reg,baseAdr.Op0Reg,X(load.Op0Reg),index};
        if(registers.Distinct().Count()!=registers.Length)return null;
        // the guarded register: the opener's source, else the index itself (compared whole)
        var guarded=zeroExtendedFrom??index;
        // nothing falls into the dispatch
        var before=body[start-1];
        if(!(before.Mnemonic==Arm64Mnemonic.B && before.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL
             || before.Mnemonic is Arm64Mnemonic.RET or Arm64Mnemonic.BR))return null;
        int guardAt=-1;
        for(var n=0;n<body.Count;n++)
        {
            var i=body[n];
            ulong? into=i.Mnemonic switch
            {
                Arm64Mnemonic.B or Arm64Mnemonic.BL=>i.BranchTarget,
                Arm64Mnemonic.BC=>i.Op0PcRelImm,
                Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ=>unchecked((ulong)((long)i.Address+i.Op1Imm)),
                Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ=>unchecked((ulong)((long)i.Address+i.Op2Imm)),
                _=>null
            };
            if(into is not { } target || target<entry.Address || target>branch.Address)continue;
            if(target!=entry.Address || guardAt>=0 || i.Mnemonic!=Arm64Mnemonic.B || i.MnemonicConditionCode!=Arm64ConditionCode.LS)return null;
            guardAt=n;
        }
        if(guardAt<1)return null;
        // the compares the taken b.ls proves: the CMP right before it, or a CCMP (cond LS, nzcv = C without Z) and the CMP before that
        bool Bounds(Arm64Instruction c)=>c.Op0Reg==guarded || zeroExtendedFrom!=null && c.Op0Reg==Arm64Register.W0+(guarded-Arm64Register.X0);
        long? limit=null;
        var last=body[guardAt-1];
        if(last.Address+4!=body[guardAt].Address)return null;
        void Take(Arm64Instruction c){if(c.Op1Kind==Arm64OperandKind.Immediate && c.Op1Imm is >= 1 and <= 4095 && Bounds(c) && (limit==null || c.Op1Imm<limit))limit=c.Op1Imm;}
        if(last.Mnemonic==Arm64Mnemonic.CMP)Take(last);
        else if(last.Mnemonic==Arm64Mnemonic.CCMP && last.FinalOpConditionCode==Arm64ConditionCode.LS && guardAt>=2
            && body[guardAt-2] is { Mnemonic: Arm64Mnemonic.CMP } first && first.Address+4==last.Address
            && last.Op1Kind==Arm64OperandKind.Immediate && last.Op2Kind==Arm64OperandKind.Immediate && (last.Op2Imm&2)!=0 && (last.Op2Imm&4)==0)
        {Take(first);Take(last);}
        else return null;
        if(limit is not { } bound)return null;
        var tableAddress=unchecked((ulong)((long)(page.Address&~0xfffUL)+page.Op1Imm+address.Op2Imm));
        var baseAddress=unchecked((ulong)((long)baseAdr.Address+baseAdr.Op1Imm));
        var width=load.Mnemonic==Arm64Mnemonic.LDRB?1:2;
        var count=checked((int)bound+1);var bytes=readOnlyData(tableAddress,count*width);
        if(bytes==null || bytes.Length!=count*width)return null;
        var nativeAddresses=body.Select(i=>i.Address).ToHashSet();
        var targets=new ulong[count];
        for(var n=0;n<count;n++)
        {
            ulong e=width==1?bytes[n]:BinaryPrimitives.ReadUInt16LittleEndian(bytes.AsSpan(n*2,2));
            var to=baseAddress+e*4;
            if(!nativeAddresses.Contains(to) || to>=entry.Address && to<=branch.Address)return null;
            targets[n]=to;
        }
        if(Environment.GetEnvironmentVariable("CPP2IL_TRACE_JUMPTABLE")=="1")Console.Error.WriteLine($"out-of-line @{entry.Address:X}: guard {body[guardAt].Address:X}, {count} entries");
        return new(d+3,d+5,index,baseAdr.Op0Reg,targets,d+4,start);
    }

    // (gap-calls) ldp sA, sB, [xN, #imm] (or D registers), no writeback: writes two FP registers only, never a dispatch register
    private static bool FloatingPointLoadPair(Arm64Instruction i)
    {
        static bool Fp(Arm64Register r)=>r is >= Arm64Register.S0 and <= Arm64Register.S31 or >= Arm64Register.D0 and <= Arm64Register.D31;
        return i.Mnemonic==Arm64Mnemonic.LDP && i.MemIndexMode==Arm64MemoryIndexMode.Offset && Fp(i.Op0Reg) && Fp(i.Op1Reg);
    }

    // (2026-12-04 gap-boot) the index of `and wSel, wS, #imm` defining the compared W register, up to 12 straight-line
    // instructions before the CMP (nothing between writes wSel, nothing branches into the run after it); else null
    // (gap-battlelogic) the index of `mov wR, wC` (wC the compared W register, R given as its X register) - the nearest write of R
    // up to 64 instructions before the CMP at `start` - when nothing in between writes R or C (a call clobbers both when they
    // are caller-saved) and nothing branches into the run after it from outside it: R then holds C zero-extended at the CMP
    private static int? SelectorAlias(IReadOnlyList<Arm64Instruction> body,int start,Arm64Register alias,Arm64Register compared)
    {
        if(compared is not (>= Arm64Register.W0 and <= Arm64Register.W30) || alias is not (>= Arm64Register.X0 and <= Arm64Register.X30))return null;
        var x=Arm64Register.X0+(compared-Arm64Register.W0);
        if(alias==x)return null;
        for(var n=start-1;n>=0 && n>=start-64;n--)
        {
            var i=body[n];
            if(body[n+1].Address!=i.Address+4)return null;
            if(i.Mnemonic is Arm64Mnemonic.BR or Arm64Mnemonic.RET)return null;
            // a call clobbers the caller-saved registers only (x19-x28 survive it)
            static bool Clobbers(Arm64Instruction c,Arm64Register r)=>c.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR
                ? r is <= Arm64Register.X18 or Arm64Register.X30 : Writes(c,r);
            if(i.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR)
            {
                if(Clobbers(i,x) || Clobbers(i,alias))return null;
                continue;
            }
            if(Writes(i,x) && !Writes(i,alias))return null;
            if(!Writes(i,alias))continue;
            if(i is not { Mnemonic: Arm64Mnemonic.MOV, Op1Kind: Arm64OperandKind.Register } || i.Op1Reg!=compared
                || i.Op0Reg!=Arm64Register.W0+(alias-Arm64Register.X0))return null;
            var from=i.Address;var to=body[start].Address;var first=body[n].Address;
            foreach(var b in body)
            {
                if(b.Address>=first && b.Address<to)continue;   // branches inside the run stay inside it
                ulong? t=b.Mnemonic switch
                {
                    Arm64Mnemonic.B=>b.BranchTarget,
                    Arm64Mnemonic.BC=>b.Op0PcRelImm,
                    Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ=>unchecked((ulong)((long)b.Address+b.Op1Imm)),
                    Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ=>unchecked((ulong)((long)b.Address+b.Op2Imm)),
                    _=>null
                };
                if(t>from && t<=to)return null;
            }
            // a branch inside the run may only go forward within it or leave it (a loop back into it would re-enter past the copy
            // only from inside, which keeps both registers unwritten as checked above)
            return n;
        }
        return null;
    }

    private static int? MaskSeed(IReadOnlyList<Arm64Instruction> body,int start,Arm64Register compared)
    {
        if(compared is not (>= Arm64Register.W0 and <= Arm64Register.W30))return null;
        var x=Arm64Register.X0+(compared-Arm64Register.W0);
        for(var n=start-1;n>=0 && n>=start-12;n--)
        {
            var i=body[n];
            if(body[n+1].Address!=i.Address+4)return null;
            if(!Writes(i,x))continue;
            if(i is not { Mnemonic: Arm64Mnemonic.AND, Op1Kind: Arm64OperandKind.Register, Op2Kind: Arm64OperandKind.Immediate }
               || i.Op0Reg!=compared || i.Op3Kind==Arm64OperandKind.Immediate || i.Op1Reg is not (>= Arm64Register.W0 and <= Arm64Register.W30))return null;
            // nothing may enter (n, start]
            var from=i.Address;var to=body[start].Address;
            foreach(var b in body)
            {
                ulong? t=b.Mnemonic switch
                {
                    Arm64Mnemonic.B or Arm64Mnemonic.BL=>b.BranchTarget,
                    Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ=>unchecked((ulong)((long)b.Address+b.Op1Imm)),
                    Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ=>unchecked((ulong)((long)b.Address+b.Op2Imm)),
                    _=>null
                };
                if(b.Mnemonic!=Arm64Mnemonic.BL && t>from && t<=to)return null;
            }
            return n;
        }
        return null;
    }

    // (2026-12-04 gap-boot) whether an instruction writes the general register r (its X or W view, or a writeback base)
    private static bool Writes(Arm64Instruction i,Arm64Register r)
    {
        static Arm64Register X(Arm64Register w)=>w is >= Arm64Register.W0 and <= Arm64Register.W30 ? Arm64Register.X0+(w-Arm64Register.W0) : w;
        if(i.Mnemonic is Arm64Mnemonic.CMP or Arm64Mnemonic.CMN or Arm64Mnemonic.TST or Arm64Mnemonic.B or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ
           or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ) return false;
        if(PlainStore(i)) return false;
        if(i.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR) return true;
        if(i.MemIndexMode is Arm64MemoryIndexMode.PreIndex or Arm64MemoryIndexMode.PostIndex && X(i.MemBase)==r) return true;
        return X(i.Op0Reg)==r || i.Mnemonic is Arm64Mnemonic.LDP or Arm64Mnemonic.LDPSW && X(i.Op1Reg)==r;
    }

    // a store with an immediate offset and no writeback: it writes neither the flags nor any register
    private static bool PlainStore(Arm64Instruction i)
        => i.Mnemonic is Arm64Mnemonic.STR or Arm64Mnemonic.STRB or Arm64Mnemonic.STRH or Arm64Mnemonic.STUR
               or Arm64Mnemonic.STURB or Arm64Mnemonic.STURH or Arm64Mnemonic.STP
           && i.MemIndexMode==Arm64MemoryIndexMode.Offset && i.MemAddendReg==Arm64Register.INVALID;

    // `cmp wS, #imm; b.ls` (or `cmp wS, #imm-1; b.lo`) right before a branch into a dispatch guarded by `cmp wS, #imm; b.hi`
    private static bool DuplicatedGuard(IReadOnlyList<Arm64Instruction> body,Arm64Instruction branch,Arm64Instruction cmp,
        Arm64Instruction? maskCopySeed=null)
    {
        if(branch.Mnemonic!=Arm64Mnemonic.B || branch.MnemonicConditionCode is not (Arm64ConditionCode.LS or Arm64ConditionCode.CC))return false;
        var at=-1;
        for(var n=0;n<body.Count;n++)if(body[n].Address==branch.Address){at=n;break;}
        if(at<1)return false;
        // (2026-12-04 gap-boot) plain stores may sit between the duplicated compare and its branch (strb w8, [sp, #0xc])
        var checkAt=at-1;
        while(checkAt>0 && PlainStore(body[checkAt]) && body[checkAt].Address+4==body[checkAt+1].Address)checkAt--;
        var check=body[checkAt];
        if(check.Address+4!=body[checkAt+1].Address || check.Mnemonic!=Arm64Mnemonic.CMP || check.Op0Reg!=cmp.Op0Reg
            || check.Op1Kind!=Arm64OperandKind.Immediate)return false;
        // an index copied by re-masking the selector's source needs the same mask right before the duplicated compare too
        if(maskCopySeed is { } seed && !(checkAt>=1 && body[checkAt-1] is { Mnemonic: Arm64Mnemonic.AND, Op1Kind: Arm64OperandKind.Register,
                Op2Kind: Arm64OperandKind.Immediate } dupSeed && dupSeed.Address+4==check.Address && dupSeed.Op0Reg==seed.Op0Reg
                && dupSeed.Op1Reg==seed.Op1Reg && dupSeed.Op2Imm==seed.Op2Imm && dupSeed.Op3Kind!=Arm64OperandKind.Immediate))return false;
        return branch.MnemonicConditionCode==Arm64ConditionCode.LS ? check.Op1Imm<=cmp.Op1Imm : check.Op1Imm<=cmp.Op1Imm+1;
    }

    // (gap-boot r3) the same proof on every path, loops included (BattleViewSystem.SetupWazaTarget: the inner switch's selector
    // w23 = wazaRange - 8 from `subs w23, w23, #8` on three paths before the loop, the dispatch inside it): walking back from the
    // CMP over fall-through and direct-branch edges, each instruction once, every path must meet a 32-bit write of the selector
    // (the forms ZeroExtendedSeed accepts) before anything else writes it; a call keeps only a callee-saved selector (x19-x28);
    // an instruction that no known edge reaches (a computed jump's target, the function entry) fails, and since a computed
    // jump's targets are not known here every other BR of the function (but a virtual tail call) counts as a predecessor of
    // everything: the walk goes back from each of them too
    private static bool ZeroExtendedAllPaths(IReadOnlyList<Arm64Instruction> body,int start,Arm64Register w)
    {
        if(w is < Arm64Register.W0 or > Arm64Register.W30)return false;
        var x=Arm64Register.X0+(w-Arm64Register.W0);
        var calleeSaved=x is >= Arm64Register.X19 and <= Arm64Register.X28;
        var sources=new Dictionary<ulong,List<int>>();
        for(var n=0;n<body.Count;n++)
        {
            var i=body[n];
            ulong? t=i.Mnemonic switch
            {
                Arm64Mnemonic.B=>i.BranchTarget,
                Arm64Mnemonic.BC=>i.Op0PcRelImm,
                Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ=>unchecked((ulong)((long)i.Address+i.Op1Imm)),
                Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ=>unchecked((ulong)((long)i.Address+i.Op2Imm)),
                _=>null
            };
            if(t is {} v){if(!sources.TryGetValue(v,out var list))sources[v]=list=new();list.Add(n);}
        }
        static bool Unconditional(Arm64Instruction i)=>i.Mnemonic is Arm64Mnemonic.BR or Arm64Mnemonic.RET
            || i.Mnemonic==Arm64Mnemonic.B && i.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL;
        var seen=new HashSet<int>();
        var pending=new Stack<int>();
        var computed=Enumerable.Range(0,body.Count).Where(n=>body[n].Mnemonic==Arm64Mnemonic.BR && !IsTailCall(body,n)).ToList();
        // the predecessors of `at` (false: none known - the entry, or an instruction only a computed jump reaches when there is none)
        bool Into(int at)
        {
            if(at==0)return false;
            var any=false;
            if(sources.TryGetValue(body[at].Address,out var from))foreach(var j in from){any=true;pending.Push(j);}
            if(body[at-1].Address+4==body[at].Address && !Unconditional(body[at-1])){any=true;pending.Push(at-1);}
            return any || computed.Count>0;
        }
        if(!Into(start))return false;
        foreach(var n in computed)pending.Push(n);
        while(pending.TryPop(out var k))
        {
            if(!seen.Add(k))continue;
            if(seen.Count>16384)return false;
            var i=body[k];
            if(i.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR)
            {
                if(!calleeSaved)return false;
            }
            else if(i.Op0Reg==w && !PlainStore(i) && i.Mnemonic is Arm64Mnemonic.LDR or Arm64Mnemonic.LDUR or Arm64Mnemonic.MOV
                        or Arm64Mnemonic.LDRB or Arm64Mnemonic.LDRH or Arm64Mnemonic.LDURB or Arm64Mnemonic.LDURH
                        or Arm64Mnemonic.LDRSB or Arm64Mnemonic.LDRSH or Arm64Mnemonic.LDURSB or Arm64Mnemonic.LDURSH
                        or Arm64Mnemonic.MOVZ or Arm64Mnemonic.ADD or Arm64Mnemonic.SUB
                        or Arm64Mnemonic.ADDS or Arm64Mnemonic.SUBS or Arm64Mnemonic.ANDS
                        or Arm64Mnemonic.AND or Arm64Mnemonic.ORR or Arm64Mnemonic.EOR
                        or Arm64Mnemonic.UBFX or Arm64Mnemonic.SBFX or Arm64Mnemonic.UXTB or Arm64Mnemonic.UXTH
                        or Arm64Mnemonic.SXTB or Arm64Mnemonic.SXTH or Arm64Mnemonic.LSR or Arm64Mnemonic.LSL or Arm64Mnemonic.ASR
                        or Arm64Mnemonic.CSEL or Arm64Mnemonic.CSINC or Arm64Mnemonic.MUL or Arm64Mnemonic.MADD
                    && !(i.MemIndexMode is Arm64MemoryIndexMode.PreIndex or Arm64MemoryIndexMode.PostIndex && i.MemBase==x))
                continue;   // a zero-extending write: this path is proven
            else if(Writes(i,x) || i.Op0Reg==w && !PlainStore(i) && i.Mnemonic is not (Arm64Mnemonic.CMP or Arm64Mnemonic.CMN
                        or Arm64Mnemonic.TST or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ))
                return false;
            if(!Into(k))return false;
        }
        return true;
    }

    // The selector's high bits are zero when its latest definition before the CMP,
    // in straight-line code nothing branches into, writes the W register (any
    // 32-bit write zero-extends). Up to 6 instructions back; X writes reject.
    private static bool ZeroExtendedSeed(IReadOnlyList<Arm64Instruction> body,int start,Arm64Register w)
    {
        var x=Arm64Register.X0+(w-Arm64Register.W0);
        // (BDSP fork) every path into the CMP is followed: the fall-through and each branch to it (a merge point recurses,
        // a few levels deep); on each, the latest write of the selector must be a 32-bit (zero-extending) write.
        var sources=new Dictionary<ulong,List<int>>();
        for(var n=0;n<body.Count;n++)
        {
            var i=body[n];
            ulong? t=i.Mnemonic switch
            {
                Arm64Mnemonic.B or Arm64Mnemonic.BL=>i.BranchTarget,
                Arm64Mnemonic.BC=>i.Op0PcRelImm,
                Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ=>unchecked((ulong)((long)i.Address+i.Op1Imm)),
                Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ=>unchecked((ulong)((long)i.Address+i.Op2Imm)),
                _=>null
            };
            if(t is {} v){if(!sources.TryGetValue(v,out var list))sources[v]=list=new();list.Add(n);}
        }
        static bool Unconditional(Arm64Instruction i)=>i.Mnemonic is Arm64Mnemonic.BR or Arm64Mnemonic.RET
            || i.Mnemonic==Arm64Mnemonic.B && i.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL;
        bool Into(int at,int depth)
        {
            if(depth>3)return false;
            var any=false;
            if(sources.TryGetValue(body[at].Address,out var from))
                foreach(var j in from){any=true;if(j>=at || !Back(j,depth))return false;}   // (a backward branch: a loop - refuse)
            if(at>0 && body[at-1].Address+4==body[at].Address && !Unconditional(body[at-1])){any=true;if(!Back(at,depth))return false;}
            return any;
        }
        // straight back from index s (exclusive) along one path
        bool Back(int s,int depth)
        {
            // (gap-calls) a callee-saved selector (x19-x28) survives calls (AAPCS64): look past them, a little further back
            var calleeSaved=x is >= Arm64Register.X19 and <= Arm64Register.X28;
            for(var k=s-1;k>=0 && k>=s-(calleeSaved?48:8);k--)
            {
                var i=body[k];
                if(i.Address+4!=body[k+1].Address)return false;
                if(k+1<s && sources.ContainsKey(body[k+1].Address))return Into(k+1,depth+1);
                if(i.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR && calleeSaved)continue;
                // (gap-calls) compares READ their first operand, and so do stores without writeback: no write of the selector
                if(i.Mnemonic is Arm64Mnemonic.CMP or Arm64Mnemonic.CMN or Arm64Mnemonic.TST)continue;
                if(PlainStore(i))continue;
                if(i.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR || Unconditional(i))return false;
                if(i.Op0Reg==x)return false;
                if(i.Op0Reg==w)
                    return i.Mnemonic is Arm64Mnemonic.LDR or Arm64Mnemonic.LDUR or Arm64Mnemonic.MOV
                        or Arm64Mnemonic.LDRB or Arm64Mnemonic.LDRH or Arm64Mnemonic.LDURB or Arm64Mnemonic.LDURH
                        or Arm64Mnemonic.LDRSB or Arm64Mnemonic.LDRSH or Arm64Mnemonic.LDURSB or Arm64Mnemonic.LDURSH
                        or Arm64Mnemonic.MOVZ or Arm64Mnemonic.ADD or Arm64Mnemonic.SUB
                        or Arm64Mnemonic.ADDS or Arm64Mnemonic.SUBS or Arm64Mnemonic.ANDS
                        or Arm64Mnemonic.AND or Arm64Mnemonic.ORR or Arm64Mnemonic.EOR
                        or Arm64Mnemonic.UBFX or Arm64Mnemonic.SBFX or Arm64Mnemonic.UXTB or Arm64Mnemonic.UXTH
                        or Arm64Mnemonic.SXTB or Arm64Mnemonic.SXTH or Arm64Mnemonic.LSR or Arm64Mnemonic.LSL or Arm64Mnemonic.ASR
                        or Arm64Mnemonic.CSEL or Arm64Mnemonic.CSINC or Arm64Mnemonic.MUL or Arm64Mnemonic.MADD;
                // a second destination (LDP) or a store/compare never writes Op0 of interest here
                if(i.Mnemonic is Arm64Mnemonic.LDP or Arm64Mnemonic.LDPSW && (i.Op1Reg==w || i.Op1Reg==x))return false;
            }
            return false;
        }
        return Into(start,0);
    }

    // (BDSP fork) the base register's definitions that REACH this load (backward over fall-through and branch edges): every one an
    // `add reg, reg, #imm` right after `adrp reg, page`, all giving the same address (the table base recomputed on several paths)
    private static (Arm64Instruction Page,Arm64Instruction Add)? ReachingBase(IReadOnlyList<Arm64Instruction> body,int use,Arm64Register register)
    {
        if(register is < Arm64Register.X0 or > Arm64Register.X30)return null;
        var w=Arm64Register.W0+(register-Arm64Register.X0);
        var index=new Dictionary<ulong,int>();
        for(var n=0;n<body.Count;n++)index[body[n].Address]=n;
        var into=new Dictionary<int,List<int>>();
        for(var n=0;n<body.Count;n++)
        {
            var i=body[n];
            ulong? t=i.Mnemonic switch
            {
                Arm64Mnemonic.B=>i.BranchTarget,
                Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ=>unchecked((ulong)((long)i.Address+i.Op1Imm)),
                Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ=>unchecked((ulong)((long)i.Address+i.Op2Imm)),
                _=>null
            };
            if(t is {} v && index.TryGetValue(v,out var k)){if(!into.TryGetValue(k,out var l))into[k]=l=new();l.Add(n);}
        }
        static bool Unconditional(Arm64Instruction i)=>i.Mnemonic is Arm64Mnemonic.BR or Arm64Mnemonic.RET
            || i.Mnemonic==Arm64Mnemonic.B && i.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL;
        (Arm64Instruction,Arm64Instruction)? found=null;ulong? value=null;
        var seen=new HashSet<int>();var pending=new Stack<int>();
        // predecessors of instruction n: n-1 (fall-through) and every branch into n
        void Preds(int n)
        {
            if(n>0 && body[n-1].Address+4==body[n].Address && !Unconditional(body[n-1]))pending.Push(n-1);
            if(into.TryGetValue(n,out var l))foreach(var p in l)pending.Push(p);
        }
        Preds(use);
        while(pending.Count>0)
        {
            var n=pending.Pop();
            if(!seen.Add(n))continue;
            if(seen.Count>4096)return null;
            var i=body[n];
            if(i.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR && register is >= Arm64Register.X0 and <= Arm64Register.X18)return null;
            var writes=i.Op0Kind==Arm64OperandKind.Register && (i.Op0Reg==register || i.Op0Reg==w)
                && i.Mnemonic is not (Arm64Mnemonic.STR or Arm64Mnemonic.STRB or Arm64Mnemonic.STRH or Arm64Mnemonic.STP or Arm64Mnemonic.STUR
                    or Arm64Mnemonic.CMP or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ
                    or Arm64Mnemonic.BR or Arm64Mnemonic.BLR)
                || i.Mnemonic is Arm64Mnemonic.LDP && i.Op1Kind==Arm64OperandKind.Register && i.Op1Reg==register;
            if(!writes){Preds(n);if(n==0)return null;continue;}
            if(i.Mnemonic!=Arm64Mnemonic.ADD || i.Op1Reg!=register || i.Op2Kind!=Arm64OperandKind.Immediate || n==0
                || body[n-1] is not { Mnemonic: Arm64Mnemonic.ADRP } adrp || adrp.Op0Reg!=register)return null;
            var address=unchecked((ulong)((long)(adrp.Address&~0xfffUL)+adrp.Op1Imm+i.Op2Imm));
            if(value!=null && value!=address)return null;
            value=address;found=(adrp,i);
        }
        return found;
    }

    private static (Arm64Instruction Page,Arm64Instruction Add)? HoistedBase(IReadOnlyList<Arm64Instruction> body,Arm64Register register)
    {
        if(register is < Arm64Register.X0 or > Arm64Register.X30)return null;
        var w=Arm64Register.W0+(register-Arm64Register.X0);
        // (callee-saved restores from SP on the way out - ldp x22, x21, [sp, #0x20] before ret - are not writers that reach a dispatch)
        static bool Restore(Arm64Instruction x)=>x.Mnemonic is Arm64Mnemonic.LDP or Arm64Mnemonic.LDR && x.MemBase==Arm64Register.X31;
        var writers=body.Where(x=>!Restore(x) && x.Op0Kind==Arm64OperandKind.Register && (x.Op0Reg==register || x.Op0Reg==w)
            && x.Mnemonic is not (Arm64Mnemonic.STR or Arm64Mnemonic.STRB or Arm64Mnemonic.STRH or Arm64Mnemonic.STP or Arm64Mnemonic.STUR
                or Arm64Mnemonic.CMP or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ or Arm64Mnemonic.BR or Arm64Mnemonic.BLR)).ToList();
        // (a load pair's second register counts too)
        if(body.Any(x=>x.Mnemonic==Arm64Mnemonic.LDP && !Restore(x) && x.Op1Kind==Arm64OperandKind.Register && x.Op1Reg==register))return null;
        if(writers.Count!=2 || writers[0].Mnemonic!=Arm64Mnemonic.ADRP || writers[1].Mnemonic!=Arm64Mnemonic.ADD
            || writers[1].Address!=writers[0].Address+4 || writers[1].Op1Reg!=register
            || writers[1].Op2Kind!=Arm64OperandKind.Immediate || writers[1].Op2Imm is <0 or >4095
            || writers[1].Op3Kind==Arm64OperandKind.Immediate && writers[1].Op3Imm!=0)return null;
        return (writers[0],writers[1]);
    }

    // a register-only data-processing instruction that sets no flags and touches no memory
    private static bool ScheduledAlu(Arm64Instruction i)
        => ScheduledLoad(i) || i.Mnemonic is Arm64Mnemonic.AND or Arm64Mnemonic.ORR or Arm64Mnemonic.EOR or Arm64Mnemonic.ADD or Arm64Mnemonic.SUB
               or Arm64Mnemonic.LSL or Arm64Mnemonic.LSR or Arm64Mnemonic.ASR or Arm64Mnemonic.MUL
               or Arm64Mnemonic.CSET or Arm64Mnemonic.CSEL or Arm64Mnemonic.CSINC
               or Arm64Mnemonic.SXTW or Arm64Mnemonic.SXTB or Arm64Mnemonic.SXTH or Arm64Mnemonic.UXTB or Arm64Mnemonic.UXTH
           && i.MemBase==Arm64Register.INVALID
           && i.Op1Kind is Arm64OperandKind.Register or Arm64OperandKind.Immediate or Arm64OperandKind.None
           && i.Op2Kind is Arm64OperandKind.Register or Arm64OperandKind.Immediate or Arm64OperandKind.None;

    // (BDSP) a plain load scheduled into the dispatch (ldr x20, [x19, #0x20] - the coroutine's next field): no writeback,
    // immediate offset, one general destination; lifted in order (it faults exactly where the original would)
    private static bool ScheduledLoad(Arm64Instruction i)
        => i.Mnemonic is Arm64Mnemonic.LDR or Arm64Mnemonic.LDRB or Arm64Mnemonic.LDRH or Arm64Mnemonic.LDRSW
               or Arm64Mnemonic.LDUR or Arm64Mnemonic.LDURB or Arm64Mnemonic.LDURH
               // (gap-calls) sign-extending byte/halfword loads (ldrsb x8, [x20, #0x39])
               or Arm64Mnemonic.LDRSB or Arm64Mnemonic.LDRSH or Arm64Mnemonic.LDURSB or Arm64Mnemonic.LDURSH or Arm64Mnemonic.LDURSW
           && i.MemIndexMode==Arm64MemoryIndexMode.Offset && i.MemAddendReg==Arm64Register.INVALID
           && i.MemBase is >= Arm64Register.X0 and <= Arm64Register.X30 or Arm64Register.X31;

    // (gap-calls) scalar FP arithmetic whose operands are all S/D registers
    private static bool ScalarFloatingPoint(Arm64Instruction i)
    {
        static bool Fp(Arm64OperandKind kind,Arm64Register r)=>kind==Arm64OperandKind.None
            || kind==Arm64OperandKind.Register && r is >= Arm64Register.S0 and <= Arm64Register.S31 or >= Arm64Register.D0 and <= Arm64Register.D31;
        return i.Mnemonic is Arm64Mnemonic.FADD or Arm64Mnemonic.FSUB or Arm64Mnemonic.FMUL or Arm64Mnemonic.FDIV
                   or Arm64Mnemonic.FNEG or Arm64Mnemonic.FABS or Arm64Mnemonic.FCVT
               && i.MemBase==Arm64Register.INVALID && Fp(i.Op1Kind,i.Op1Reg) && Fp(i.Op2Kind,i.Op2Reg) && i.Op3Kind==Arm64OperandKind.None;
    }

    private static bool IndependentConstant(Arm64Instruction i)
        => i.Mnemonic==Arm64Mnemonic.NOP || i.Mnemonic==Arm64Mnemonic.FMOV
            && i.Op1Kind==Arm64OperandKind.FloatingPointImmediate
            && (i.Op0Reg is >=Arm64Register.S0 and <=Arm64Register.S31
                || i.Op0Reg is >=Arm64Register.D0 and <=Arm64Register.D31);
}
