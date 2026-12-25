using System;
using System.Linq;
using Cpp2IL.Core.Analysis;

namespace Cpp2IL.Core.Tests;

/// <summary>Whether a call's return register still holds the call's result at a later read (LateHfaReturnRecovery).</summary>
public class NativeRegisterFlowTests
{
    private const ulong Base = 0x1000;
    private const uint Bl = 0x94000400, Nop = 0xD503201F, Ret = 0xD65F03C0;
    private const uint FaddS0S1S5 = 0x1E252820, FmulS5S1S0 = 0x1E200825;
    private const uint LdrS1Sp4 = 0xBD4007E1, LdpS0S1Sp = 0x2D4007E0, MovV1V8 = 0x4EA81D01, StrS1Sp4 = 0xBD0007E1, FcmpS1S0 = 0x1E202020;
    private const uint LdrX1Sp8 = 0xF94007E1, StrX1X0 = 0xF9000001, LdrX0X1Post8 = 0xF8408420;
    private const uint BeqPlus8 = 0x54000040, BPlus8 = 0x14000002, CbzX0Plus8 = 0xB4000040, BackMinus8 = 0x54FFFFC1;

    private static NativeRegisterFlow.State Since(uint[] code, int reader, bool simd = true, int number = 1)
        => NativeRegisterFlow.Since(address => address >= Base && (address - Base) / 4 < (ulong)code.Length
            ? BitConverter.GetBytes(code[(address - Base) / 4]) : null, Base, Base + 4 * (ulong)reader, simd, number);

    [Test]
    public void LaneReadStraightAfterTheCallIsIntact()
        => Assert.That(Since([Bl, FmulS5S1S0, FaddS0S1S5, Ret], 2), Is.EqualTo(NativeRegisterFlow.State.Intact));

    // PoketchWindow.IsInRange: the call's lane is used, then a value spilled before the call is loaded back into it
    [TestCase(LdrS1Sp4)]
    [TestCase(LdpS0S1Sp)]
    [TestCase(MovV1V8)]
    public void ValuePutBackAfterTheCallIsRewritten(uint restore)
    {
        uint[] code = [Bl, FmulS5S1S0, restore, FaddS0S1S5, Ret];
        Assert.That(Since(code, 1), Is.EqualTo(NativeRegisterFlow.State.Intact));
        Assert.That(Since(code, 3), Is.EqualTo(NativeRegisterFlow.State.Rewritten));
    }

    [TestCase(StrS1Sp4)]
    [TestCase(FcmpS1S0)]
    [TestCase(LdrX1Sp8)]
    [TestCase(Nop)]
    public void ReadsAndOtherBanksAreNoWrites(uint other)
        => Assert.That(Since([Bl, other, FaddS0S1S5, Ret], 2), Is.EqualTo(NativeRegisterFlow.State.Intact));

    [Test]
    public void WrittenOnOnePathOnlyIsMixed()
        => Assert.That(Since([Bl, BeqPlus8, LdrS1Sp4, FaddS0S1S5, Ret], 3), Is.EqualTo(NativeRegisterFlow.State.Mixed));

    [Test]
    public void WrittenOnBothPathsIsRewritten()
        => Assert.That(Since([Bl, BeqPlus8 + 0x20, LdrS1Sp4, BPlus8, MovV1V8, FaddS0S1S5, Ret], 5), Is.EqualTo(NativeRegisterFlow.State.Rewritten));

    // the reader in a loop whose body writes the register after it
    [Test]
    public void WrittenLaterInTheReadersLoopIsMixed()
        => Assert.That(Since([Bl, FaddS0S1S5, LdrS1Sp4, BackMinus8, Ret], 1), Is.EqualTo(NativeRegisterFlow.State.Mixed));

    [Test]
    public void ReaderNotReachedIsUnknown()
        => Assert.That(Since([Bl, Ret, FaddS0S1S5, Ret], 2), Is.EqualTo(NativeRegisterFlow.State.Unknown));

    [Test]
    public void GeneralRegistersAndWriteBack()
    {
        Assert.That(Since([Bl, CbzX0Plus8, Nop, StrX1X0, Ret], 3, false), Is.EqualTo(NativeRegisterFlow.State.Intact));
        Assert.That(Since([Bl, LdrS1Sp4, StrX1X0, Ret], 2, false), Is.EqualTo(NativeRegisterFlow.State.Intact));
        Assert.That(Since([Bl, LdrX1Sp8, StrX1X0, Ret], 2, false), Is.EqualTo(NativeRegisterFlow.State.Rewritten));
        Assert.That(Since([Bl, LdrX0X1Post8, StrX1X0, Ret], 2, false), Is.EqualTo(NativeRegisterFlow.State.Rewritten));
    }

    // fcmp s8, s0 / fcmp s1, s0 / fcmp s0, #0.0 / mov v1.16b, v8.16b / str s1, [sp, #4] / cmp x20, x1
    [TestCase(0x1E202100u, true, null)]
    [TestCase(FcmpS1S0, true, null)]
    [TestCase(0x1E202008u, true, 0)]
    [TestCase(MovV1V8, true, 8)]
    [TestCase(StrS1Sp4, true, 1)]
    [TestCase(0xEB01029Fu, false, null)]
    public void SingleSourceCountsTheFirstOperandOfCompares(uint word, bool simd, int? expected)
    {
        var native = Disarm.Disassembler.Disassemble(BitConverter.GetBytes(word), Base, new Disarm.Disassembler.Options(true, true, false)).Single();
        Assert.That(NativeRegisterFlow.SingleSource(native, simd), Is.EqualTo(expected));
    }
}
