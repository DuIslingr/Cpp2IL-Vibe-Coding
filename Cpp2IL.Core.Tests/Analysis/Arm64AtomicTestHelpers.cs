using System.Collections.Generic;

namespace Cpp2IL.Core.Tests.Analysis;

// The CAS helper table Arm64AtomicCompareExchangeRecovery.Run scans from the binary: the fixtures' call target 0xACC538 is the
// generic helper (not the reference-only BDSP variant); any other target is unknown
internal static class Arm64AtomicTestHelpers
{
    public static readonly Dictionary<ulong, (byte[] Body, bool ReferenceOnly)> Known = new() { [0xACC538] = ([], false) };
}
