using System.Collections.Generic;

namespace Cpp2IL.Core.Tests.Analysis;

// The CAS helper table Arm64AtomicCompareExchangeRecovery.Run scans from the binary, as its Original table holds it: the fixtures'
// call targets 0xACC538 and 0xACC55C (Arm64AtomicFieldAddressTests) are the generic helpers (not the reference-only BDSP variant);
// any other target is unknown
internal static class Arm64AtomicTestHelpers
{
    public static readonly Dictionary<ulong, (byte[] Body, bool ReferenceOnly)> Known = new() { [0xACC538] = ([], false), [0xACC55C] = ([], false) };
}
