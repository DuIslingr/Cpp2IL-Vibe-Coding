using System.Linq;
using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Logging;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL;
using LibCpp2IL.NintendoSwitch;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) Native functions that have exception landing pads: IL2CPP compiles every try/catch and try/finally to a C++
// try/catch, whose handler code is reached only by unwinding. The recovered control flow never contains it, so a recovered
// body silently loses its catch (an exception the original handles escapes) or its finally (not run when an exception passes
// through). Such methods are refused instead (corpus fuzz: Arith.Checked threw the OverflowException its catch returns -1 for).
//
// The set comes from the binary's own unwind tables: .eh_frame_hdr's sorted FDE table (ELF: PT_GNU_EH_FRAME; a Switch NSO:
// its MOD0 header), each FDE's LSDA (CIE augmentation 'L'), and the LSDA's call-site table - a function counts when any call
// site has a landing pad. Unreadable tables give an empty set (nothing refused), never a partial guess about one function.
public static class NativeExceptionHandlers
{
    // one LSDA call-site record, absolute addresses: calls in [Start, Start+Length) unwind to LandingPad (0 = none: propagate)
    public readonly record struct CallSite(ulong Start, ulong Length, ulong LandingPad, ulong Action);

    private static readonly ConditionalWeakTable<Il2CppBinary, Dictionary<ulong, List<CallSite>>> Cache = new();

    public static bool Disabled => Environment.GetEnvironmentVariable("CPP2IL_RECOVER_NATIVE_EH") == "1";

    public static bool HasLandingPads(MethodAnalysisContext method)
        => method.UnderlyingPointer != 0 && Tables(method.AppContext.Binary).ContainsKey(method.UnderlyingPointer);

    // (2026-11-30) the call-site table of a function with landing pads (null for any other function)
    public static List<CallSite>? CallSites(MethodAnalysisContext method)
        => method.UnderlyingPointer != 0 && Tables(method.AppContext.Binary).TryGetValue(method.UnderlyingPointer, out var sites) ? sites : null;

    public static HashSet<ulong> For(Il2CppBinary binary) => Tables(binary).Keys.ToHashSet();

    private static Dictionary<ulong, List<CallSite>> Tables(Il2CppBinary binary)
    {
        LibCpp2IL.LockProfiler.Enter(Cache, "NativeExceptionHandlers.Cache");
        try
        {
            if (Cache.TryGetValue(binary, out var tables))
                return tables;
            try
            {
                tables = new Reader(binary).Scan();
            }
            catch (Exception e)
            {
                Logger.WarnNewline($"Native exception tables unreadable ({e.Message}); no method is refused for handlers", "EH");
                tables = new Dictionary<ulong, List<CallSite>>();
            }
            Logger.InfoNewline($"Native exception tables: {tables.Count} functions with landing pads", "EH");
            Cache.Add(binary, tables);
            return tables;
        }
        finally { System.Threading.Monitor.Exit(Cache); }
    }

    private sealed class Reader(Il2CppBinary binary)
    {
        private readonly byte[] _raw = binary.GetRawBinaryContent().ToArray();

        private long Off(ulong va)
        {
            if (!binary.TryMapVirtualAddressToRaw(va, out var raw) || raw < 0 || raw >= _raw.Length)
                throw new InvalidOperationException($"unmapped 0x{va:X}");
            return raw;
        }

        private byte U8(ulong va) => _raw[Off(va)];
        private uint U32(ulong va) => BitConverter.ToUInt32(_raw, checked((int)Off(va)));
        private int S32(ulong va) => BitConverter.ToInt32(_raw, checked((int)Off(va)));

        private ulong Uleb(ref ulong va)
        {
            ulong result = 0;
            for (var shift = 0; shift < 64; shift += 7)
            {
                var b = U8(va++);
                result |= (ulong)(b & 0x7f) << shift;
                if (b < 0x80) return result;
            }
            throw new InvalidOperationException("bad uleb128");
        }

        private long Sleb(ref ulong va)
        {
            long result = 0;
            var shift = 0;
            while (shift < 64)
            {
                var b = U8(va++);
                result |= (long)(b & 0x7f) << shift;
                shift += 7;
                if (b < 0x80)
                    return (b & 0x40) != 0 && shift < 64 ? result | -(1L << shift) : result;
            }
            throw new InvalidOperationException("bad sleb128");
        }

        // a DW_EH_PE-encoded value; raw: the stored number without its pcrel/datarel base (call-site table offsets)
        private ulong? Encoded(ref ulong va, byte encoding, ulong dataRel = 0, bool raw = false)
        {
            if (encoding == 0xff) return null;
            var at = va;
            ulong value;
            switch (encoding & 0x0f)
            {
                case 0x00: case 0x04: value = BitConverter.ToUInt64(_raw, checked((int)Off(va))); va += 8; break;
                case 0x01: value = Uleb(ref va); break;
                case 0x02: value = BitConverter.ToUInt16(_raw, checked((int)Off(va))); va += 2; break;
                case 0x03: value = U32(va); va += 4; break;
                case 0x09: value = unchecked((ulong)Sleb(ref va)); break;
                case 0x0a: value = unchecked((ulong)BitConverter.ToInt16(_raw, checked((int)Off(va)))); va += 2; break;
                case 0x0b: value = unchecked((ulong)(long)S32(va)); va += 4; break;
                case 0x0c: value = BitConverter.ToUInt64(_raw, checked((int)Off(va))); va += 8; break;
                default: throw new InvalidOperationException($"pointer encoding 0x{encoding:X2}");
            }
            if (raw) return value;
            return (encoding & 0x70) switch
            {
                0x00 => value,
                0x10 => unchecked(value + at),
                0x30 => unchecked(value + dataRel),
                _ => throw new InvalidOperationException($"pointer application 0x{encoding:X2}"),
            };
        }

        private ulong EhFrameHeader()
        {
            // ELF: the PT_GNU_EH_FRAME program header
            if (_raw.Length > 0x40 && _raw[0] == 0x7f && _raw[1] == (byte)'E' && _raw[2] == (byte)'L' && _raw[3] == (byte)'F' && _raw[4] == 2)
            {
                var phoff = BitConverter.ToUInt64(_raw, 0x20);
                int size = BitConverter.ToUInt16(_raw, 0x36), count = BitConverter.ToUInt16(_raw, 0x38);
                for (var i = 0; i < count; i++)
                {
                    var at = checked((int)phoff + i * size);
                    if (BitConverter.ToUInt32(_raw, at) == 0x6474e550)
                        return BitConverter.ToUInt64(_raw, at + 0x10);
                }
                throw new InvalidOperationException("no PT_GNU_EH_FRAME");
            }
            // Switch NSO: the module header (MOD0) its text starts by pointing at
            if (binary is NsoFile)
            {
                var mod0 = U32(4);
                if (U32(mod0) != 0x30444F4D) throw new InvalidOperationException("no MOD0");
                return unchecked(mod0 + (ulong)(long)S32(mod0 + 16));
            }
            throw new InvalidOperationException("unsupported binary format");
        }

        private readonly Dictionary<ulong, (byte Lsda, byte Fde)> _cies = new();

        private (byte Lsda, byte Fde) Cie(ulong at)
        {
            if (_cies.TryGetValue(at, out var known)) return known;
            var q = at + 8;
            var version = U8(q++);
            var augmentation = new List<char>();
            while (U8(q) != 0) augmentation.Add((char)U8(q++));
            q++;
            Uleb(ref q);
            Sleb(ref q);
            if (version == 1) q++; else Uleb(ref q);
            byte lsda = 0xff, fde = 0;
            if (augmentation.Count > 0 && augmentation[0] == 'z')
            {
                Uleb(ref q);
                foreach (var letter in augmentation.GetRange(1, augmentation.Count - 1))
                    switch (letter)
                    {
                        case 'P': var personality = U8(q++); Encoded(ref q, personality); break;
                        case 'L': lsda = U8(q++); break;
                        case 'R': fde = U8(q++); break;
                        case 'S': case 'B': break;
                        default: throw new InvalidOperationException($"CIE augmentation '{letter}'");
                    }
            }
            return _cies[at] = (lsda, fde);
        }

        public Dictionary<ulong, List<CallSite>> Scan()
        {
            var result = new Dictionary<ulong, List<CallSite>>();
            var header = EhFrameHeader();
            if (U8(header) != 1) throw new InvalidOperationException("eh_frame_hdr version");
            byte pointerEncoding = U8(header + 1), countEncoding = U8(header + 2), tableEncoding = U8(header + 3);
            var p = header + 4;
            Encoded(ref p, pointerEncoding);
            var count = Encoded(ref p, countEncoding) ?? 0;
            if (tableEncoding != 0x3b) throw new InvalidOperationException($"FDE table encoding 0x{tableEncoding:X2}");
            for (ulong i = 0; i < count; i++)
            {
                var entry = p + i * 8;
                var start = Encoded(ref entry, tableEncoding, header)!.Value;
                var fde = Encoded(ref entry, tableEncoding, header)!.Value;
                var (lsdaEncoding, fdeEncoding) = Cie(fde + 4 - U32(fde + 4));
                if (lsdaEncoding == 0xff) continue;
                var q = fde + 8;
                var pcBegin = Encoded(ref q, fdeEncoding)!.Value;
                Encoded(ref q, (byte)(fdeEncoding & 0x0f));
                Uleb(ref q);
                if (Encoded(ref q, lsdaEncoding) is not { } lsda || lsda == 0) continue;
                var sites = CallSiteTable(lsda, pcBegin);
                if (sites.Any(c => c.LandingPad != 0)) result[start] = sites;
            }
            return result;
        }

        private List<CallSite> CallSiteTable(ulong lsda, ulong function)
        {
            var r = lsda;
            var landingPadBase = U8(r++);
            var lpStart = landingPadBase != 0xff ? Encoded(ref r, landingPadBase) ?? function : function;
            var typeEncoding = U8(r++);
            if (typeEncoding != 0xff) Uleb(ref r);
            var callSiteEncoding = U8(r++);
            var length = Uleb(ref r);
            var end = r + length;
            var sites = new List<CallSite>();
            while (r < end)
            {
                var start = Encoded(ref r, callSiteEncoding, raw: true) ?? 0;
                var size = Encoded(ref r, callSiteEncoding, raw: true) ?? 0;
                var pad = Encoded(ref r, callSiteEncoding, raw: true) ?? 0;
                var action = Uleb(ref r);
                sites.Add(new CallSite(function + start, size, pad != 0 ? lpStart + pad : 0, action));
            }
            return sites;
        }
    }
}
