using System;
using System.Buffers.Binary;

namespace Cpp2IL.Core.Utils;

// (BDSP fork) SHA-1 in managed code (FIPS 180-4), only for public key tokens: AsmResolver derives them with
// System.Security.Cryptography.SHA1, i.e. the platform's OpenSSL, which Android does not give a shell process.
public static class ManagedSha1
{
    public static byte[] HashData(ReadOnlySpan<byte> data)
    {
        uint h0 = 0x67452301, h1 = 0xEFCDAB89, h2 = 0x98BADCFE, h3 = 0x10325476, h4 = 0xC3D2E1F0;
        var total = ((data.Length + 8) / 64 + 1) * 64;
        var msg = new byte[total];
        data.CopyTo(msg);
        msg[data.Length] = 0x80;
        BinaryPrimitives.WriteUInt64BigEndian(msg.AsSpan(total - 8), (ulong)data.Length * 8);
        var w = new uint[80];
        for (var off = 0; off < total; off += 64)
        {
            for (var i = 0; i < 16; i++) w[i] = BinaryPrimitives.ReadUInt32BigEndian(msg.AsSpan(off + 4 * i));
            for (var i = 16; i < 80; i++) { var x = w[i - 3] ^ w[i - 8] ^ w[i - 14] ^ w[i - 16]; w[i] = (x << 1) | (x >> 31); }
            uint a = h0, b = h1, c = h2, d = h3, e = h4;
            for (var i = 0; i < 80; i++)
            {
                uint f, k;
                if (i < 20) { f = (b & c) | (~b & d); k = 0x5A827999; }
                else if (i < 40) { f = b ^ c ^ d; k = 0x6ED9EBA1; }
                else if (i < 60) { f = (b & c) | (b & d) | (c & d); k = 0x8F1BBCDC; }
                else { f = b ^ c ^ d; k = 0xCA62C1D6; }
                var t = ((a << 5) | (a >> 27)) + f + e + k + w[i];
                e = d; d = c; c = (b << 30) | (b >> 2); b = a; a = t;
            }
            h0 += a; h1 += b; h2 += c; h3 += d; h4 += e;
        }
        var result = new byte[20];
        BinaryPrimitives.WriteUInt32BigEndian(result, h0); BinaryPrimitives.WriteUInt32BigEndian(result.AsSpan(4), h1);
        BinaryPrimitives.WriteUInt32BigEndian(result.AsSpan(8), h2); BinaryPrimitives.WriteUInt32BigEndian(result.AsSpan(12), h3);
        BinaryPrimitives.WriteUInt32BigEndian(result.AsSpan(16), h4);
        return result;
    }

    // ECMA-335 II.6.2.1.3: the token is the low 8 bytes of the SHA-1 of the public key, reversed
    public static byte[] PublicKeyToken(byte[] publicKey)
    {
        var hash = HashData(publicKey);
        var token = new byte[8];
        for (var i = 0; i < 8; i++) token[i] = hash[hash.Length - 1 - i];
        return token;
    }
}
