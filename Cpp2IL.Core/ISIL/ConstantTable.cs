namespace Cpp2IL.Core.ISIL;

// (BDSP fork) a value read from a constant table in read-only data at a bounded index (clang's switch -> lookup table):
// Values[index] - emitted as an IL switch pushing each constant (the default is unreachable behind the native bound check)
public sealed record ConstantTable(IOperand Index, long[] Values, bool Float, bool Unsigned) : IOperand
{
    public override string ToString() => "table[" + Index + "] (" + Values.Length + " entries)";
}
