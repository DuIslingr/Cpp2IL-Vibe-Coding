namespace Cpp2IL.Core.ISIL;

// (gap-dispatch r11) `fixed (char* p = s)`: the address of the string's first char as an unmanaged pointer (null for a null
// string), the string pinned for the rest of the method (a pinned string local + RuntimeHelpers.OffsetToStringData, like C#).
public sealed record PinnedStringAddress(LocalVariable Text) : IOperand
{
    public override string ToString() => "&pinned " + Text.Name + "[0]";
}
