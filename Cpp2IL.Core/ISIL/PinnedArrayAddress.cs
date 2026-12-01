using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.ISIL;

// (BDSP fork) `fixed (T* p = array)`: the address of array[0] as an unmanaged pointer, pinned for the rest of the method
// (a pinned byref local, like C# emits). The caller keeps the original null / empty checks around it.
public sealed record PinnedArrayAddress(LocalVariable Array, TypeAnalysisContext ElementType) : IOperand
{
    public override string ToString() => "&pinned " + Array.Name + "[0]";
}
