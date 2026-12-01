using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.ISIL;

// (BDSP fork) a read/write through an unmanaged pointer: *(Element*)(Base + Index*Scale + Addend) - emitted as ldind/stind (or
// ldobj/stobj) of Element over native-int address arithmetic. Only for pointer-typed bases (fixed buffers, T* parameters).
public sealed record PointerAccess(LocalVariable Base, IOperand? Index, long Scale, long Addend, TypeAnalysisContext Element) : IOperand
{
    public override string ToString() => $"*({Element.FullName}*)({Base}{(Index != null ? $" + {Index}*{Scale}" : "")}{(Addend != 0 ? $" + {Addend}" : "")})";
}
