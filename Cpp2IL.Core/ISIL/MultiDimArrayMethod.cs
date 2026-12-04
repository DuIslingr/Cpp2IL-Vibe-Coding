using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.ISIL;

// (gap-memory r20) the runtime-provided accessor of a multi-dimensional array type (`int[,]::Get(int, int)`, `::Set(int, int, int)`,
// `::Address(int, int)`): the target operand of a Call / CallVoid whose operands are then [target, (destination,) array, indices...,
// (value)]. IlGenerator emits `call instance` of the array type's member reference.
public sealed class MultiDimArrayMethod(ArrayTypeAnalysisContext arrayType, string name) : IOperand
{
    public readonly ArrayTypeAnalysisContext ArrayType = arrayType;
    public readonly string Name = name;

    public override string ToString() => $"{ArrayType.Name}::{Name}";
}
