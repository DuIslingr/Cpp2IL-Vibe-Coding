using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Utils;

// (gap-e2e) the instance fields of a struct stored inline (an array element, a field behind a ref) with their offsets from the
// start of the value: the metadata offsets of a plain struct, or the per-instantiation layout of a closed generic value type
// (ValueTuple`3<int, int, int>: Item1 0, Item2 4, Item3 8, size 12 - its definition's metadata offsets are the shared zeros).
// A field is matched through its definition: every ConcreteGenericFieldAnalysisContext of one instantiation is a fresh object.
public static class StructElementLayout
{
    public sealed record Leaf(FieldAnalysisContext Field, long Offset, long Width);

    public static (IReadOnlyList<Leaf> Fields, long Size)? Of(TypeAnalysisContext? type, int pointerSize = 8)
    {
        if (type is not { IsValueType: true, IsEnumType: false } || TypeSizes.IsScalarValueType(type)) return null;
        if (type is GenericInstanceTypeAnalysisContext)
        {
            if (type.HasAnyGenericParameters() || ClosedGenericValueLayout.LayoutFields(type, pointerSize) is not { } closed) return null;
            return (closed.Fields.Select(f => new Leaf(f.Field, f.Offset, f.Size)).ToList(), closed.Size);
        }
        if (type.HasAnyGenericParameters() || TypeSizes.UnboxedSize(type, pointerSize) is not (var size and > 0)) return null;
        return (type.Fields.Where(f => !f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0)
            .Select(f => new Leaf(f, f.Offset, f.FieldType.IsValueType ? TypeSizes.UnboxedSize(f.FieldType, pointerSize) : pointerSize)).ToList(), size);
    }

    public static FieldAnalysisContext Definition(FieldAnalysisContext field)
        => field is ConcreteGenericFieldAnalysisContext concrete ? Definition(concrete.BaseFieldContext) : field;

    public static bool SameField(FieldAnalysisContext a, FieldAnalysisContext b) => ReferenceEquals(Definition(a), Definition(b));

    // the leaf of the layout that is this field (of this struct type), else null
    public static Leaf? Find(IReadOnlyList<Leaf> fields, FieldAnalysisContext field)
        => fields.FirstOrDefault(l => SameField(l.Field, field));
}
