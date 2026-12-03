using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// (BDSP gap-classmeta) Static field storage of a generic class instance (Il2CppStaticFields&lt;Foo`1&lt;T&gt;&gt;): shared
/// generic code reads <c>klass->static_fields</c> of the class it got from the RGCTX, but the metadata keeps offset 0 for every
/// field of a generic definition. IL2CPP lays each instantiation's normal statics out itself (Class::LayoutFieldsLocked:
/// declaration order, each at its natural alignment, thread statics and literals elsewhere), so the storage is recomputed here
/// per instantiation. Only a proven prefix is returned: the layout stops at the first field whose size is unknown (an open
/// value type, an explicit/packed struct), and a type with thread statics or RVA statics is refused whole.
/// </summary>
public static class GenericStaticFieldLayout
{
    public static IReadOnlyList<GenericInstanceFieldLayout.FieldStorage>? Fields(GenericInstanceTypeAnalysisContext owner)
    {
        var definition = owner.GenericType;
        if (definition.GenericParameters.Count == 0 || owner.GenericArguments.Count != definition.GenericParameters.Count)
            return null;
        var pointerSize = owner.AppContext.Binary.PointerSizeBytes;
        if (pointerSize is not (4 or 8)) return null;
        // closed arguments (EmptyArray<long>) give exact field types; an open parameter stands for a reference type in shared
        // code (IL2CPP shares generic code only over references) unless it is constrained to a value type
        foreach (var argument in owner.GenericArguments)
            if (argument is GenericParameterTypeAnalysisContext parameter
                && (parameter.Attributes & GenericParameterAttributes.NotNullableValueTypeConstraint) != 0)
                return null;
        var statics = definition.Fields.Where(f => f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0).ToArray();
        if (statics.Any(f => (f.Attributes & FieldAttributes.HasFieldRVA) != 0
                || f.HasCustomAttributeWithFullName("System.ThreadStaticAttribute")
                || f.CustomAttributes == null && f.AttributeTypes == null /* attributes unknown: [ThreadStatic] not excluded */))
            return null;
        var result = new List<GenericInstanceFieldLayout.FieldStorage>();
        long end = 0;
        foreach (var original in statics)
        {
            var field = new ConcreteGenericFieldAnalysisContext(original, owner);
            if (field.FieldType.IsValueType && field.FieldType.HasAnyGenericParameters()) break;
            var layout = GenericInstanceFieldLayout.SizeAndAlignment(field.FieldType, pointerSize);
            if (layout == null) break;
            var (size, alignment) = layout.Value;
            var offset = (end + alignment - 1) & ~(alignment - 1);
            result.Add(new(field, offset, size));
            end = offset + size;
        }
        return result;
    }

    /// <summary>The one static field stored at <paramref name="offset"/>; with a width, the access must cover exactly it.</summary>
    public static FieldAnalysisContext? FindAtOffset(GenericInstanceTypeAnalysisContext owner, long offset, int nativeWidth)
    {
        var matches = Fields(owner)?.Where(f => f.Offset == offset && (nativeWidth == 0 || f.Size == nativeWidth)).ToArray();
        return matches is [var only] ? only.Field : null;
    }
}
