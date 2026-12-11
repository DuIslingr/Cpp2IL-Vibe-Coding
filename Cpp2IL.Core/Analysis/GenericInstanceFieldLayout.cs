using System.Linq;
using System.Collections.Generic;
using System.Reflection;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

//Resolves field offsets on generic types, which are all 0 in the metadata.
public static class GenericInstanceFieldLayout
{
    public sealed record FieldStorage(FieldAnalysisContext Field,long Offset,long Size);
    // Unlike the legacy open-definition layout, this path retains the declaring
    // generic instance at each inheritance level. Non-generic offsets constrain
    // the layout; unsupported sizes and open parameters are never guessed.
    public static FieldAnalysisContext? FindInheritedFieldAtOffset(TypeAnalysisContext owner, long targetOffset, int nativeWidth = 0)
    {
        if(targetOffset<0 || targetOffset>int.MaxValue || nativeWidth<0)return null;
        // (gap-eh r4) an open receiver (`this` of a generic class's own method): fields typed by a class-constrained parameter
        // or by any reference type are pointer storage in every instantiation - the layout is the same for all of them
        var matches=InheritedFields(owner,allowOpenReferenceFields:owner.HasAnyGenericParameters())?.Where(f=>f.Offset==targetOffset
            && (nativeWidth==0 || nativeWidth==f.Size)).ToArray();
        return matches is {Length:1}?matches[0].Field:null;
    }

    // A per-instantiation view, never write recomputed offsets back to the
    // shared generic definition. Component access needs the WHOLE proven range.
    public static IReadOnlyList<FieldStorage>? InheritedFields(TypeAnalysisContext owner, bool allowOpenReferenceFields = false)
    {
        if(owner.IsValueType)return null;
        var hierarchy = new List<TypeAnalysisContext>();
        var seen = new HashSet<string>();
        for (var type = owner; type != null; type = type.BaseType)
        {
            if (hierarchy.Count >= 64 || !seen.Add(type.FullName))
                return null;
            hierarchy.Add(type);
        }
        if (!allowOpenReferenceFields && !hierarchy.Any(t => t is GenericInstanceTypeAnalysisContext))
            return null;
        if(!ReferenceEquals(hierarchy[^1],owner.AppContext.SystemTypes.SystemObjectType))return null;
        var pointerSize = owner.AppContext.Binary.PointerSizeBytes;
        if (pointerSize is not (4 or 8))
            return null;
        var end = 2L * pointerSize;
        var result=new List<FieldStorage>();
        foreach (var type in hierarchy.AsEnumerable().Reverse())
        {
            var generic = type as GenericInstanceTypeAnalysisContext;
            var definition = generic?.GenericType ?? type;
            if (generic != null && (definition.Attributes & TypeAttributes.LayoutMask) != TypeAttributes.AutoLayout)
                return null; // packing/explicit layout requires separate evidence
            if(generic!=null && definition.Definition is {} metadata
                && (metadata.PackingSize!=0 || metadata.SpecifiedPackingSize!=0
                    || !metadata.ClassSizeIsDefault && metadata.Size is not (0 or -1)))return null;
            foreach (var original in definition.Fields.Where(f => !f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0))
            {
                FieldAnalysisContext field = generic == null ? original : new ConcreteGenericFieldAnalysisContext(original, generic);
                if (field.FieldType.HasAnyGenericParameters()
                        && !(allowOpenReferenceFields && ConstrainedReferenceFieldLayout.IsReferenceStorage(field.FieldType))
                        && !IsParameterFreeEnumStorage(field.FieldType)
                    || GetSizeAndAlignment(field.FieldType, pointerSize) is not { } layout)
                    return null;
                var aligned = (end + layout.Alignment - 1) & ~(layout.Alignment - 1);
                var offset = generic == null ? original.Offset : aligned;
                if (offset < aligned || offset > long.MaxValue - layout.Size)
                    return null;
                result.Add(new(field,offset,layout.Size));
                end = offset + layout.Size;
            }
            // (gap-battleui) a non-generic level's fields sit at metadata offsets; the storage computed for them must also end
            // inside the binary's instance size (proof for a closed generic struct field laid out above)
            if (generic == null && definition.Definition?.RawSizes is { instance_size: > 0 } plain
                && end > plain.instance_size)
                return null;
        }
        return result;
    }

    public static FieldAnalysisContext? FindFieldAtOffset(TypeAnalysisContext definition, long targetOffset)
    {
        var pointerSize = definition.AppContext.Binary.PointerSizeBytes;

        // TODO Support anything outside the trivial case.
        for (var baseType = definition.BaseType; baseType != null; baseType = baseType.BaseType)
            if (baseType.Fields.Any(f => !f.IsStatic))
                return null;

        var offset = 2L * pointerSize;

        foreach (var field in definition.Fields)
        {
            if (field.IsStatic)
                continue;

            if (GetSizeAndAlignment(field.FieldType, pointerSize) is not var (size, alignment))
                return null;

            offset = (offset + alignment - 1) & ~(alignment - 1);

            if (offset == targetOffset)
                return field;

            offset += size;
        }

        return null;
    }

    private static (long Size, long Alignment)? GetSizeAndAlignment(TypeAnalysisContext fieldType, int pointerSize)
        => GetSizeAndAlignment(fieldType, pointerSize, new HashSet<TypeAnalysisContext>());

    // (gap-classmeta) the same storage rule for a static field of a generic instance (GenericStaticFieldLayout)
    internal static (long Size, long Alignment)? SizeAndAlignment(TypeAnalysisContext fieldType, int pointerSize)
        => GetSizeAndAlignment(fieldType, pointerSize);

    private static (long Size, long Alignment)? GetSizeAndAlignment(TypeAnalysisContext fieldType, int pointerSize,
        HashSet<TypeAnalysisContext> active)
    {
        if (fieldType is GenericParameterTypeAnalysisContext or PointerTypeAnalysisContext || !fieldType.IsValueType)
            return (pointerSize, pointerSize);

        if (fieldType.IsEnumType && fieldType.Fields.FirstOrDefault(f => !f.IsStatic) is { } underlying)
            return GetSizeAndAlignment(underlying.FieldType, pointerSize);
        // (BDSP fork) an enum nested in a generic class is itself generic in metadata (BattleViewPlayable<T>.StateType is
        // StateType<T>): its storage is the definition's value__, which no type argument touches
        if (fieldType is GenericInstanceTypeAnalysisContext { GenericType: { IsEnumType: true } enumDefinition }
            && enumDefinition.Fields.FirstOrDefault(f => !f.IsStatic) is { } genericUnderlying
            && !genericUnderlying.FieldType.HasAnyGenericParameters())
            return GetSizeAndAlignment(genericUnderlying.FieldType, pointerSize);

        (long Size, long Alignment)? primitive = fieldType.FullName switch
        {
            "System.Boolean" or "System.Byte" or "System.SByte" => (1, 1),
            "System.Int16" or "System.UInt16" or "System.Char" => (2, 2),
            "System.Int32" or "System.UInt32" or "System.Single" => (4, 4),
            "System.Int64" or "System.UInt64" or "System.Double" => (8, 8),
            "System.IntPtr" or "System.UIntPtr" => (pointerSize, pointerSize),
            _ => null
        };
        if (primitive != null) return primitive;
        // (gap-battleui) a closed generic struct (Nullable<BTLV_WAZA_INFO>, a field of BUIWazaButton under its generic base
        // BUIButtonBase<BUIWazaButton>): IL2CPP lays it out field by field in declaration order; the definition's metadata offsets
        // are all 0, so the instantiation is laid out from its substituted field types (every leaf closed, default packing)
        if (fieldType is GenericInstanceTypeAnalysisContext && !fieldType.HasAnyGenericParameters()
            && ClosedGenericValueLayout.StorageLayout(fieldType, pointerSize) is { } closedValue)
            return closedValue;

        // Derive storage only from a closed, default-packed sequential metadata
        // layout. Validate every offset and the complete unboxed size; neither
        // a type name nor a guessed pointer-sized generic argument is evidence.
        var definition = fieldType.Definition;
        if (definition == null || fieldType.HasAnyGenericParameters()
            || (fieldType.Attributes & TypeAttributes.LayoutMask) != TypeAttributes.SequentialLayout
            || active.Count >= 16)
            return null;
        // (gap-eh r4) a specified Pack only caps each field's alignment (DPData.DigPos: Pack = 4 over two shorts changes nothing);
        // the metadata offsets below are still checked one by one, and the complete size against the native unboxed size
        long pack = !definition.PackingSizeIsDefault && definition.PackingSize != 0 ? definition.PackingSize
            : definition.SpecifiedPackingSize != 0 ? definition.SpecifiedPackingSize : 0;
        if (!definition.PackingSizeIsDefault && definition.PackingSize != 0 && definition.SpecifiedPackingSize != 0
            && definition.PackingSize != definition.SpecifiedPackingSize || !active.Add(fieldType))
            return null;
        try
        {
            var fields = fieldType.Fields.Where(f => !f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0).ToArray();
            var native = TypeSizes.UnboxedSize(fieldType, pointerSize);
            // (gap-g1) a struct with no instance fields is one byte of storage, alignment 1 (IL2CPP pads it to a byte; the
            // binary's instance size says so): ANetData<BattleMatchingBaseData>.data, so fromStationIndex sits at 0x14
            if (fields.Length == 0) return native == 1 ? (1, 1) : null;
            (long Size, long Alignment)? Lay(long packing)
            {
                long end = 0, alignment = 1;
                foreach (var field in fields)
                {
                    if (GetSizeAndAlignment(field.FieldType, pointerSize, active) is not { } natural)
                        return null;
                    var layout = packing > 0 && natural.Alignment > packing ? (natural.Size, Alignment: packing) : natural;
                    var offset = (end + layout.Alignment - 1) & ~(layout.Alignment - 1);
                    if (field.Offset != offset || offset > int.MaxValue - layout.Size) return null;
                    end = offset + layout.Size;
                    alignment = System.Math.Max(alignment, layout.Alignment);
                }
                var size = (end + alignment - 1) & ~(alignment - 1);
                // Explicit sequential Size is not uncertainty when ALL offsets,
                // natural footprint and native unboxed size independently agree.
                // Extra declared padding remains unsupported rather than guessed.
                // (gap-memory r13) definition.Size is the metadata's native_size, the MARSHALLED size (a bool marshals as 4
                // bytes, a ByValArray as its elements: DigAttackData {Vector2; bool} with Pack = 1 is 9 bytes, native_size 12),
                // and the class-size-default bit is clear for a Pack-only [StructLayout] too, so neither states the managed
                // layout. The native unboxed size (the binary's instance_size) does - an explicit Size's padding is in it - so
                // it alone is the size evidence.
                return CompleteValueSizeAgrees(0, size, native) ? (size, alignment) : null;
            }
            // (gap-memory r13) a Pack over a struct holding a managed reference is not applied to its storage (the runtime
            // keeps references pointer-aligned: NetPlayerName {string; byte; byte} with Pack = 1 is 16 bytes, not 10) - the
            // natural layout, again checked field by field against the metadata offsets and against the native size
            return Lay(pack) ?? (pack > 0 && fields.Any(f => !f.FieldType.IsValueType && f.FieldType is not PointerTypeAnalysisContext) ? Lay(0) : null);
        }
        finally { active.Remove(fieldType); }
    }

    // (gap-classmeta) an enum nested in a generic class is itself generic in metadata (BUIButtonBase<T>.StateType is
    // StateType<T>), but its storage is the definition's value__, which no type argument touches
    private static bool IsParameterFreeEnumStorage(TypeAnalysisContext type)
        => type is GenericInstanceTypeAnalysisContext { GenericType: { IsEnumType: true } enumDefinition }
            && enumDefinition.Fields.Where(f => !f.IsStatic).ToArray() is [var underlying]
            && !underlying.FieldType.HasAnyGenericParameters() && TypeSizes.IsScalarValueType(underlying.FieldType);

    internal static bool CompleteValueSizeAgrees(long declared,long computed,long native)
        => computed>0 && native==computed && (declared is 0 or -1 || declared==computed);
}
