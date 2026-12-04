using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Utils;

// (BDSP 2026-12-02) AAPCS64: a value type of at most 16 bytes that is not a homogeneous float aggregate comes back in X0 (and
// X1 for bytes 8..15), its bytes packed as in memory. clang builds such a return from constants or registers (a struct
// Factory(): `mov w0, #0xff; ret` for DeadActParam { vpos = 255 }), so the lifted return is an integer where the method returns a
// struct. The struct's integer leaves by offset let the IL generator rebuild it (IlGenerator, OpCode.Return).
public static class Arm64SmallStructReturn
{
    public sealed record Leaf(FieldAnalysisContext[] Path, long Offset, int Size, TypeAnalysisContext Type);

    // (gap-verify r3) wholeRegisterReferences: a reference field filling all of X0 (offset 0) or X1 (offset 8) is a leaf too - the
    // register IS that reference (TopMenuWork.Create returns TOPMENU_WORK { items, selectType } as `ldp x0, x1, [sp]`)
    public static List<Leaf>? Leaves(MethodAnalysisContext method, bool wholeRegisterReferences = false)
    {
        if (method.IsVoid || method.AppContext.Binary.PointerSizeBytes != 8
            || method.AppContext.InstructionSet.CallingConventionResolver is not Arm64CallingConventionResolver resolver)
            return null;
        var type = method.ReturnType;
        if (!type.IsValueType || type.IsEnumType || TypeSizes.IsScalarValueType(type) || type.HasAnyGenericParameters()
            || type is GenericInstanceTypeAnalysisContext || Arm64HfaLayout.Fields(type) != null || resolver.ReturnsViaHiddenBuffer(method))
            return null;
        var size = TypeSizes.UnboxedSize(type, 8);
        if (size is <= 0 or > 16) return null;
        var leaves = new List<Leaf>();
        var floats = new List<(long Offset, int Size)>();
        var seen = new HashSet<TypeAnalysisContext>();
        bool Visit(TypeAnalysisContext current, long offset, FieldAnalysisContext[] path)
        {
            if (path.Length > 4 || !seen.Add(current)) return false;
            foreach (var field in current.Fields.Where(f => !f.IsStatic).OrderBy(f => f.Offset))
            {
                var fieldType = field.FieldType;
                var at = offset + field.Offset;
                var next = path.Append(field).ToArray();
                if (fieldType.IsValueType && !fieldType.IsEnumType && !TypeSizes.IsScalarValueType(fieldType))
                {
                    if (fieldType.HasAnyGenericParameters() || fieldType is GenericInstanceTypeAnalysisContext || !Visit(fieldType, at, next))
                        return false;
                    continue;
                }
                // integer leaves only: a reference or a float in an X register has no IL rebuild from bits here
                if (!fieldType.IsValueType)
                {
                    if (!wholeRegisterReferences || at is not (0 or 8) || fieldType is GenericParameterTypeAnalysisContext
                        || fieldType is PointerTypeAnalysisContext or ByRefTypeAnalysisContext) return false;
                    leaves.Add(new Leaf(next, at, 8, fieldType));
                    continue;
                }
                var leafSize = (int)TypeSizes.UnboxedSize(fieldType, 8);
                // (gap-dispatch r11) a float sharing its bytes with an integer field of the same offset and size (an explicit-
                // layout union, FloatBits { float fp; int bits; uint ubits } at offset 0): writing the integer writes its bytes
                if (BaseCallingConventionResolver.IsFloatingPoint(fieldType))
                {
                    floats.Add((at, leafSize));
                    continue;
                }
                if (leafSize is not (1 or 2 or 4 or 8) || at / 8 != (at + leafSize - 1) / 8 || at + leafSize > size) return false;
                leaves.Add(new Leaf(next, at, leafSize, fieldType));
            }
            seen.Remove(current);
            return true;
        }
        if (!Visit(type, 0, [])) return null;
        // no overlap (explicit layouts), except union members covering exactly the same bytes: one of them (the first) is
        // written; every float must share its bytes with such an integer leaf
        var ordered = leaves.OrderBy(l => l.Offset).ToList();
        ordered = ordered.Where((l, i) => i == 0 || ordered[i - 1].Offset != l.Offset || ordered[i - 1].Size != l.Size).ToList();
        for (var i = 1; i < ordered.Count; i++)
            if (ordered[i].Offset < ordered[i - 1].Offset + ordered[i - 1].Size) return null;
        if (floats.Any(f => !ordered.Any(l => l.Offset == f.Offset && l.Size == f.Size))) return null;
        return ordered.Count > 0 ? ordered : null;
    }

    // (gap-dispatch r11) the float / double member at offset 0 of an explicit-layout union return type exactly that wide (FloatBits.fp),
    // when the type also qualifies for the integer rebuild (its integer members cover the same bytes)
    public static FieldAnalysisContext? FloatUnionField(MethodAnalysisContext method, int width)
    {
        if (Leaves(method) == null || Size(method) != width) return null;
        var members = method.ReturnType.Fields.Where(f => !f.IsStatic && f.Offset == 0
            && f.FieldType.FullName == (width == 4 ? "System.Single" : "System.Double")).ToList();
        return members is [var only] ? only : null;
    }

    public static long Size(MethodAnalysisContext method) => TypeSizes.UnboxedSize(method.ReturnType, 8);
}
