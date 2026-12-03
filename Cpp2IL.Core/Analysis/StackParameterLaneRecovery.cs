using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-calls r11) A struct parameter passed on the stack (an HFA that no longer fits in v0-v7: AkTransform.Set(Vector3 pos,
// Vector3 front, Vector3 top) - top at [incoming sp + 0..12]) is read lane by lane from its incoming slots: `ldr s16, [x29,
// #0x10]` (the parameter's own slot name, 4 bytes) and `ldp s8, s15, [x29, #0x14]` (stack_4, stack_8: slots nothing in the
// method writes before, so they hold the caller's bytes). Each such read is the parameter's field at that offset, exactly of
// the read's width; anything else is left alone.
public static class StackParameterLaneRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var parameters = new List<(LocalVariable Local, int Start, int Size)>();
        foreach (var local in method.ParameterLocals)
            if (local.Type is { IsValueType: true, IsEnumType: false } type && !TypeSizes.IsScalarValueType(type) && !type.HasAnyGenericParameters()
                && Offset(local.Register.Name) is { } start && start >= 0 && TypeSizes.UnboxedSize(type, 8) is var size and > 0 and <= 64)
                parameters.Add((local, start, (int)size));
        if (parameters.Count == 0) return 0;
        var defined = graph.Instructions.Select(i => i.Destination).OfType<LocalVariable>().ToHashSet();
        var count = 0;
        foreach (var instruction in graph.Instructions)
        {
            if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable target, LocalVariable source] } || instruction.NativeReadSize <= 0) continue;
            if (Offset(source.Register.Name) is not { } at) continue;
            foreach (var (parameter, start, size) in parameters)
            {
                if (at < start || at >= start + size) continue;
                // the parameter itself (narrower than it), or a slot inside it that nothing in the method writes
                var isParameter = ReferenceEquals(source, parameter);
                if (!isParameter && (defined.Contains(source) || method.ParameterLocals.Contains(source))) break;
                if (isParameter && instruction.NativeReadSize >= size) break;
                if (NestedFieldAccess.Find(parameter.Type!, parameter, at - start, instruction.NativeReadSize, method) is not { } field
                    || !TypeSizes.IsScalarValueType(field.Field.FieldType)
                    || TypeSizes.UnboxedSize(field.Field.FieldType, 8) != instruction.NativeReadSize) break;
                instruction.SetOperand(1, field);
                if (target.Type == null) target.Type = field.Field.FieldType;
                count++;
                break;
            }
        }
        return count;
    }

    private static int? Offset(string name)
    {
        if (!name.StartsWith("stack_", System.StringComparison.Ordinal)) return null;
        var text = name.Substring(6);
        var underscore = text.IndexOf('_');
        if (underscore >= 0) text = text.Substring(0, underscore);
        var negative = text.StartsWith("-", System.StringComparison.Ordinal);
        if (negative) text = text.Substring(1);
        return int.TryParse(text, NumberStyles.AllowHexSpecifier, CultureInfo.InvariantCulture, out var value) ? negative ? -value : value : null;
    }
}
