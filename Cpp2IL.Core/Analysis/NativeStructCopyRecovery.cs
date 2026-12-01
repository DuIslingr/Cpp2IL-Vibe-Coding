using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) clang lowers a large struct assignment to libc memcpy/memmove(dst, src, n):
//   getter  memcpy(returnBuffer, &obj.field, n)   -> return obj.field
//   setter  memmove(&obj.field, &value, n)        -> obj.field = value
// Lowered only when BOTH sides resolve to typed storage (the struct parameter or hidden
// return buffer, a local, or an exact field address obj+offset) of the SAME value type
// whose complete unboxed size is n. Partial copies and arrays stay "Method not found".
// Addresses come from CPP2IL_NATIVE_IMPORTS (the memcpy/memmove names).
public static class NativeStructCopyRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var copies = CopyAddresses();
        if (copies.Count == 0) return 0;
        var definitions = graph.Instructions.Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!).Where(g => g.Count() == 1)
            .ToDictionary(g => g.Key, g => g.Single());
        var count = 0;
        foreach (var block in graph.Blocks)
        foreach (var call in block.Instructions)
        {
            if (call.OpCode is not (OpCode.Call or OpCode.CallVoid) || call.Operands.Count < 4
                || call.Operands[0] is not Immediate target || !copies.Contains(target.UnsignedValue)) continue;
            var first = call.OpCode == OpCode.Call ? 2 : 1;
            if (call.Operands.Count < first + 3 || call.Operands[first + 2] is not Immediate { Value: > 0 and <= 1 << 20 } size) continue;
            var destination = Storage(call.Operands[first], definitions, method, size.Value);
            var source = Storage(call.Operands[first + 1], definitions, method, size.Value);
            if (destination == null || source == null
                || !TrivialConstructorRecovery.SameType(destination.Value.Type, source.Value.Type)) continue;
            LocalVariable? result = call.OpCode == OpCode.Call ? call.Operands[1] as LocalVariable : null;
            if (destination.Value.Operand is LocalVariable { IsReturnBuffer: true })
            {
                // The returned X0 is the buffer itself: return the copied value.
                if (result == null || !TrivialConstructorRecovery.SameType(result.Type, destination.Value.Type)) continue;
                call.OpCode = OpCode.Move;
                call.SetOperands(result, source.Value.Operand);
            }
            else
            {
                // memcpy returns dst; nothing may use that pointer afterwards.
                if (result != null && graph.Instructions.Any(i => !ReferenceEquals(i, call)
                        && i.Operands.Any(o => ReferenceEquals(o, result)))) continue;
                call.OpCode = OpCode.Move;
                call.SetOperands(destination.Value.Operand, source.Value.Operand);
            }
            call.NativeReadSize = 0; call.NativeWriteSize = 0;
            block.CalculateBlockType();
            count++;
        }
        if (count > 0) DeadCodeEliminator.Run(method);
        return count;
    }

    private static (IOperand Operand, TypeAnalysisContext Type)? Storage(IOperand operand,
        Dictionary<LocalVariable, Instruction> definitions, MethodAnalysisContext method, long size)
    {
        bool Fits(TypeAnalysisContext? type) => type is { IsValueType: true } && !type.IsEnumType
            && !TypeSizes.IsScalarValueType(type) && !type.HasAnyGenericParameters()
            && (type is GenericInstanceTypeAnalysisContext
                ? ClosedGenericValueLayout.TryGet(type, 8)?.Size : TypeSizes.UnboxedSize(type, 8)) == size;
        switch (operand)
        {
            case AddressOf { Target: LocalVariable local } when Fits(local.Type):
                return (local, local.Type!);
            case AddressOf { Target: FieldReference field } when Fits(field.Field.FieldType):
                return (field, field.Field.FieldType);
            case LocalVariable { IsReturnBuffer: true } buffer when Fits(buffer.Type):
                return (buffer, buffer.Type!);
            // A struct parameter passed by reference (AAPCS64 > 16 bytes): the local IS its storage.
            case LocalVariable parameter when method.ParameterLocals.Contains(parameter) && Fits(parameter.Type)
                && !definitions.ContainsKey(parameter):
                return (parameter, parameter.Type!);
            case LocalVariable pointer when definitions.TryGetValue(pointer, out var address)
                && address is { OpCode: OpCode.Add, Operands: [_, LocalVariable { Type: { } rootType } root, Immediate { Value: >= 0 and <= int.MaxValue } offset] }:
            {
                var owner = rootType is ByRefTypeAnalysisContext { ElementType: { IsValueType: true } element } ? element : rootType;
                if (owner.IsValueType && rootType is not ByRefTypeAnalysisContext) return null;
                if (NestedFieldAccess.Find(owner, root, offset.Value, (int)size, method) is not { } field
                    || !Fits(field.Field.FieldType)) return null;
                return (field, field.Field.FieldType);
            }
            default:
                return null;
        }
    }

    private static HashSet<ulong>? _copies;
    private static HashSet<ulong> CopyAddresses()
    {
        if (_copies != null) return _copies;
        var set = new HashSet<ulong>();
        try
        {
            var path = Environment.GetEnvironmentVariable("CPP2IL_NATIVE_IMPORTS");
            if (!string.IsNullOrEmpty(path) && System.IO.File.Exists(path))
                foreach (var line in System.IO.File.ReadLines(path))
                {
                    var parts = line.Split('\t');
                    if (parts.Length >= 2 && parts[1].Trim() is "memcpy" or "memmove"
                        && ulong.TryParse(parts[0].Trim().Replace("0x", ""), System.Globalization.NumberStyles.HexNumber, null, out var address))
                        set.Add(address);
                }
        }
        catch (Exception) { set.Clear(); }
        return _copies = set;
    }
}
