using System;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) Unsafe game code (fixed buffers, T* parameters: Pml.PokePara.Encoder/Accessor) reads and writes through typed
// pointers; IL can too. A remaining [P + i*s + c] with P a pointer-typed local (or [n + P], an integer plus a pointer) becomes
// PointerAccess with the element type: a load's destination type when it is a scalar of exactly the native width, else the
// integer of that width (signedness from the native LDR opcode); a store's source type likewise (stind does not care about
// sign). Anything else stays an "Unmanaged memory" marker.
public static class PointerAccessRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var system = method.AppContext.SystemTypes;
        var count = 0;
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        foreach (var block in graph.Blocks)
        foreach (var instruction in block.Instructions.ToArray())
        {
            if (instruction.OpCode != OpCode.Move || instruction.Operands.Count != 2) continue;
            var slot = instruction.Operands[0] is MemoryOperand ? 0 : instruction.Operands[1] is MemoryOperand ? 1 : -1;
            if (slot < 0 || instruction.Operands[slot] is not MemoryOperand memory) continue;
            var width = slot == 0 ? instruction.NativeWriteSize : instruction.NativeReadSize;
            if (width is not (1 or 2 or 4 or 8)) continue;
            LocalVariable? pointer = null; IOperand? index = null; long scale = memory.Scale;
            if (memory.Base is LocalVariable { Type: PointerTypeAnalysisContext } b) { pointer = b; index = memory.Index; }
            else if (memory.Base is LocalVariable { Type.FullName: "System.Int64" or "System.UInt64" or "System.Int32" } n
                && memory.Index is LocalVariable { Type: PointerTypeAnalysisContext } p && memory.Scale is 0 or 1)
            { pointer = p; index = n; scale = 1; }
            if (pointer == null) continue;
            if (index != null && index is not LocalVariable { Type.FullName: "System.Int64" or "System.UInt64" or "System.Int32" or "System.UInt32" }) continue;
            if (index != null && scale == 0) scale = 1;
            var other = instruction.Operands[1 - slot];
            TypeAnalysisContext? element = null;
            var otherType = other is LocalVariable l ? l.Type : null;
            // the pointer's own element type when it is a scalar of exactly this width (uint* code; *code)
            var pointee = ((PointerTypeAnalysisContext)pointer.Type!).ElementType;
            var pointeeScalar = pointee != null && pointee.FullName != "System.Void" ? Scalar(pointee) : null;
            if (otherType != null && Scalar(otherType) is { } s && Size(s) == width) element = otherType.IsEnumType ? s : otherType;
            else if (pointeeScalar != null && Size(pointeeScalar) == width
                && (slot == 1 ? other is LocalVariable dest && graph.Instructions.Count(i => ReferenceEquals(i.Destination, dest)) == 1
                    : other is Immediate || otherType == null || Scalar(otherType) != null))
            {
                element = pointee!.IsEnumType ? pointeeScalar : pointee;
                if (slot == 1) ((LocalVariable)other).Type = element;
            }
            else if (otherType is PointerTypeAnalysisContext && width == 8) element = otherType;
            else if (slot == 1 && otherType == null || slot == 0 && other is Immediate)
                element = width switch
                {
                    1 => slot == 1 && !Unsigned(method.AppContext, instruction.NativeAddress) ? system.SystemSByteType : system.SystemByteType,
                    2 => slot == 1 && !Unsigned(method.AppContext, instruction.NativeAddress) ? system.SystemInt16Type : system.SystemUInt16Type,
                    4 => slot == 1 && !Unsigned(method.AppContext, instruction.NativeAddress) ? system.SystemInt32Type : system.SystemUInt32Type,
                    _ => system.SystemInt64Type,
                };
            if (element == null) continue;
            instruction.SetOperand(slot, new PointerAccess(pointer, index, scale, memory.Addend, element));
            if (slot == 1 && other is LocalVariable { Type: null } untyped) untyped.Type = element;
            if (slot == 0) instruction.NativeWriteSize = 0; else instruction.NativeReadSize = 0;
            count++;
        }
        return count;
    }

    private static TypeAnalysisContext? Scalar(TypeAnalysisContext t)
    {
        var s = t.IsEnumType ? t.EnumUnderlyingType : t;
        return s != null && TypeSizes.IsScalarValueType(s) ? s : null;
    }

    private static long Size(TypeAnalysisContext t) => TypeSizes.UnboxedSize(t, 8);

    // ldrb/ldrh/ldr w with opc = 01 zero-extends; LDRSB/LDRSH (opc = 1x) sign-extend; 64-bit loads have no sign
    private static bool Unsigned(ApplicationAnalysisContext app, ulong address)
    {
        if (address == 0 || app.Binary is not LibCpp2IL.NintendoSwitch.NsoFile nso || nso.ReadOnlyMappedData(address, 4) is not { } word) return true;
        var w = BitConverter.ToUInt32(word, 0);
        if (((w >> 27) & 7) != 7 || ((w >> 26) & 1) != 0) return true;
        return ((w >> 22) & 3) == 1;
    }
}
