using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) `return array[i]` / `return obj.field` of a 9..16-byte struct (AAPCS64: X0:X1, not an HFA)
// is lifted as "Return [base+off]" - only X0 survives, as an untyped memory read. Rewritten to
// "tmp = <typed storage>; Return tmp" only when BOTH halves are proved from the native code:
// walking back from the RET, the last writers of X0 and X1 are 64-bit (X1: 32/64-bit) loads from
// the same base register at off and off+8 (LDR or LDP), with only stack epilogue instructions between
// them and the RET, the base unchanged between the loads, and no branch entering the window.
// The storage must be exactly the returned type: an array element at component 0 (stride = size)
// or a field of that type at off.
public static class AggregateMemoryReturnRecovery
{
    private static readonly bool Trace = Environment.GetEnvironmentVariable("CPP2IL_TRACE_AGGREGATE_RETURN") == "1";

    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var returned = method.ReturnType;
        if (returned is not { IsValueType: true } || returned.IsEnumType || TypeSizes.IsScalarValueType(returned)
            || returned.HasAnyGenericParameters()) return 0;
        var size = returned is GenericInstanceTypeAnalysisContext
            ? ClosedGenericValueLayout.TryGet(returned, 8)?.Size ?? 0 : TypeSizes.UnboxedSize(returned, 8);
        if (size is < 9 or > 16) return 0;
        var members = returned is GenericInstanceTypeAnalysisContext
            ? ClosedGenericValueLayout.Fields(returned, 8)?.Select(f => f.Field.FieldType).ToArray()
            : returned.Fields.Where(f => !f.IsStatic).Select(f => f.FieldType).ToArray();
        if (members is not { Length: > 0 } || members.All(t => t.FullName is "System.Single" or "System.Double")) return 0;
        var definitions = graph.Instructions.Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.Count() == 1 ? g.Single() : null);
        var count = 0;
        // (BDSP) a shared return block: `L = [base+off]` in one arm, `return L` after the join. L must only be returned;
        // the proof runs from the load to the next native RET (that arm's own ret).
        foreach (var block in graph.Blocks)
        foreach (var load in block.Instructions.ToArray())
        {
            if (load is not { OpCode: OpCode.Move, NativeAddress: > 0, Operands: [LocalVariable { Type: { } loadedType } loaded,
                    MemoryOperand { Index: null, Scale: 0, Base: LocalVariable root } memory] }
                || !TrivialConstructorRecovery.SameType(loadedType, returned)
                || graph.Instructions.Any(i => !ReferenceEquals(i, load) && i.OpCode != OpCode.Return
                    && i.Operands.Where((o, k) => !(k == 0 && ReferenceEquals(i.Destination, loaded))).Any(o => ReferenceEquals(o, loaded)))
                || NextRet(method.AppContext, load.NativeAddress) is not { } ret
                || Halves(method.AppContext, ret, load.NativeAddress) is not var (rn, at)
                || "X" + rn != root.Register.Name || at != memory.Addend) continue;
            if (Storage(method, root, memory.Addend, returned, size, definitions) is not { } storage) continue;
            load.SetOperand(1, storage);
            load.NativeReadSize = 0;
            count++;
        }
        foreach (var block in graph.Blocks)
        foreach (var instruction in block.Instructions.ToArray())
        {
            if (Trace && instruction.OpCode == OpCode.Return) Console.Error.WriteLine($"AGGREGATE_RETURN {method.FullName}: return {instruction}");
            // (BDSP) `return default`: both X0 and X1 last set from zero before this RET
            if (instruction is { OpCode: OpCode.Return, Operands: [Immediate { Value: 0 }] } && instruction.NativeAddress != 0
                && ZeroHalves(method.AppContext, instruction.NativeAddress))
            {
                instruction.SetOperands(new DefaultStructValue(returned));
                count++;
                continue;
            }
            // (BDSP) already resolved to the struct's FIRST field (return obj.data.head): if X0 is that field's 8 bytes and
            // X1 the next 8 from the same base, the method returns the whole parent struct (return obj.data)
            if (instruction is { OpCode: OpCode.Return, Operands: [FieldReference { Parent: not null } first] }
                && instruction.NativeAddress != 0 && HeadAncestor(first, returned) is { } parent
                && Halves(method.AppContext, instruction.NativeAddress, StraightStart(method, block, instruction.NativeAddress)) != null)
            {
                instruction.SetOperands(parent);
                count++;
                continue;
            }
            // ... or through a local only returned: L = obj.clip.m_Handle.m_Handle; return L
            if (instruction is { OpCode: OpCode.Return, Operands: [LocalVariable headLocal] } && instruction.NativeAddress != 0
                && definitions.TryGetValue(headLocal, out var headDef) && headDef is { OpCode: OpCode.Move, Operands: [_, FieldReference { Parent: not null } headField] }
                && HeadAncestor(headField, returned) is { } whole
                && !graph.Instructions.Any(i => !ReferenceEquals(i, headDef) && !ReferenceEquals(i, instruction)
                    && i.Operands.Any(o => ReferenceEquals(o, headLocal)))
                && Halves(method.AppContext, instruction.NativeAddress,
                    block.Instructions.Where(i => i.NativeAddress != 0).Select(i => i.NativeAddress).DefaultIfEmpty(0UL).Min()) != null)
            {
                headDef.SetOperand(1, whole);
                headDef.NativeReadSize = 0;
                headLocal.Type = returned;
                count++;
                continue;
            }
            if (instruction is not { OpCode: OpCode.Return, Operands: [MemoryOperand { Index: null, Scale: 0, Base: LocalVariable root } memory] }
                || instruction.NativeAddress == 0) continue;
            var start = block.Instructions.Where(i => i.NativeAddress != 0).Select(i => i.NativeAddress).DefaultIfEmpty(0UL).Min();
            if (!NativeHalves(method.AppContext, instruction.NativeAddress, start, root.Register.Name, memory.Addend))
            {
                if (Trace) Console.Error.WriteLine($"AGGREGATE_RETURN {method.FullName}: native halves not proved");
                continue;
            }
            var storage = Storage(method, root, memory.Addend, returned, size, definitions);
            if (storage == null)
            {
                if (Trace) Console.Error.WriteLine($"AGGREGATE_RETURN {method.FullName}: storage not resolved");
                continue;
            }
            var name = "aggregate_return_" + method.Locals.Count;
            var value = new LocalVariable(name, new Register(null, name), returned);
            method.Locals.Add(value);
            var load = new Instruction(instruction.Index, OpCode.Move, value, storage);
            block.Instructions.Insert(block.Instructions.IndexOf(instruction), load);
            instruction.SetOperands(value);
            instruction.NativeReadSize = 0;
            count++;
        }
        if (count > 0) DeadCodeEliminator.Run(method);
        return count;
    }

    private static IOperand? Storage(MethodAnalysisContext method, LocalVariable root, long addend, TypeAnalysisContext returned,
        long size, Dictionary<LocalVariable, Instruction?> definitions)
    {
        // An object field of exactly the returned type.
        if (root.Type is { IsValueType: false } owner && owner is not SzArrayTypeAnalysisContext && addend is > 0 and <= int.MaxValue)
            return NestedFieldAccess.Find(owner, root, addend, (int)size, method) is { } field
                && TrivialConstructorRecovery.SameType(field.Field.FieldType, returned) ? field : null;
        if (root.Type is ByRefTypeAnalysisContext { ElementType: { IsValueType: true } element } && addend is >= 0 and <= int.MaxValue)
            return NestedFieldAccess.Find(element, root, addend, (int)size, method) is { } field
                && TrivialConstructorRecovery.SameType(field.Field.FieldType, returned) ? field : null;
        // An array element: array + index * stride + 0x20 (constant index folded into the offset).
        LocalVariable? array = null, index = null;
        long arrayFactor = 0, indexFactor = 0, constant = addend;
        bool Eval(IOperand operand, long factor, int depth)
        {
            if (depth > 12) return false;
            switch (operand)
            {
                case Immediate immediate:
                    constant = checked(constant + checked(factor * immediate.Value)); return true;
                case LocalVariable { Type: SzArrayTypeAnalysisContext } candidate:
                    if (array != null && !ReferenceEquals(array, candidate)) return false;
                    array = candidate; arrayFactor = checked(arrayFactor + factor); return true;
                case LocalVariable { Type.FullName: "System.Int32" } candidate:
                    if (index != null && !ReferenceEquals(index, candidate)) return false;
                    index = candidate; indexFactor = checked(indexFactor + factor); return true;
                case LocalVariable local when definitions.TryGetValue(local, out var definition) && definition != null:
                    return definition switch
                    {
                        { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, LocalVariable copied] } => Eval(copied, factor, depth + 1),
                        { OpCode: OpCode.Add, NativeArithmeticSize: 8 or 0, Operands: [_, var left, var right] }
                            => Eval(left, factor, depth + 1) && Eval(right, factor, depth + 1),
                        { OpCode: OpCode.Multiply, Operands: [_, var multiplied, Immediate multiplier] }
                            => Eval(multiplied, checked(factor * multiplier.Value), depth + 1),
                        { OpCode: OpCode.ShiftLeft, Operands: [_, var shifted, Immediate { Value: >= 0 and < 32 } shift] }
                            => Eval(shifted, checked(factor << (int)shift.Value), depth + 1),
                        // sxtw: the 64-bit index is the sign-extended Int32 the bounds check tested.
                        { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext { FullName: "System.Int64" }, TypeAnalysisContext { FullName: "System.Int32" }, LocalVariable { Type.FullName: "System.Int32" } narrow] }
                            => Eval(narrow, factor, depth + 1),
                        _ => false,
                    };
                default:
                    return false;
            }
        }
        try
        {
            if (!Eval(root, 1, 0) || array == null || arrayFactor != 1
                || ((SzArrayTypeAnalysisContext)array.Type!).ElementType is not { } elementType
                || !TrivialConstructorRecovery.SameType(elementType, returned)) return null;
            var delta = constant - 0x20;
            if (index == null)
                return delta >= 0 && delta % size == 0 && delta / size <= int.MaxValue
                    ? new ArrayAccess(array, new Immediate(delta / size)) : null;
            return indexFactor == size && delta == 0 ? new ArrayAccess(array, index) : null;
        }
        catch (OverflowException) { return null; }
    }

    // Walk back from the RET: the values in X0 and X1 there (followed through MOV Xd, Xm) must be 64-bit loads (X1: 32/64-bit)
    // from one base register at off and off+8, with only stack-epilogue restores and register moves in between, the base not
    // rewritten between the two loads, and nothing branching into the window (it starts inside the Return's block).
    private static bool NativeHalves(ApplicationAnalysisContext app, ulong ret, ulong blockStart, string baseRegister, long offset)
        => Halves(app, ret, blockStart) is var (rn, at) && "X" + rn == baseRegister && at == offset;

    // (BDSP fork) where the straight-line native code before `ret` begins: the block's first remaining instruction, or - when the
    // loads were folded into the Return and only the RET is left - the last branch target at or before it (else the method start)
    private static ulong StraightStart(MethodAnalysisContext method, Cpp2IL.Core.Graphs.Block block, ulong ret)
    {
        var isil = block.Instructions.Where(i => i.NativeAddress != 0).Select(i => i.NativeAddress).DefaultIfEmpty(0UL).Min();
        if (isil != 0 && isil < ret) return isil;
        var start = method.UnderlyingPointer;
        if (start == 0 || ret <= start || ret - start > 1 << 20) return isil;
        byte[]? code = method.AppContext.Binary is LibCpp2IL.NintendoSwitch.NsoFile nso ? nso.ReadOnlyMappedData(start, (int)(ret - start) + 4) : null;
        if (code == null) return isil;
        var last = start;
        for (var at = 0; at + 4 <= code.Length; at += 4)
        {
            var w = BitConverter.ToUInt32(code, at); var address = start + (ulong)at;
            long? delta = null;
            if ((w & 0xFC000000u) == 0x14000000u) delta = ((long)(w & 0x3FFFFFF) << 38) >> 36;               // B
            else if ((w & 0xFF000010u) == 0x54000000u || (w & 0x7E000000u) == 0x34000000u)                   // B.cond, CBZ/CBNZ
                delta = ((long)((w >> 5) & 0x7FFFF) << 45) >> 43;
            else if ((w & 0x7E000000u) == 0x36000000u) delta = ((long)((w >> 5) & 0x3FFF) << 50) >> 48;      // TBZ/TBNZ
            if (delta is { } d && (ulong)((long)address + d) is var target && target > last && target <= ret) last = target;
        }
        return last;
    }

    // (BDSP fork) the ancestor of `first` of exactly the returned type, every link down to `first` being the FIRST field of its
    // container (offset 0): return obj.clip.m_Handle.m_Handle (X0) with X1 the next 8 bytes -> return obj.clip
    private static FieldReference? HeadAncestor(FieldReference first, TypeAnalysisContext returned)
    {
        var child = first;
        for (var depth = 0; depth < 4 && child.Parent is { } parent; depth++, child = parent)
        {
            var container = parent.Field.FieldType;
            if (container.Fields.Where(f => !f.IsStatic).OrderBy(f => f.Offset).FirstOrDefault() is not { } head
                || head.Name != child.Field.Name || head.Offset != child.Field.Offset) return null;
            if (TrivialConstructorRecovery.SameType(container, returned)) return parent;
        }
        return null;
    }

    private static (int Register, long Offset)? Halves(ApplicationAnalysisContext app, ulong ret, ulong blockStart)
    {
        const int window = 14;
        if (ret < window * 4 || ret % 4 != 0) return null;
        byte[]? code;
        if (app.Binary is LibCpp2IL.NintendoSwitch.NsoFile nso) code = nso.ReadOnlyMappedData(ret - window * 4, window * 4 + 4);
        else if (app.Binary.TryMapVirtualAddressToRaw(ret - window * 4, out var raw) && raw >= 0 && raw <= app.Binary.RawLength - (window * 4 + 4))
            code = app.Binary.GetRawBinaryContent().Slice((int)raw, window * 4 + 4).ToArray();
        else code = null;
        if (code == null || BitConverter.ToUInt32(code, window * 4) != 0xd65f03c0u) return null;
        int low = 0, high = 1;                       // registers currently holding the returned X0 / X1
        (int Rn, long Imm)? lowLoad = null, highLoad = null;
        int? baseReg = null;
        for (var k = window - 1; k >= 0; k--)
        {
            var address = ret - (ulong)(window - k) * 4;
            if (address < blockStart) return null;
            var w = BitConverter.ToUInt32(code, k * 4);
            bool Pending(int r) => lowLoad == null && r == low || highLoad == null && r == high;
            if (Epilogue(w, out var restored))
            {
                if (restored.Any(Pending)) return null;
                // a restore of the base between the two loads (it was read by the later one)
                if (baseReg is { } br && restored.Contains(br) && (lowLoad == null || highLoad == null)) return null;
                continue;
            }
            if ((w & 0xffe0ffe0u) == 0xaa0003e0u)                             // MOV Xd, Xm
            {
                int rd = (int)(w & 31), rm = (int)((w >> 16) & 31);
                if (lowLoad == null && rd == low) { low = rm; continue; }
                if (highLoad == null && rd == high) { high = rm; continue; }
                if (rd == baseReg && (lowLoad == null || highLoad == null)) return null;
                if (Pending(rd)) return null;
                continue;   // an unrelated move
            }
            int rt, rt2 = -1, rnHere; long imm; bool word = false;
            if ((w & 0xffc00000u) == 0xf9400000u) { rt = (int)(w & 31); rnHere = (int)((w >> 5) & 31); imm = ((w >> 10) & 4095) * 8; }
            else if ((w & 0xffc00000u) == 0xb9400000u) { rt = (int)(w & 31); rnHere = (int)((w >> 5) & 31); imm = ((w >> 10) & 4095) * 4; word = true; }
            else if ((w & 0xffc00000u) == 0xa9400000u)
            {
                rt = (int)(w & 31); rt2 = (int)((w >> 10) & 31); rnHere = (int)((w >> 5) & 31);
                imm = (long)((w >> 15) & 0x7f); if (imm >= 64) imm -= 128; imm *= 8;
            }
            else return null;
            if (rnHere == 31) return null;
            foreach (var (register, at, isWord) in rt2 >= 0 ? new[] { (rt, imm, false), (rt2, imm + 8, false) } : new[] { (rt, imm, word) })
            {
                if (lowLoad == null && register == low) { if (isWord) return null; lowLoad = (rnHere, at); }
                else if (highLoad == null && register == high) highLoad = (rnHere, at);
                else if (register == baseReg && (lowLoad == null || highLoad == null)) return null;
                else continue;
                if (baseReg != null && baseReg != rnHere) return null;
                baseReg = rnHere;
            }
            if (lowLoad is { } l && highLoad is { } h)
                return h.Imm == l.Imm + 8 && l.Rn == h.Rn ? l : null;
        }
        return null;
    }

    // SP-based callee-saved restores (X19..X30) and stack adjustment; "restored" = the GPRs written.
    private static bool Epilogue(uint w, out int[] restored)
    {
        restored = [];
        var rn = (int)((w >> 5) & 31);
        if (rn != 31) return false;
        if ((w & 0xffc00000u) is 0xa8c00000u or 0xa9400000u)                     // LDP Xa,Xb,[SP],#imm / [SP,#imm]
            restored = [(int)(w & 31), (int)((w >> 10) & 31)];
        else if ((w & 0xffe00c00u) == 0xf8400400u || (w & 0xffc00000u) == 0xf9400000u)   // LDR Xa,[SP],#imm / [SP,#imm]
            restored = [(int)(w & 31)];
        else return (w & 0xff8003ffu) == 0x910003ffu;                           // ADD SP,SP,#imm
        return restored.All(r => r is >= 19 and <= 30 or 0 or 1);
    }

    // The base register and offset the returned X0 was loaded from, when X1 holds the next 8 bytes of the same base.
    private static (int Register, long Offset)? X0Load(ApplicationAnalysisContext app, ulong ret) => Halves(app, ret, 0);


    private static ulong? NextRet(ApplicationAnalysisContext app, ulong from)
    {
        const int window = 10;
        byte[]? code;
        if (app.Binary is LibCpp2IL.NintendoSwitch.NsoFile nso) code = nso.ReadOnlyMappedData(from, window * 4);
        else if (app.Binary.TryMapVirtualAddressToRaw(from, out var raw) && raw >= 0 && raw <= app.Binary.RawLength - window * 4)
            code = app.Binary.GetRawBinaryContent().Slice((int)raw, window * 4).ToArray();
        else code = null;
        if (code == null) return null;
        for (var k = 0; k < window; k++)
        {
            var w = BitConverter.ToUInt32(code, k * 4);
            if (w == 0xd65f03c0u) return from + (ulong)k * 4;
            // any branch before the RET: not one straight arm
            if ((w & 0x7c000000u) == 0x14000000u || (w & 0xff000010u) == 0x54000000u || (w & 0x7e000000u) is 0x34000000u or 0x36000000u
                || (w & 0xfffffc1fu) is 0xd61f0000u or 0xd63f0000u) return null;
        }
        return null;
    }

    private static bool ZeroHalves(ApplicationAnalysisContext app, ulong ret)
    {
        const int window = 10;
        if (ret < window * 4 || ret % 4 != 0) return false;
        byte[]? code;
        if (app.Binary is LibCpp2IL.NintendoSwitch.NsoFile nso) code = nso.ReadOnlyMappedData(ret - window * 4, window * 4 + 4);
        else if (app.Binary.TryMapVirtualAddressToRaw(ret - window * 4, out var raw) && raw >= 0 && raw <= app.Binary.RawLength - (window * 4 + 4))
            code = app.Binary.GetRawBinaryContent().Slice((int)raw, window * 4 + 4).ToArray();
        else code = null;
        if (code == null || BitConverter.ToUInt32(code, window * 4) != 0xd65f03c0u) return false;
        bool x0 = false, x1 = false;
        for (var k = window - 1; k >= 0; k--)
        {
            var w = BitConverter.ToUInt32(code, k * 4);
            if (Epilogue(w, out var restored)) { if (restored.Any(r => r is 0 or 1)) return false; continue; }
            var rd = (int)(w & 31);
            var zero = (w & 0xffffffe0u) is 0xaa1f03e0u or 0x2a1f03e0u or 0xd2800000u or 0x52800000u;   // mov x/w, xzr/wzr; movz #0
            if (rd is 0 or 1 && (rd == 0 ? !x0 : !x1))
            {
                if (!zero) return false;
                if (rd == 0) x0 = true; else x1 = true;
                if (x0 && x1) return true;
                continue;
            }
            // anything else must be an unrelated register move
            if ((w & 0xffe0ffe0u) != 0xaa0003e0u || rd is 0 or 1) return false;
        }
        return false;
    }
}
