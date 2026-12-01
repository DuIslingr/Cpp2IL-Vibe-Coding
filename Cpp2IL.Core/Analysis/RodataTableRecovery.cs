using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) clang turns `switch (x) { case 1: return 31; ... }` into a load from a constant table in read-only data:
// ldr w12, [x11, x9, lsl #2] with x11 = adrp/add of the table and an unsigned bound check on x9 right before it. The
// load becomes ConstantTable(index, values) (an IL switch) when:
//   - the base is a constant inside the NSO's text/rodata (never writable data),
//   - the native load is a register-offset LDR/LDRB/LDRH/LDRSx (or LDR St) of 1/2/4 bytes whose index register is
//     bound-checked by `cmp idx, #imm; b.hs/b.hi/b.lo/b.ls` shortly before, not rewritten in between,
//   - the bound is 1..512 entries.
// The values are read from the binary; the default case is unreachable behind the native check.
public static class RodataTableRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary is not LibCpp2IL.NintendoSwitch.NsoFile nso) return 0;
        var system = method.AppContext.SystemTypes;
        var defs = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .Where(g => g.Count() == 1).ToDictionary(g => g.Key, g => g.Single());
        long? Constant(IOperand operand, int depth = 0)
        {
            if (depth > 4) return null;
            if (operand is Immediate i) return i.Value;
            if (operand is not LocalVariable l || !defs.TryGetValue(l, out var d)) return null;
            return d switch
            {
                { OpCode: OpCode.Move, Operands: [_, var src] } => Constant(src, depth + 1),
                { OpCode: OpCode.Add, Operands: [_, var a, var b] } when Constant(a, depth + 1) is { } x && Constant(b, depth + 1) is { } y => x + y,
                _ => null,
            };
        }
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        var count = 0;
        foreach (var block in graph.Blocks)
        foreach (var load in block.Instructions.ToArray())
        {
            // `x = table[i]`, or `return table[i]` (ldr w0, [..]; ret)
            LocalVariable? target; MemoryOperand memory;
            if (load is { OpCode: OpCode.Move, NativeReadSize: 1 or 2 or 4, NativeAddress: > 0, Operands: [LocalVariable t, MemoryOperand m] }) { target = t; memory = m; }
            else if (load is { OpCode: OpCode.Return, NativeAddress: > 0, Operands: [MemoryOperand r] }
                && method.ReturnType.FullName is "System.Int32" or "System.UInt32" or "System.Int16" or "System.UInt16" or "System.Byte" or "System.SByte" or "System.Single" or "System.Boolean"
                    || method.ReturnType.IsEnumType && load.Operands.Count == 1 && load.Operands[0] is MemoryOperand)
            { target = null; memory = (MemoryOperand)load.Operands[0]; }
            else continue;
            if (memory is not { Base: { } baseOperand, Index: LocalVariable index }) continue;
            if (Constant(baseOperand) is not { } tableAddress || tableAddress <= 0) continue;
            if (Native(nso, target == null ? load.NativeAddress - 4 : load.NativeAddress) is not { } native) continue;
            var (width, signed, isFloat, indexRegister, n) = native;
            if (target != null && width != load.NativeReadSize || n is < 1 or > 512) continue;
            if (nso.ReadOnlyMappedData((ulong)tableAddress, n * width) is not { } bytes) continue;
            var values = new long[n];
            for (var k = 0; k < n; k++)
                values[k] = width switch
                {
                    1 => signed ? (sbyte)bytes[k] : bytes[k],
                    2 => signed ? BitConverter.ToInt16(bytes, k * 2) : BitConverter.ToUInt16(bytes, k * 2),
                    _ => signed || isFloat ? BitConverter.ToInt32(bytes, k * 4) : BitConverter.ToUInt32(bytes, k * 4),
                };
            var table = new ConstantTable(index, values, isFloat, !signed);
            var valueType = isFloat ? system.SystemSingleType : system.SystemInt32Type;
            if (target == null)
            {
                // the Return's native address is the RET; the load is the instruction before it
                load.SetOperands(table);
                count++;
                continue;
            }
            if (target.Type == null) target.Type = valueType;
            if (target.Type.FullName is "System.Int64" or "System.UInt64")
            {
                var name = "table_value_" + nextIndex;
                var narrow = new LocalVariable(name, new Register(null, name), system.SystemInt32Type);
                method.Locals.Add(narrow);
                block.Instructions.Insert(block.Instructions.IndexOf(load), new Instruction(nextIndex++, OpCode.Move, narrow, table));
                load.OpCode = OpCode.NumericConvert;
                load.SetOperands(target, target.Type, signed ? system.SystemInt32Type : system.SystemUInt32Type, narrow);
            }
            else load.SetOperand(1, table);
            load.NativeReadSize = 0;
            count++;
        }
        if (count > 0) DeadCodeEliminator.Run(method);
        return count;
    }

    // the native register-offset load at address: (width, signed, float, index register, bound from the guard before it)
    private static (int, bool, bool, int, int)? Native(LibCpp2IL.NintendoSwitch.NsoFile nso, ulong address)
    {
        const int window = 32;
        if (address < window * 4 || nso.ReadOnlyMappedData(address - window * 4, window * 4 + 4) is not { } code) return null;
        var w = BitConverter.ToUInt32(code, window * 4);
        // LDR (register offset): bits 29-27 = 111, bit 24 = 0, bit 21 = 1, bits 11-10 = 10
        if (((w >> 27) & 7) != 7 || ((w >> 24) & 1) != 0 || ((w >> 21) & 1) != 1 || ((w >> 10) & 3) != 2) return null;
        var size = (int)(w >> 30); var simd = ((w >> 26) & 1) == 1; var opc = (int)((w >> 22) & 3);
        int width = 1 << size;
        bool signed, isFloat;
        if (simd) { if (size != 2 || opc != 1) return null; isFloat = true; signed = false; }
        else { if (opc == 0) return null; isFloat = false; signed = opc >= 2; if (width > 4) return null; }
        var rm = (int)((w >> 16) & 31);
        // backwards: the bound check on rm, nothing rewriting rm in between
        for (var k = window - 1; k >= 1; k--)
        {
            var i = BitConverter.ToUInt32(code, k * 4);
            // the bound check: CMP Wn/Xn, #imm (SUBS ZR, Rn, #imm, no shift) directly before this conditional branch
            if ((i & 0xFF000010) == 0x54000000)
            {
                var cmp = BitConverter.ToUInt32(code, (k - 1) * 4);
                if ((cmp & 0x7FC0001F) != 0x7100001F || ((cmp >> 5) & 31) != rm) return null;
                var imm = (int)((cmp >> 10) & 0xFFF);
                return (i & 0xF) switch
                {
                    0x2 or 0x3 => (width, signed, isFloat, rm, imm),        // b.hs out / b.lo in: idx < imm
                    0x8 or 0x9 => (width, signed, isFloat, rm, imm + 1),    // b.hi out / b.ls in: idx <= imm
                    _ => null,
                };
            }
            // any other branch: not one straight path from the check
            if ((i & 0x7C000000) == 0x14000000 || (i & 0x7E000000) is 0x34000000 or 0x36000000
                || (i & 0xFFFFFC1F) is 0xD61F0000 or 0xD63F0000 or 0xD65F0000) return null;
            // something writing rm (Rd in bits 0-4 of data-processing and loads; stores do not write Rt)
            var isStore = ((i >> 27) & 5) == 5 && ((i >> 22) & 1) == 0 && ((i >> 25) & 1) == 0;
            if ((i & 31) == rm && !isStore) return null;
        }
        return null;
    }
}
