using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) Unity 2019.4 class-init state read from an Il2CppClass that clang folded into arithmetic, selects or loop-carried
// values (ldrh w8,[klass,#0x12E]; and #0x200 ... later branch) instead of a direct guard branch ClassInitGuardFolder sees.
// These bits only decide whether to call il2cpp_runtime_class_init; managed code runs the static constructor itself, so
// each load becomes the value meaning "nothing to initialise": cctor_finished (+0xE0) = 1, has_cctor (+0x12F bit 1 =
// +0x12E bit 9) = 0, initialized (+0x12E bit 0) = 1. Only when EVERY use extracts just those bits (AND with a mask
// inside them, possibly after a right shift): the same bytes hold valuetype/enumtype/... which generic code may test.
public static class ClassInitFlagConstants
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var defs = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.Count());
        var uses = new Dictionary<LocalVariable, List<Instruction>>();
        foreach (var instruction in graph.Instructions)
            for (var k = 0; k < instruction.Operands.Count; k++)
                if (instruction.Operands[k] is LocalVariable l && !(k == 0 && ReferenceEquals(instruction.Destination, l)))
                    (uses.TryGetValue(l, out var list) ? list : uses[l] = []).Add(instruction);
        var loads = graph.Instructions.Where(i => i is { OpCode: OpCode.Move, Operands: [LocalVariable, MemoryOperand { Base: LocalVariable { Type: RuntimeClassTypeAnalysisContext }, Index: null }] })
            .ToDictionary(i => (LocalVariable)i.Operands[0], i => (((MemoryOperand)i.Operands[1]).Addend, i.NativeReadSize));
        (long, int)? Origin(LocalVariable local) => loads.TryGetValue(local, out var o) ? o : null;
        bool OnlyBits(LocalVariable value, long allowed, int depth)
        {
            if (depth > 8 || !uses.TryGetValue(value, out var list)) return true;   // unused
            foreach (var use in list)
            {
                if (use is { OpCode: OpCode.And, Operands: [LocalVariable, var a, var b] }
                    && (ReferenceEquals(a, value) ? b : ReferenceEquals(b, value) ? a : null) is Immediate { Value: var mask }
                    && (mask & ~allowed) == 0) continue;
                if (use is { OpCode: OpCode.Move, Operands: [LocalVariable copy, LocalVariable copied] } && ReferenceEquals(copied, value)
                    && defs.GetValueOrDefault(copy) == 1 && OnlyBits(copy, allowed, depth + 1)) continue;
                // identity convert (bitfield extract input) or a phi merging only this flag (same offset and width)
                if (use is { OpCode: OpCode.NumericConvert, Operands: [LocalVariable converted, TypeAnalysisContext to, TypeAnalysisContext from, LocalVariable input] }
                    && ReferenceEquals(input, value) && to.FullName == from.FullName && defs.GetValueOrDefault(converted) == 1
                    && OnlyBits(converted, allowed, depth + 1)) continue;
                if (use is { OpCode: OpCode.Phi, Operands: [LocalVariable merged, ..] } && defs.GetValueOrDefault(merged) == 1
                    && use.Operands.Skip(1).All(o => ReferenceEquals(o, value) || o is LocalVariable other && Origin(other) is { } oo && Origin(value) is { } vo && oo == vo)
                    && OnlyBits(merged, allowed, depth + 1)) continue;
                if (use is { OpCode: OpCode.ShiftRight or OpCode.ShiftRightUnsigned, Operands: [LocalVariable shifted, var source, Immediate { Value: >= 0 and < 32 } shift] }
                    && ReferenceEquals(source, value) && defs.GetValueOrDefault(shifted) == 1
                    && OnlyBits(shifted, allowed >> (int)shift.Value, depth + 1)) continue;
                return false;
            }
            return true;
        }
        var count = 0;
        foreach (var load in graph.Instructions)
        {
            if (load is not { OpCode: OpCode.Move, Operands: [LocalVariable loaded, MemoryOperand { Base: LocalVariable { Type: RuntimeClassTypeAnalysisContext }, Index: null, Addend: var offset }] }
                || defs.GetValueOrDefault(loaded) != 1) continue;
            long? constant = (offset, load.NativeReadSize) switch
            {
                (0xE0, 4) => 1,
                (0x12F, 1) when OnlyBits(loaded, 0x02, 0) => 0,
                (0x12E, 1) when OnlyBits(loaded, 0x01, 0) => 1,
                (0x12E, 2) when OnlyBits(loaded, 0x201, 0) => 1,
                _ => null,
            };
            if (constant is not { } value) continue;
            load.SetOperand(1, new Immediate(value));
            load.NativeReadSize = 0;
            count++;
        }
        return count;
    }
}
