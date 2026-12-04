using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (gap-dispatch r11) `fixed (char* p = s)` compiles to `p = s; if (s != null) p = s + RuntimeHelpers.OffsetToStringData` - the
// lifted p is a String-typed local fed object + int (verify "arithmetic on O and I8": StringExtensions.ToLowerSelf), and its
// loads [p] were typed as the string's klass. Proven shape only:
//  - an Add p, s, o with s a String local and o the result of RuntimeHelpers.get_OffsetToStringData (through conversions);
//  - every other definition of p a copy of the same s in the block that tests s against null and branches, where the Add sits
//    in the not-null successor (whose only predecessor is that block) before any read of p; or pointer steps p = p +/- k,
//    copies of p, or 0.
// Both string definitions become the pinned data address of s (PinnedStringAddress: null for a null string, like the native
// pair), p and its step / copy set become char*, and every load through them a char (all loads must be 2 bytes wide).
public static class FixedStringPointerRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var offsets = new HashSet<LocalVariable>();
        foreach (var call in graph.Instructions)
            if (call is { OpCode: OpCode.Call, Operands: [MethodAnalysisContext { Name: "get_OffsetToStringData", DeclaringType.FullName: "System.Runtime.CompilerServices.RuntimeHelpers" }, LocalVariable result, ..] })
                offsets.Add(result);
        if (offsets.Count == 0) return 0;
        for (var grew = true; grew;)
        {
            grew = false;
            foreach (var conversion in graph.Instructions)
                if (conversion is { OpCode: OpCode.NumericConvert or OpCode.Move, Operands: [LocalVariable to, .., LocalVariable from] }
                    && offsets.Contains(from) && graph.Instructions.Count(i => ReferenceEquals(i.Destination, to)) == 1 && offsets.Add(to)) grew = true;
        }
        var count = 0;
        var system = method.AppContext.SystemTypes;
        var trace = System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_FIXEDSTRING") == method.UnderlyingPointer.ToString("X");
        foreach (var add in graph.Instructions.ToList())
        {
            if (add is not { OpCode: OpCode.Add, Operands: [LocalVariable pointer, LocalVariable a, LocalVariable b] }) continue;
            var text = IsString(a) && offsets.Contains(b) ? a : IsString(b) && offsets.Contains(a) ? b : null;
            if (text == null || ReferenceEquals(pointer, text)) continue;
            var addBlock = graph.Blocks.FirstOrDefault(bl => bl.Instructions.Contains(add));
            if (addBlock == null) continue;
            // the pointer set: p and every local tied to it by copies or pointer steps
            var set = new HashSet<LocalVariable> { pointer };
            for (var grew = true; grew;)
            {
                grew = false;
                foreach (var i in graph.Instructions)
                    if (i is { OpCode: OpCode.Move, Operands: [LocalVariable to, LocalVariable from] } && (set.Contains(from) || set.Contains(to))
                        && !ReferenceEquals(from, text) && (set.Add(to) | set.Add(from))
                        || i is { OpCode: OpCode.Add or OpCode.Subtract, Operands: [LocalVariable stepTo, LocalVariable stepFrom, Immediate] }
                        && (set.Contains(stepFrom) || set.Contains(stepTo)) && (set.Add(stepTo) | set.Add(stepFrom))) grew = true;
            }
            if (set.Contains(text)) continue;
            var stringDefinitions = new List<Instruction>();
            var ok = true;
            foreach (var definition in graph.Instructions.Where(i => i.Destination is LocalVariable d && set.Contains(d)))
            {
                if (definition is { OpCode: OpCode.Add, Operands: [_, LocalVariable x, LocalVariable y] }
                    && (ReferenceEquals(x, text) && offsets.Contains(y) || ReferenceEquals(y, text) && offsets.Contains(x)))
                {
                    if (!ReferenceEquals(definition.Destination, pointer)) { ok = false; break; }
                    stringDefinitions.Add(definition);
                    continue;
                }
                if (definition is { OpCode: OpCode.Move, Operands: [LocalVariable copyTo, LocalVariable copied] } && ReferenceEquals(copied, text))
                {
                    if (!ReferenceEquals(copyTo, pointer) || !NullTestFeeds(graph, definition, text, addBlock, pointer)) { ok = false; break; }
                    stringDefinitions.Add(definition);
                    continue;
                }
                if (definition is { OpCode: OpCode.Move, Operands: [_, LocalVariable source] } && set.Contains(source)) continue;
                if (definition is { OpCode: OpCode.Add or OpCode.Subtract, Operands: [_, LocalVariable stepped, Immediate] } && set.Contains(stepped)) continue;
                if (definition is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 }] }) continue;
                if (trace) System.Console.Error.WriteLine($"FIXEDSTRING definition refused {definition}");
                ok = false;
                break;
            }
            if (!ok || stringDefinitions.Count(d => d.OpCode == OpCode.Add) != 1) { if (trace) System.Console.Error.WriteLine($"FIXEDSTRING defs ok={ok} {string.Join(" ; ", stringDefinitions)}"); continue; }
            // every other use of a set member: a 2-byte load or store through it, a step, a copy, a null test
            var loads = new List<Instruction>();
            // (gap-memory r17) or a 2-byte read the field resolution named as a String field of the pointer (p typed String until
            // here: ldrh [p, #0x10] = p.m_stringLength, ldrh [p, #0x14] = p.m_firstChar - copyString's chars 8 and 10): the bytes
            // at the field's offset, read through p again
            var fieldReads = new List<Instruction>();
            foreach (var use in graph.Instructions)
            {
                if (stringDefinitions.Contains(use)) continue;
                if (use is { OpCode: OpCode.Move, NativeReadSize: 2, Operands: [LocalVariable, FieldReference { Parent: null, Local: { } fieldRoot } stringField] }
                    && set.Contains(fieldRoot) && !stringField.Field.IsStatic && stringField.Field.DeclaringType?.FullName == "System.String"
                    && stringField.Offset > 0)
                {
                    fieldReads.Add(use);
                    loads.Add(use);
                    continue;
                }
                var sources = use.Operands.Skip(use.Destination != null ? 1 : 0).ToList();
                var direct = sources.OfType<LocalVariable>().Any(set.Contains);
                var throughMemory = use.Operands.OfType<MemoryOperand>().Any(m => m.Base is LocalVariable mb && set.Contains(mb));
                if (!direct && !throughMemory) continue;
                if (throughMemory)
                {
                    if (use is not { OpCode: OpCode.Move } || use.Operands.OfType<MemoryOperand>().Any(m => m.Index != null || m.Base is not LocalVariable)
                        || use.NativeReadSize is not (0 or 2) || use.NativeWriteSize is not (0 or 2) || use.NativeReadSize + use.NativeWriteSize != 2)
                    { if (trace) System.Console.Error.WriteLine($"FIXEDSTRING memory use refused {use} r={use.NativeReadSize} w={use.NativeWriteSize}"); ok = false; break; }
                    if (use.Operands[1] is MemoryOperand) loads.Add(use);
                    continue;
                }
                if (use is { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable] }
                    || use is { OpCode: OpCode.Add or OpCode.Subtract, Operands: [_, LocalVariable, Immediate] }
                    || use is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, LocalVariable, Immediate { Value: 0 }] }) continue;
                if (trace) System.Console.Error.WriteLine($"FIXEDSTRING use refused {use}");
                ok = false;
                break;
            }
            if (!ok) continue;
            // a load's destination is a char only when nothing else defines it
            if (loads.Any(l => l.Destination is not LocalVariable loaded || set.Contains(loaded)
                    || graph.Instructions.Any(i => ReferenceEquals(i.Destination, loaded) && !loads.Contains(i)))) continue;
            foreach (var read in fieldReads)
            {
                var field = (FieldReference)read.Operands[1];
                read.SetOperand(1, new MemoryOperand(field.Local, null, field.Offset, 0));
            }
            var pointerType = system.SystemCharType.MakePointerType();
            foreach (var member in set) member.Type = pointerType;
            foreach (var definition in stringDefinitions)
            {
                definition.OpCode = OpCode.Move;
                definition.SetOperands(pointer, new PinnedStringAddress(text));
                definition.NativeArithmeticSize = 0;
            }
            foreach (var load in loads) ((LocalVariable)load.Destination!).Type = system.SystemCharType;
            count++;
        }
        return count;
    }

    private static bool IsString(LocalVariable local) => local.Type?.FullName == "System.String";

    // `p = s` in a block ending in a branch on s == null / s != null, the add's block being the not-null successor, entered only
    // from there, and not reading p before the add
    private static bool NullTestFeeds(Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, Instruction copy, LocalVariable text, Cpp2IL.Core.Graphs.Block addBlock, LocalVariable pointer)
    {
        var block = graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(copy));
        if (block == null || block.Instructions.LastOrDefault(i => i.OpCode != OpCode.Nop) is not { OpCode: OpCode.ConditionalJump, Operands: [Cpp2IL.Core.Graphs.Block target, LocalVariable condition] }
            || block.Successors.Count != 2 || !block.Successors.Contains(addBlock) || addBlock.Predecessors is not [var only] || !ReferenceEquals(only, block)) return false;
        var tests = block.Instructions.Where(i => ReferenceEquals(i.Destination, condition)).ToList();
        if (tests is not [{ OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, LocalVariable tested, Immediate { Value: 0 }] } test]
            || !ReferenceEquals(tested, text)) return false;
        // the not-null successor: the jump target of `s != null`, the other one of `s == null`
        var notNull = test.OpCode == OpCode.CheckNotEqual ? target : block.Successors.First(s => !ReferenceEquals(s, target));
        if (!ReferenceEquals(notNull, addBlock) || ReferenceEquals(block.Successors[0], block.Successors[1])) return false;
        // the copy after the test's last redefinition of s, and p not read in the add's block before the add
        if (block.Instructions.Skip(block.Instructions.IndexOf(copy) + 1).Any(i => ReferenceEquals(i.Destination, text) || ReferenceEquals(i.Destination, pointer))) return false;
        foreach (var i in addBlock.Instructions)
        {
            if (i.OpCode == OpCode.Add && i.Operands.Skip(1).Any(o => ReferenceEquals(o, text))) return true;
            if (i.Operands.Any(o => ReferenceEquals(o, pointer) || o is MemoryOperand { Base: var mb } && ReferenceEquals(mb, pointer))) return false;
        }
        return false;
    }
}
