using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) clang turns a `switch` that only maps values to constants into a lookup table in .rodata:
//     sub w8, w0, #1; and w9, w8, #0xff; cmp w9, #6; b.hi default; sxtb x8, w8; adrp x9, T; add x9, x9, #0x200; ldr w0, [x9, x8, lsl #2]
// The read [T + i*4] names no managed storage. When T is a constant address in the image's read-only segments and the index
// range is PROVEN on the edge into the access - the index and the guarding branch condition are functions of one root value's
// low <= 16 bits (masks, narrowing conversions), so every root value is tried - the table is that many entries read from the image:
// the access becomes a read of a local array built from them (new T[n] { ... }[i]). Anything not proven stays an unmanaged read.
public static class ConstantTableLookupRecovery
{
    private const int MaxBits = 16;

    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary is not LibCpp2IL.NintendoSwitch.NsoFile nso) return 0;
        var system = method.AppContext.SystemTypes;
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        // (gap-typetail-b) table loads whose base is a different constant table per predecessor: one load per predecessor first
        SplitPhiTableBases(method, graph, ref nextIndex);
        var definitions = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.Count() == 1 ? g.Single() : null);
        var count = 0;
        foreach (var block in graph.Blocks.ToList())
        foreach (var access in block.Instructions.ToArray())
        {
            int slot, width;
            if (access is { OpCode: OpCode.Move, Operands: [LocalVariable or FieldReference, MemoryOperand] }) { slot = 1; width = access.NativeReadSize; }
            else if (access is { OpCode: OpCode.Return, Operands: [MemoryOperand] }) { slot = 0; width = ReturnWidth(method); }
            else continue;
            // (gap-typetail-b) a table of 8-byte pointers to string literal slots: LiteralSlotTable
            if (width == 8 && slot == 1)
            {
                if (LiteralSlotTable(method, graph, block, access, definitions, ref nextIndex)) count++;
                continue;
            }
            if (width is not (1 or 2 or 4)) continue;
            var memory = (MemoryOperand)access.Operands[slot];
            // (gap-battlelogic r2) the element address formed first: [P + a] with P = T + (i << log2(width)), T a constant (`add x8, x9,
            // w8, sxtb #2; ldr w21, [x8]` - Handler.Waza.handler_SizenNoTikara's ground table): [T + i*width + a]
            if (memory is { Base: LocalVariable formed, Index: null } && definitions.GetValueOrDefault(formed) is { OpCode: OpCode.Add,
                    Operands: [_, LocalVariable formedLeft, LocalVariable formedRight] }
                && (definitions.GetValueOrDefault(formedRight) is { OpCode: OpCode.ShiftLeft, Operands: [_, LocalVariable shiftedR, Immediate shiftR] } && (1L << (int)shiftR.Value) == width
                        && Constant(formedLeft, definitions, 0) != null ? (formedLeft, shiftedR)
                    : definitions.GetValueOrDefault(formedLeft) is { OpCode: OpCode.ShiftLeft, Operands: [_, LocalVariable shiftedL, Immediate shiftL] } && (1L << (int)shiftL.Value) == width
                        && Constant(formedRight, definitions, 0) != null ? (formedRight, shiftedL) : (null, null)) is ({ } formedBase, { } formedIndex))
                memory = new MemoryOperand(formedBase, formedIndex, memory.Addend, width);
            if (memory is not { Base: LocalVariable tableBase, Index: LocalVariable index }) continue;
            if (memory.Scale != width && !(width == 1 && memory.Scale is 0 or 1)) continue;
            var trace = ("," + Environment.GetEnvironmentVariable("CPP2IL_TRACE_TABLE") + ",").Contains("," + method.UnderlyingPointer.ToString("X") + ",");
            if (trace) Console.Error.WriteLine($"table access {access} width={width}");
            if (Constant(tableBase, definitions, 0) is not { } baseAddress) continue;
            var table = baseAddress + memory.Addend;
            if (table <= 0) continue;
            if (trace) Console.Error.WriteLine($"table base {table:X} guard {Guard(graph, block)}");
            var values = ProvenIndexValues(graph, block, access, index, definitions, method);
            if (trace) Console.Error.WriteLine($"table values {(values == null ? "null" : string.Join(",", values.OrderBy(v => v).Take(20)))}");
            if (values == null || values.Count == 0 || values.Min() < 0 || values.Max() >= 4096) continue;
            var n = (int)values.Max() + 1;
            if (nso.ReadOnlyMappedData((ulong)table, n * width) is not { } bytes) continue;
            var unsigned = width < 4 ? TypeTailRecovery.UnsignedLoad(method.AppContext, access.NativeAddress) : false;
            // the element type: what the read is stored into, else the load's own width / extension
            var destinationType = slot == 1 ? access.Operands[0] switch { LocalVariable l => l.Type, FieldReference f => f.Field.FieldType, _ => null }
                : method.ReturnType;
            var scalar = destinationType is { IsEnumType: true } ? destinationType.EnumUnderlyingType : destinationType;
            // (a float table: ldr s0 / a 4-byte read into a float field)
            var floats = width == 4 && scalar?.FullName == "System.Single";
            TypeAnalysisContext element = width switch
            {
                4 => floats ? system.SystemSingleType : scalar?.FullName == "System.UInt32" ? system.SystemUInt32Type : system.SystemInt32Type,
                2 => unsigned ? system.SystemUInt16Type : system.SystemInt16Type,
                _ => unsigned ? system.SystemByteType : system.SystemSByteType,
            };
            if (scalar != null && TypeSizes.IsScalarValueType(scalar) && !floats && scalar.FullName is "System.Single" or "System.Double" or "System.Boolean") continue;
            if (scalar != null && !scalar.IsValueType) continue;
            if (slot == 1 && width < 4 && scalar != null && TypeSizes.UnboxedSize(scalar, 8) != width) continue;   // a widened narrow load
            var name = "constant_table_" + nextIndex;
            var arrayType = element.MakeSzArrayType();
            var tableLocal = new LocalVariable(name, new Register(null, name), arrayType);
            method.Locals.Add(tableLocal);
            var prefix = new List<Instruction> { new(nextIndex++, OpCode.NewArr, tableLocal, arrayType, new Immediate(n)) };
            for (var k = 0; k < n; k++)
            {
                long entry = width switch
                {
                    4 => element.FullName == "System.UInt32" ? BitConverter.ToUInt32(bytes, k * 4) : BitConverter.ToInt32(bytes, k * 4),
                    2 => unsigned ? BitConverter.ToUInt16(bytes, k * 2) : BitConverter.ToInt16(bytes, k * 2),
                    _ => unsigned ? bytes[k] : (sbyte)bytes[k],
                };
                IOperand value = floats ? new FloatLiteral(BitConverter.ToSingle(bytes, k * 4)) : new Immediate(entry);
                prefix.Add(new Instruction(nextIndex++, OpCode.Move, new ArrayAccess(tableLocal, new Immediate(k)), value));
            }
            block.Instructions.InsertRange(block.Instructions.IndexOf(access), prefix);
            foreach (var branch in graph.Instructions)
            for (var s = 0; s < branch.Operands.Count; s++)
                if (ReferenceEquals(branch.Operands[s], access)) branch.SetOperand(s, prefix[0]);
            access.SetOperand(slot, new ArrayAccess(tableLocal, index));
            access.NativeReadSize = 0;
            if (slot == 1 && access.Operands[0] is LocalVariable { Type: null } loaded && definitions.GetValueOrDefault(loaded) != null)
                loaded.Type = element;
            count++;
        }
        if (count > 0) DeadCodeEliminator.Run(graph);
        return count;
    }

    // (gap-typetail-b) two switches sharing their table read (clang tail-merges `ldr w19, [x9, w8, sxtw #2]` after
    // `x9 = T1` in one arm and `x9 = T2` in the other: XMenuTop.PlaySeDecide, MainModule.GetDetailRule): the base is a constant
    // per predecessor of the read's block J. When the read is J's first instruction (only copies before it that touch neither
    // base nor index), every predecessor P has J as its only successor and defines the base in P itself as a constant (its last
    // definition there), the read moves into each P as t = [T_P + i*s] (a fresh single-definition base local), and J reads t.
    // Each per-P read is then an ordinary table access with its own guard chain (or stays an unmanaged read in P, as before).
    private static void SplitPhiTableBases(MethodAnalysisContext method, ISILControlFlowGraph graph, ref int nextIndex)
    {
        var all = graph.Instructions.ToList();
        var defCounts = all.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.Count());
        foreach (var join in graph.Blocks.ToList())
        {
            if (join.Predecessors.Count < 2 || join.Predecessors.Distinct().Count() != join.Predecessors.Count) continue;
            for (var at = 0; at < join.Instructions.Count; at++)
            {
                var access = join.Instructions[at];
                int slot, width;
                if (access is { OpCode: OpCode.Move, Operands: [LocalVariable or FieldReference, MemoryOperand] }) { slot = 1; width = access.NativeReadSize; }
                else if (access is { OpCode: OpCode.Return, Operands: [MemoryOperand] }) { slot = 0; width = ReturnWidth(method); }
                else break;
                if (width is not (1 or 2 or 4) || access.Operands[slot] is not MemoryOperand { Base: LocalVariable tableBase, Index: LocalVariable index } memory
                    || defCounts.GetValueOrDefault(tableBase) < 2 || ReferenceEquals(tableBase, index)) break;
                // before the read: copies only, touching neither base nor index
                if (join.Instructions.Take(at).Any(i => !(i is { OpCode: OpCode.Move or OpCode.Nop } && i.NativeReadSize == 0
                        && !ReferenceEquals(i.Destination, tableBase) && !ReferenceEquals(i.Destination, index) && i.Destination is LocalVariable or null))) break;
                var bases = new List<(Block Arm, long Address)>();
                foreach (var arm in join.Predecessors)
                {
                    if (ReferenceEquals(arm, join) || arm.Successors.Count != 1) break;
                    var last = arm.Instructions.LastOrDefault(i => ReferenceEquals(i.Destination, tableBase));
                    if (last == null) break;
                    var position = arm.Instructions.IndexOf(last);
                    if (arm.Instructions.Skip(position + 1).Any(i => ReferenceEquals(i.Destination, index) || i.OpCode is OpCode.Call or OpCode.CallVoid)) break;
                    long? constant = last switch
                    {
                        { OpCode: OpCode.Move, Operands: [_, Immediate k] } => k.Value,
                        { OpCode: OpCode.Add, Operands: [_, Immediate a, Immediate b] } => a.Value + b.Value,
                        _ => null,
                    };
                    if (constant is not { } address || address + memory.Addend <= 0) break;
                    bases.Add((arm, address));
                }
                if (bases.Count != join.Predecessors.Count) break;
                var name = "table_value_" + nextIndex;
                var valueType = slot == 1
                    ? access.Operands[0] switch { LocalVariable l => l.Type, FieldReference f => f.Field.FieldType, _ => null }
                    : method.ReturnType;
                var value = new LocalVariable(name, new Register(null, name), valueType);
                method.Locals.Add(value);
                foreach (var (arm, address) in bases)
                {
                    var baseName = "table_base_" + nextIndex;
                    var armBase = new LocalVariable(baseName, new Register(null, baseName), tableBase.Type);
                    method.Locals.Add(armBase);
                    var insert = arm.Instructions.Count > 0 && arm.Instructions[^1].OpCode == OpCode.Jump ? arm.Instructions.Count - 1 : arm.Instructions.Count;
                    var read = new Instruction(nextIndex++, OpCode.Move, value, new MemoryOperand(armBase, index, memory.Addend, memory.Scale)) { NativeReadSize = width, NativeAddress = access.NativeAddress };
                    arm.Instructions.Insert(insert, read);
                    arm.Instructions.Insert(insert, new Instruction(nextIndex++, OpCode.Move, armBase, new Immediate(address)));
                }
                access.SetOperand(slot, value);
                access.NativeReadSize = 0;
                break;
            }
        }
    }

    // (gap-typetail-b) `switch (x) { case A: s = "a"; ... }` with string results compiles to a table of POINTERS in relocated data:
    //     cmp w8, #8; b.hi default; adrp x9, T; add x9, x9, #off; ldr x8, [x9, w8, sxtw #3]; ldr x21, [x8]
    // each entry the address of a string literal's metadata slot (what a GOT slot holds), the second load the literal. With the
    // index range proven exactly as for the scalar tables, every entry 0..n-1 resolving to a string literal usage (the GOT-slot
    // reading GotSelectValueRecovery uses), and the pointer y read from the table used ONLY by full-width loads at offset 0 later
    // in the same block (the index not redefined in between), y = new string[n] { ... }[i] and each such load a copy of y.
    private static bool LiteralSlotTable(MethodAnalysisContext method, ISILControlFlowGraph graph, Block block, Instruction access,
        Dictionary<LocalVariable, Instruction?> definitions, ref int nextIndex)
    {
        if (access.Operands is not [LocalVariable pointer, MemoryOperand { Base: LocalVariable tableBase, Index: LocalVariable index, Scale: 8 } memory]
            || ReferenceEquals(pointer, index) || ReferenceEquals(pointer, tableBase) || definitions.GetValueOrDefault(pointer) == null) return false;
        var trace = ("," + Environment.GetEnvironmentVariable("CPP2IL_TRACE_TABLE") + ",").Contains("," + method.UnderlyingPointer.ToString("X") + ",");
        if (Constant(tableBase, definitions, 0) is not { } baseAddress) return false;
        var table = baseAddress + memory.Addend;
        if (table <= 0) return false;
        var values = ProvenIndexValues(graph, block, access, index, definitions, method);
        if (trace) Console.Error.WriteLine($"literal table {table:X} values {(values == null ? "null" : string.Join(",", values.OrderBy(v => v).Take(20)))}");
        if (values == null || values.Count == 0 || values.Min() < 0 || values.Max() >= 512) return false;
        var n = (int)values.Max() + 1;
        var literals = new List<IOperand>();
        for (var k = 0; k < n; k++)
        {
            if (GotSelectValueRecovery.Resolve(method, (ulong)(table + 8L * k)) is not StringLiteral literal) return false;
            literals.Add(literal);
        }
        // every use of the pointer: a full-width read through it at offset 0, after the access in this block
        var at = block.Instructions.IndexOf(access);
        var consumers = new List<Instruction>();
        foreach (var instruction in graph.Instructions)
        {
            if (ReferenceEquals(instruction, access)) continue;
            var uses = instruction.Operands.Select((o, k) => (o, k)).Where(t => !(t.k == 0 && instruction.Destination != null) && Names(t.o, pointer)).ToList();
            if (instruction.Destination is MemoryOperand target && Names(target, pointer)) return false;
            if (uses.Count == 0) continue;
            if (instruction is not { OpCode: OpCode.Move, NativeReadSize: 8, Operands: [LocalVariable, MemoryOperand { Base: LocalVariable b, Index: null, Addend: 0 }] }
                || !ReferenceEquals(b, pointer) || block.Instructions.IndexOf(instruction) is var position && position <= at) return false;
            // nothing between the access and the read redefines the pointer or the index
            if (block.Instructions.Skip(at + 1).Take(position - at - 1).Any(i => ReferenceEquals(i.Destination, pointer) || ReferenceEquals(i.Destination, index)
                || i.ImplicitDefinition is { } r && (r.Number == pointer.Register.Number && r.Name == pointer.Register.Name))) return false;
            consumers.Add(instruction);
        }
        if (consumers.Count == 0) return false;
        var stringType = method.AppContext.SystemTypes.SystemStringType;
        var arrayType = stringType.MakeSzArrayType();
        var name = "literal_table_" + nextIndex;
        var tableLocal = new LocalVariable(name, new Register(null, name), arrayType);
        method.Locals.Add(tableLocal);
        var prefix = new List<Instruction> { new(nextIndex++, OpCode.NewArr, tableLocal, arrayType, new Immediate(n)) };
        for (var k = 0; k < n; k++)
            prefix.Add(new Instruction(nextIndex++, OpCode.Move, new ArrayAccess(tableLocal, new Immediate(k)), literals[k]));
        block.Instructions.InsertRange(at, prefix);
        foreach (var branch in graph.Instructions)
        for (var s = 0; s < branch.Operands.Count; s++)
            if (ReferenceEquals(branch.Operands[s], access)) branch.SetOperand(s, prefix[0]);
        access.SetOperand(1, new ArrayAccess(tableLocal, index));
        access.NativeReadSize = 0;
        pointer.Type = stringType;
        foreach (var read in consumers)
        {
            read.SetOperand(1, pointer);
            read.NativeReadSize = 0;
        }
        return true;

        static bool Names(IOperand operand, LocalVariable local) => operand switch
        {
            LocalVariable l => ReferenceEquals(l, local),
            MemoryOperand m => ReferenceEquals(m.Base, local) || ReferenceEquals(m.Index, local),
            FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Names(f.Parent, local),
            AddressOf a => Names(a.Target, local),
            ArrayAccess a => ReferenceEquals(a.Array, local) || Names(a.Index, local),
            ArrayLength a => ReferenceEquals(a.Array, local),
            _ => false,
        };
    }

    private static int ReturnWidth(MethodAnalysisContext method)
    {
        var type = method.ReturnType;
        if (type.FullName == "System.Void" || !type.IsValueType) return 0;
        var scalar = type.IsEnumType ? type.EnumUnderlyingType : type;
        if (scalar == null || !TypeSizes.IsScalarValueType(scalar) || scalar.FullName is "System.Single" or "System.Double") return 0;
        return (int)TypeSizes.UnboxedSize(scalar, 8);
    }

    // a constant address built in registers: adrp + add (Add of two immediates), a copy of one
    private static long? Constant(IOperand operand, Dictionary<LocalVariable, Instruction?> definitions, int depth)
    {
        if (depth > 6) return null;
        if (operand is Immediate immediate) return immediate.Value;
        if (operand is not LocalVariable local || definitions.GetValueOrDefault(local) is not { } definition) return null;
        return definition switch
        {
            { OpCode: OpCode.Move, Operands: [_, var source] } => Constant(source, definitions, depth + 1),
            { OpCode: OpCode.Add, Operands: [_, var left, var right] } when Constant(left, definitions, depth + 1) is { } a
                && Constant(right, definitions, depth + 1) is { } b => a + b,
            _ => null,
        };
    }

    // the index values on the way to the access: the nearest guard's proof (IndexValues); when that guard proves nothing,
    // (gap-typetail-b) every guard up the chain of single-predecessor blocks (up to 12) that proves something on its own, the
    // sets intersected - each set holds every index value its guard lets through, so the intersection still holds every value
    // that reaches the access. A guard on another value (an array length tested between the range check and the access:
    // Message_SideEffectOff) proves nothing and is skipped. Here a root with several definitions is allowed when all of them are
    // constants and none lies in the chain (the same value at every guard and at the access: an index chosen per path, then
    // range-checked - TrainerWork.IsTagTranier); a root with one definition must not have it in the chain either.
    private static HashSet<long>? ProvenIndexValues(ISILControlFlowGraph graph, Block block, Instruction access, LocalVariable index,
        Dictionary<LocalVariable, Instruction?> definitions, MethodAnalysisContext method)
    {
        HashSet<long>? result = null;
        if (Guard(graph, block) is var (condition, polarity) && condition != null
            && IndexValues(index, condition, polarity, definitions, method) is { } first)
        {
            // (gap-memory r23) a guard that alone leaves indices outside any table (a case-set bit test after the range check):
            // narrowed by the dominating guards below
            if (first.Count == 0 || first.Min() >= 0 && first.Max() < 4096) return first;
            result = first;
        }
        var simplified = LaneSimplified(definitions);
        var chain = new List<Block> { block };
        var current = block;
        for (var depth = 0; depth < 12; depth++)
        {
            if (current.Predecessors.Count != 1) break;
            var predecessor = current.Predecessors[0];
            if (predecessor.Instructions.Count == 0 || chain.Contains(predecessor)) break;
            chain.Add(predecessor);
            var last = predecessor.Instructions[^1];
            if (last is { OpCode: OpCode.ConditionalJump, Operands: [var target, LocalVariable guard] })
            {
                var taken = target switch { Block b => b, Instruction i => graph.FindBlockByInstruction(i), _ => null };
                if (taken == null || predecessor.Successors.Count != 2 || predecessor.Successors.Distinct().Count() != 2) break;
                // (gap-memory r23) first as the access block's own guard is proven (one root defined once or a parameter: the same
                // value at every guard); the intersection of the per-guard index sets holds every index reachable through all of them
                var values = IndexValues(index, guard, ReferenceEquals(taken, current), definitions, method)
                    ?? IndexValues(index, guard, ReferenceEquals(taken, current), ChainReachingDefinitions(simplified, chain, access), method,
                    (root, nodes) => RootValuesOutside(graph, root, nodes, chain, definitions, method));
                if (Environment.GetEnvironmentVariable("CPP2IL_TRACE_TABLE_CHAIN") == "1")
                    Console.Error.WriteLine($"  chain guard {guard} in {predecessor.ID}: {(values == null ? "null" : string.Join(",", values.OrderBy(v => v).Take(12)))}");
                if (values != null) result = result == null ? values : result.Intersect(values).ToHashSet();
            }
            else if (predecessor.Successors.Count != 1) break;
            current = predecessor;
        }
        return result ?? DirectlyBoundedValues(graph, block, index, definitions);
    }

    // (gap-battlelogic r2/r3) the index itself compared unsigned with a constant on the way in (`sub x8, x21, #3; cmp x8, #9; b.hi`
    // over a full 64-bit x21 - BtlAiExpert.ExpertAI_TypeCheck's type tables; the root has too many bits to enumerate): every index
    // reaching the access is in 0..K. Each other guard of the straight chain that is a function of the index alone then filters
    // those values (the case-set bit test `0x36d >> i & 1`); a guard that is not is left out (the bound alone is proven).
    // The index must be defined once (the same value at the guards and at the access).
    private static HashSet<long>? DirectlyBoundedValues(ISILControlFlowGraph graph, Block block, LocalVariable index,
        Dictionary<LocalVariable, Instruction?> definitions)
    {
        if (definitions.GetValueOrDefault(index) == null) return null;
        var guards = new List<(LocalVariable Condition, bool Polarity)>();
        var current = block; var chain = new HashSet<Block> { block };
        for (var depth = 0; depth < 12 && current.Predecessors.Count == 1; depth++)
        {
            var predecessor = current.Predecessors[0];
            if (!chain.Add(predecessor) || predecessor.Instructions.Count == 0) break;
            if (predecessor.Instructions[^1] is { OpCode: OpCode.ConditionalJump, Operands: [var target, LocalVariable guard] })
            {
                var taken = target switch { Block b => b, Instruction i => graph.FindBlockByInstruction(i), _ => null };
                if (taken == null || predecessor.Successors.Count != 2 || predecessor.Successors.Distinct().Count() != 2) break;
                guards.Add((guard, ReferenceEquals(taken, current)));
            }
            else if (predecessor.Successors.Count != 1) break;
            current = predecessor;
        }
        long? bound = null;
        foreach (var (condition, polarity) in guards)
            if (!polarity && UnsignedAbove(condition, index, definitions) is { } k && (bound == null || k < bound)) bound = k;
        if (bound is not { } limit || limit < 0 || limit >= 4096) return null;
        var values = new HashSet<long>();
        for (long v = 0; v <= limit; v++)
        {
            var keep = true;
            foreach (var (condition, polarity) in guards)
            {
                var cache = new Dictionary<LocalVariable, long> { [index] = Wrap(v, index.Type) };
                if (Evaluate(condition, cache, definitions) is { } c && (c != 0) != polarity) { keep = false; break; }
            }
            if (keep) values.Add(v);
        }
        return values;
    }

    // `index >u K` as the flag lowering writes it for `cmp i, #K; b.hi`: And(Not(CheckLess(i, K)), Not(CheckEqual(i - K, 0)))
    private static long? UnsignedAbove(LocalVariable condition, LocalVariable index, Dictionary<LocalVariable, Instruction?> definitions)
    {
        Instruction? D(IOperand o) => o is LocalVariable l ? definitions.GetValueOrDefault(l) : null;
        if (D(condition) is not { OpCode: OpCode.And, Operands: [_, var a, var b] }) return null;
        // (the carry flag's compare: unsigned, its destination the lowering's C register)
        long? Carry(IOperand o) => D(o) is { OpCode: OpCode.Not, Operands: [_, var x] } && x is LocalVariable { Register.Name: ['C', '_', ..] or "C" }
            && D(x) is { OpCode: OpCode.CheckLess, Operands: [_, LocalVariable i, Immediate k] }
            && ReferenceEquals(i, index) ? k.Value : null;
        long? NotZero(IOperand o) => D(o) is { OpCode: OpCode.Not, Operands: [_, var x] } && D(x) is { OpCode: OpCode.CheckEqual, Operands: [_, var diff, Immediate { Value: 0 }] }
            && D(diff) is { OpCode: OpCode.Subtract, Operands: [_, LocalVariable i, Immediate k] } && ReferenceEquals(i, index) ? k.Value : null;
        if (Carry(a) is { } k1 && NotZero(b) == k1) return k1;
        if (Carry(b) is { } k2 && NotZero(a) == k2) return k2;
        return null;
    }

    // (gap-typetail-b) for the proof only: a right shift that takes exactly one lane out of a value packed from zero-extended
    // lanes (x = a | b << 8 | c << 16; x >> 16 when nothing lies above c; (lo | hi << 32) >> 32) is that lane - so the index and
    // its guards depend on one leaf (the lane's source) instead of every lane's (HoneyWork pair returns, packed list elements)
    private static Dictionary<LocalVariable, Instruction?> LaneSimplified(Dictionary<LocalVariable, Instruction?> definitions)
    {
        Dictionary<LocalVariable, Instruction?>? copy = null;
        foreach (var (local, d) in definitions)
        {
            if (d is not { OpCode: OpCode.ShiftRightUnsigned, Operands: [_, LocalVariable packed, Immediate { Value: > 0 and < 64 and var k }] }
                || local.Type == null || Width(local.Type) <= 0 || Lanes(packed, definitions, 0) is not { Count: >= 2 } lanes) continue;
            var at = lanes.Where(l => l.Shift == k).ToList();
            if (at.Count != 1 || lanes.Any(l => l.Shift != k && l.Shift + l.Width > k) || at[0].Width > Width(local.Type)) continue;
            copy ??= new Dictionary<LocalVariable, Instruction?>(definitions);
            copy[local] = new Instruction(-1, OpCode.Move, local, at[0].Lane);
        }
        return copy ?? definitions;
    }

    // the zero-extended lanes a value is packed from (Or of lanes shifted left by constants), null when it is not such a value
    private static List<(LocalVariable Lane, long Shift, int Width)>? Lanes(LocalVariable value, Dictionary<LocalVariable, Instruction?> definitions, int depth)
    {
        if (depth > 12 || definitions.GetValueOrDefault(value) is not { } d) return null;
        switch (d)
        {
            case { OpCode: OpCode.Or, Operands: [_, LocalVariable a, LocalVariable b] }:
                return Lanes(a, definitions, depth + 1) is { } la && Lanes(b, definitions, depth + 1) is { } lb ? [.. la, .. lb] : null;
            case { OpCode: OpCode.ShiftLeft, Operands: [_, LocalVariable a, Immediate { Value: >= 0 and < 64 and var s }] }:
                return Lanes(a, definitions, depth + 1) is { } shifted ? shifted.Select(l => (l.Lane, l.Shift + s, l.Width)).ToList() : null;
            case { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, LocalVariable a] }:
                return Lanes(a, definitions, depth + 1);
            case { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext target, TypeAnalysisContext from, LocalVariable x] }:
            {
                var tw = Width(target); var fw = Width(from);
                if (tw <= 0 || fw <= 0) return null;
                // a pack seen through a conversion that keeps every lane
                if (Lanes(x, definitions, depth + 1) is { Count: >= 2 } inner && inner.All(l => l.Shift + l.Width <= Math.Min(tw, fw))) return inner;
                // a zero extension: one lane of the source's width
                if (Unsigned(from) && fw < tw) return [(value, 0, fw)];
                return null;
            }
            default: return null;
        }
    }

    // (gap-typetail-b) registers assigned in several places and also inside the chain (x8 = w20 - 2 on one way, x8 = w20 - 5 on
    // another; x8 = x8 - 1; ...; x8 = sxtb w8): the chain is one path, so it is renamed for the proof like SSA - each assignment in
    // the chain a new version, every read in the chain the version current there, the value on entry a fresh leaf (unknown but
    // one value). A register then means its last version in the chain (the one the access reads). Instructions of the chain
    // that read or write such registers take part as renamed copies (the graph is untouched).
    private static Dictionary<LocalVariable, Instruction?> ChainReachingDefinitions(Dictionary<LocalVariable, Instruction?> definitions,
        List<Block> chain, Instruction access)
    {
        // the chain in execution order: farthest block first; the access block (chain[0]) last, up to the access
        var ordered = Enumerable.Reverse(chain).Take(chain.Count - 1).SelectMany(b => b.Instructions)
            .Concat(chain[0].Instructions.TakeWhile(i => !ReferenceEquals(i, access))).ToList();
        var tracked = ordered.Where(i => i.Destination is LocalVariable l && definitions.TryGetValue(l, out var d) && d == null)
            .Select(i => (LocalVariable)i.Destination!).ToHashSet();
        if (tracked.Count == 0) return definitions;
        var copy = new Dictionary<LocalVariable, Instruction?>(definitions);
        var current = tracked.ToDictionary(l => l, l => new LocalVariable(l.Name + "_entry", new Register(null, l.Name + "_entry"), l.Type));
        foreach (var i in ordered)
        {
            var hasDestination = i.Destination != null;
            var reads = i.Operands.Skip(hasDestination ? 1 : 0).Any(o => o is LocalVariable l && tracked.Contains(l));
            var writes = i.Destination is LocalVariable w && tracked.Contains(w);
            // a tracked register used in an address: not renamed (left as it is, so the proof refuses through it)
            if (!reads && !writes) continue;
            var operands = i.Operands.Select((o, k) => k == 0 && hasDestination ? o : o is LocalVariable l && current.TryGetValue(l, out var v) ? v : o).ToList();
            if (writes)
            {
                var written = (LocalVariable)i.Destination!;
                var version = new LocalVariable(written.Name + "_v" + copy.Count, new Register(null, written.Name + "_v" + copy.Count), written.Type);
                operands[0] = version;
                copy[version] = Renamed(i, operands);
                current[written] = version;
            }
            else if (i.Destination is LocalVariable d)
                copy[d] = Renamed(i, operands);
        }
        foreach (var l in tracked) copy[l] = copy.GetValueOrDefault(current[l]);
        return copy;

        // the same instruction (its comparison signedness, read width ...) on renamed operands, outside the graph
        static Instruction Renamed(Instruction original, List<IOperand> operands)
        {
            var clone = original.CloneWithIndex(-1);
            clone.SetOperands(operands);
            return clone;
        }
    }

    // (gap-typetail-b) the values a root can hold at the chain's guards and its access: none of its definitions inside the chain
    // (else null = refused); all definitions constants (or copies of locals chosen among constants) -> those constants; otherwise
    // every value (empty set = no restriction: the caller enumerates the root's bits as for a single definition)
    private static HashSet<long>? RootValuesOutside(ISILControlFlowGraph graph, LocalVariable root, IEnumerable<LocalVariable> nodes,
        List<Block> chain, Dictionary<LocalVariable, Instruction?> definitions, MethodAnalysisContext method)
    {
        var defs = graph.Instructions.Where(i => ReferenceEquals(i.Destination, root)).ToList();
        if (defs.Any(d => chain.Any(b => b.Instructions.Contains(d)))) return null;
        if (defs.Count <= 1) return [];
        // a root assigned in several places: every value computed from it on the way (the index, the conditions) is computed
        // inside the chain, i.e. from the value the root holds there - not from an earlier assignment
        foreach (var node in nodes)
            if (!ReferenceEquals(node, root) && definitions.GetValueOrDefault(node) is { } nd && !chain.Any(b => b.Instructions.Contains(nd)))
                return null;
        // constants, directly or through register copies of locals defined only by constants (x8 = 2 on one path, x8 = x8' on
        // another where x8' is itself chosen among constants)
        var constants = new HashSet<long>();
        var seen = new HashSet<LocalVariable> { root };
        var pending = new Queue<Instruction>(defs);
        // values of a narrow type (a byte / short field read, a conversion from one): every value its register can hold
        var narrow = true;
        void Narrow(TypeAnalysisContext? type)
        {
            var t = type is { IsEnumType: true } ? type.EnumUnderlyingType : type;
            if (t == null || Width(t) is not (8 or 16) || !narrow) { narrow = false; return; }
            // both extensions (the native load may zero- or sign-extend whatever the declared signedness): a superset
            var w = Width(t);
            for (var v = -(1L << (w - 1)); v < (1L << w); v++) constants.Add(v);
        }
        while (pending.Count > 0)
        {
            var d = pending.Dequeue();
            if (d is { OpCode: OpCode.Move, Operands: [_, Immediate k] }) { constants.Add(k.Value); continue; }
            if (d is { OpCode: OpCode.Move, Operands: [_, FieldReference f] }) { Narrow(f.Field.FieldType); if (!narrow) return []; continue; }
            if (d is { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext, TypeAnalysisContext from, _] }) { Narrow(from); if (!narrow) return []; continue; }
            // anything else: not a constant choice - the value is unknown but the same at every guard and at the access (no
            // definition in the chain): every value, enumerated by bits as for a single definition
            if (d is not { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, LocalVariable source] } || seen.Count > 16) return [];
            if (!seen.Add(source)) continue;
            var sourceDefs = graph.Instructions.Where(i => ReferenceEquals(i.Destination, source)).ToList();
            if (sourceDefs.Count == 0 || method.ParameterLocals.Contains(source)) return [];
            foreach (var x in sourceDefs) pending.Enqueue(x);
        }
        return constants;
    }

    // the condition on the one edge every path to the block takes: up a chain of single-predecessor blocks to a conditional jump
    private static (LocalVariable? Condition, bool Polarity)? Guard(ISILControlFlowGraph graph, Block block)
    {
        var current = block;
        for (var depth = 0; depth < 6; depth++)
        {
            if (current.Predecessors.Count != 1) return null;
            var predecessor = current.Predecessors[0];
            if (predecessor.Instructions.Count == 0) return null;
            var last = predecessor.Instructions[^1];
            if (last is { OpCode: OpCode.ConditionalJump, Operands: [var target, LocalVariable condition] })
            {
                var taken = target switch { Block b => b, Instruction i => graph.FindBlockByInstruction(i), _ => null };
                if (taken == null || predecessor.Successors.Count != 2 || predecessor.Successors.Distinct().Count() != 2) return null;
                return (condition, ReferenceEquals(taken, current));
            }
            if (predecessor.Successors.Count != 1) return null;
            current = predecessor;
        }
        return null;
    }

    // ---- the proof: every root value (its low bits) through the index and condition DAGs ------------------------------------

    private static readonly OpCode[] Pure =
    [
        OpCode.Move, OpCode.Add, OpCode.Subtract, OpCode.Multiply, OpCode.And, OpCode.Or, OpCode.Xor, OpCode.ShiftLeft, OpCode.ShiftRight,
        OpCode.ShiftRightUnsigned, OpCode.Not, OpCode.NumericConvert, OpCode.CheckEqual, OpCode.CheckNotEqual, OpCode.CheckLess,
        OpCode.CheckGreater, OpCode.CheckLessOrEqual, OpCode.CheckGreaterOrEqual,
    ];

    private static HashSet<long>? IndexValues(LocalVariable index, LocalVariable condition, bool polarity,
        Dictionary<LocalVariable, Instruction?> definitions, MethodAnalysisContext method,
        System.Func<LocalVariable, IEnumerable<LocalVariable>, HashSet<long>?>? rootValues = null)
    {
        // the leaves: locals that are not pure single definitions; exactly one (the root)
        var leaves = new HashSet<LocalVariable>();
        var visited = new HashSet<LocalVariable>();
        bool Walk(IOperand operand, int depth)
        {
            if (depth > 40) return false;
            switch (operand)
            {
                case Immediate: return true;
                case TypeAnalysisContext: return true;
                case LocalVariable local:
                    if (!visited.Add(local)) return true;
                    if (definitions.GetValueOrDefault(local) is { } d && Pure.Contains(d.OpCode)
                        && d.Operands.Skip(1).All(o => o is Immediate or LocalVariable or TypeAnalysisContext))
                        return d.Operands.Skip(1).All(o => Walk(o, depth + 1));
                    leaves.Add(local);
                    return true;
                default: return false;
            }
        }
        if (!Walk(index, 0) || !Walk(condition, 0) || leaves.Count > 1) return null;
        var root = leaves.SingleOrDefault();
        // a leaf must be a parameter or have a single definition: the same value at the guard and at the access
        // (gap-typetail-b) the chain fallback: the root's definitions checked against the chain; constants enumerated directly
        if (root != null && rootValues != null)
        {
            if (rootValues(root, visited) is not { } constants) return null;
            if (constants.Count > 0)
            {
                if (constants.Count > 4096) return null;
                var picked = new HashSet<long>();
                foreach (var r in constants)
                {
                    var cache = new Dictionary<LocalVariable, long> { [root] = Wrap(r, root.Type) };
                    var c = Evaluate(condition, cache, definitions);
                    if (c == null) return null;
                    if ((c.Value != 0) != polarity) continue;
                    var i = Evaluate(index, cache, definitions);
                    if (i == null) return null;
                    picked.Add(i.Value);
                }
                return picked;
            }
        }
        if (root != null && rootValues == null && !method.ParameterLocals.Contains(root) && definitions.GetValueOrDefault(root) == null) return null;
        var lowPreserving = new Dictionary<LocalVariable, bool>();
        var determined = new Dictionary<LocalVariable, int>();
        int RootBits() => root?.Type is { } t && Width(t) is var w and > 0 && w <= 64 ? w : 64;
        // low k bits of the value depend only on the root's low k bits (for every k)
        bool LowPreserving(IOperand operand)
        {
            if (operand is Immediate or TypeAnalysisContext) return true;
            if (operand is not LocalVariable local) return false;
            if (ReferenceEquals(local, root)) return true;
            if (lowPreserving.TryGetValue(local, out var known)) return known;
            lowPreserving[local] = false;
            var d = definitions[local]!;
            var result = d.OpCode is OpCode.Move or OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.And or OpCode.Or
                    or OpCode.Xor or OpCode.NumericConvert
                || d.OpCode == OpCode.ShiftLeft && d.Operands[2] is Immediate;
            result = result && d.Operands.Skip(1).All(LowPreserving);
            return lowPreserving[local] = result;
        }
        // the number of the root's low bits that fully determine the value
        int Determined(IOperand operand)
        {
            if (operand is Immediate or TypeAnalysisContext) return 0;
            var local = (LocalVariable)operand;
            if (ReferenceEquals(local, root)) return RootBits();
            if (determined.TryGetValue(local, out var known)) return known;
            determined[local] = 64;
            var d = definitions[local]!;
            var bits = d.Operands.Skip(1).Select(Determined).DefaultIfEmpty(0).Max();
            if (d is { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext target, _, var source] } && Width(target) is var tw and > 0
                && tw < 64 && LowPreserving(source))
                bits = Math.Min(bits, tw);
            if (d is { OpCode: OpCode.And, Operands: [_, var x, Immediate { Value: var mask }] } && mask > 0 && (mask & (mask + 1)) == 0
                && LowPreserving(x))
                bits = Math.Min(bits, 64 - (int)ulong.LeadingZeroCount((ulong)mask));
            if (local.Type != null && Width(local.Type) is var lw and > 0 and < 64 && d.Operands.Skip(1).All(LowPreserving)
                && d.OpCode is OpCode.Move or OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.And or OpCode.Or or OpCode.Xor
                    or OpCode.ShiftLeft or OpCode.NumericConvert)
                bits = Math.Min(bits, lw);
            return determined[local] = bits;
        }
        var needed = Math.Max(Determined(index), Determined(condition));
        if (root != null && needed > MaxBits) return Pieces(root, index, condition, polarity, definitions);
        var values = new HashSet<long>();
        var domain = root == null ? 1 : 1L << needed;
        for (long r = 0; r < domain; r++)
        {
            var cache = new Dictionary<LocalVariable, long>();
            if (root != null) cache[root] = Wrap(r, root.Type);
            var c = Evaluate(condition, cache, definitions);
            if (c == null) return null;
            if ((c.Value != 0) != polarity) continue;
            var i = Evaluate(index, cache, definitions);
            if (i == null) return null;
            values.Add(i.Value);
        }
        return values;
    }

    // (BDSP fork) a wide root (an Int32 enum: sub w8, w0, #1; cmp w8, #0x19; b.hs) where every value on the way is root + b
    // (constant adds, conversions) and the condition combines comparisons of those with constants: the condition is constant
    // between breakpoints (each compared constant - b, + 1, and each type boundary a conversion of root + b crosses), so it is
    // evaluated on every piece (both ends must agree) and the index enumerated on the pieces that pass (at most 4096 values)
    private static HashSet<long>? Pieces(LocalVariable root, LocalVariable index, LocalVariable condition, bool polarity,
        Dictionary<LocalVariable, Instruction?> definitions)
    {
        if (root.Type is not { } rootType || Width(rootType) is not (8 or 16 or 32 or 64) || Width(rootType) == 64 && Unsigned(rootType)) return null;
        long rootMin, rootMax;
        var w = Width(rootType);
        if (Unsigned(rootType)) { rootMin = 0; rootMax = (1L << w) - 1; }
        else { rootMin = w == 64 ? long.MinValue : -(1L << (w - 1)); rootMax = w == 64 ? long.MaxValue : (1L << (w - 1)) - 1; }
        var breaks = new HashSet<long> { rootMin };
        void Break(System.Numerics.BigInteger at) { if (at > rootMin && at <= rootMax) breaks.Add((long)at); }
        void Bounds(TypeAnalysisContext? type, long b)
        {
            if (type == null || Width(type) is not (8 or 16 or 32 or 64) is var bad && bad) return;
            Widths(Width(type), b);
        }
        // both readings' wrap points of a value root + b seen at a width: 0, 2^(w-1) and 2^w (and -2^(w-1))
        void Widths(int tw, long b)
        {
            var half = System.Numerics.BigInteger.One << (tw - 1);
            foreach (var at in new[] { System.Numerics.BigInteger.Zero, half, -half, half * 2 }) Break(at - b);
        }
        var offsets = new Dictionary<LocalVariable, long>();
        // root + b for an affine node, null otherwise
        long? Offset(IOperand operand, int depth)
        {
            if (depth > 40 || operand is not LocalVariable local) return null;
            if (ReferenceEquals(local, root)) return 0;
            if (offsets.TryGetValue(local, out var known)) return known;
            if (definitions.GetValueOrDefault(local) is not { } d) return null;
            long? result = d switch
            {
                { OpCode: OpCode.Move, Operands: [_, LocalVariable s] } => Offset(s, depth + 1),
                { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext t, TypeAnalysisContext f, LocalVariable s] }
                    when Offset(s, depth + 1) is { } o => Mark(o, f, t),
                { OpCode: OpCode.Add, Operands: [_, LocalVariable s, Immediate k] } when Offset(s, depth + 1) is { } o => o + k.Value,
                { OpCode: OpCode.Add, Operands: [_, Immediate k, LocalVariable s] } when Offset(s, depth + 1) is { } o => o + k.Value,
                { OpCode: OpCode.Subtract, Operands: [_, LocalVariable s, Immediate k] } when Offset(s, depth + 1) is { } o => o - k.Value,
                _ => null,
            };
            if (result is { } r) { Bounds(local.Type, r); offsets[local] = r; }
            return result;
            long Mark(long o, TypeAnalysisContext from, TypeAnalysisContext to) { Bounds(from, o); Bounds(to, o); return o; }
        }
        // a predicate: comparisons of affine nodes with constants, and boolean combinations of predicates
        var predicates = new HashSet<LocalVariable>();
        bool Predicate(IOperand operand, int depth)
        {
            if (depth > 40) return false;
            if (operand is Immediate { Value: 0 or 1 }) return true;
            if (operand is not LocalVariable local || definitions.GetValueOrDefault(local) is not { } d) return false;
            if (predicates.Contains(local)) return true;
            bool ok;
            if (d.OpCode is OpCode.CheckEqual or OpCode.CheckNotEqual or OpCode.CheckLess or OpCode.CheckGreater or OpCode.CheckLessOrEqual
                or OpCode.CheckGreaterOrEqual && d.Operands is [_, var a, var b])
            {
                if (a is LocalVariable la && b is Immediate k && Offset(a, 0) is { } o)
                { Break((System.Numerics.BigInteger)k.Value - o); Break((System.Numerics.BigInteger)k.Value - o + 1); Widths(32, o); Widths(64, o); ok = true; }
                else if (b is LocalVariable && a is Immediate k2 && Offset(b, 0) is { } o2)
                { Break((System.Numerics.BigInteger)k2.Value - o2); Break((System.Numerics.BigInteger)k2.Value - o2 + 1); Widths(32, o2); Widths(64, o2); ok = true; }
                else ok = d.OpCode is OpCode.CheckEqual or OpCode.CheckNotEqual && Predicate(a, depth + 1) && Predicate(b, depth + 1);
            }
            else if (d.OpCode is OpCode.Not or OpCode.Move) ok = Predicate(d.Operands[1], depth + 1);
            else if (d.OpCode is OpCode.And or OpCode.Or or OpCode.Xor) ok = Predicate(d.Operands[1], depth + 1) && Predicate(d.Operands[2], depth + 1);
            else ok = false;
            if (ok) predicates.Add(local);
            return ok;
        }
        if (Offset(index, 0) == null || !Predicate(condition, 0)) return null;
        var sorted = breaks.OrderBy(x => x).ToList();
        var values = new HashSet<long>();
        long? Run(long r, LocalVariable what)
        {
            var cache = new Dictionary<LocalVariable, long> { [root] = r };
            return Evaluate(what, cache, definitions);
        }
        for (var n = 0; n < sorted.Count; n++)
        {
            var start = sorted[n];
            var end = n + 1 < sorted.Count ? sorted[n + 1] - 1 : rootMax;
            if (Run(start, condition) is not { } c1 || Run(end, condition) is not { } c2 || c1 != c2) return null;
            if ((c1 != 0) != polarity) continue;
            if ((System.Numerics.BigInteger)end - start >= 4096) return null;
            for (var r = start; ; r++)
            {
                if (Run(r, condition) is not { } c || (c != 0) != polarity) return null;
                if (Run(r, index) is not { } i) return null;
                values.Add(i);
                if (r == end) break;
            }
        }
        return values;
    }

    private static int Width(TypeAnalysisContext type)
    {
        var t = type.IsEnumType ? type.EnumUnderlyingType ?? type : type;
        return t.FullName switch
        {
            "System.Boolean" or "System.Byte" or "System.SByte" => 8,
            "System.Int16" or "System.UInt16" or "System.Char" => 16,
            "System.Int32" or "System.UInt32" => 32,
            "System.Int64" or "System.UInt64" => 64,
            _ => 0,
        };
    }

    private static bool Unsigned(TypeAnalysisContext type)
    {
        var t = type.IsEnumType ? type.EnumUnderlyingType ?? type : type;
        return t.FullName is "System.Boolean" or "System.Byte" or "System.UInt16" or "System.Char" or "System.UInt32" or "System.UInt64";
    }

    private static long Wrap(long value, TypeAnalysisContext? type)
    {
        if (type == null) return value;
        return Width(type) switch
        {
            8 => Unsigned(type) ? (byte)value : (sbyte)value,
            16 => Unsigned(type) ? (ushort)value : (short)value,
            32 => Unsigned(type) ? (uint)value : (int)value,
            _ => value,
        };
    }

    // the value IL computes; null where the interpretations (signed / unsigned, 32 / 64-bit) of a comparison or a shift disagree
    private static long? Evaluate(IOperand operand, Dictionary<LocalVariable, long> cache, Dictionary<LocalVariable, Instruction?> definitions)
    {
        if (operand is Immediate immediate) return immediate.Value;
        if (operand is not LocalVariable local) return null;
        if (cache.TryGetValue(local, out var known)) return known;
        var d = definitions.GetValueOrDefault(local);
        if (d == null) return null;
        long? Arg(int k) => Evaluate(d.Operands[k], cache, definitions);
        long? result;
        switch (d.OpCode)
        {
            case OpCode.Move: result = Arg(1); break;
            case OpCode.Not:
            {
                var logical = local.Type?.FullName == "System.Boolean" || d.Operands[1] is LocalVariable { Type.FullName: "System.Boolean" };
                var bitwise = local.Type is { } nt && Width(nt) > 8;
                result = Arg(1) is { } nv && logical != bitwise ? (logical ? (nv == 0 ? 1 : 0) : ~nv) : null;
                break;
            }
            case OpCode.NumericConvert:
                result = d.Operands is [_, TypeAnalysisContext target, TypeAnalysisContext source, var x] && Evaluate(x, cache, definitions) is { } cv
                    && Width(target) > 0 && Width(source) > 0 ? Wrap(Wrap(cv, source), target) : null;
                break;
            case OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.And or OpCode.Or or OpCode.Xor or OpCode.ShiftLeft:
            {
                if (Arg(1) is not { } a || Arg(2) is not { } b) return null;
                result = d.OpCode switch
                {
                    OpCode.Add => unchecked(a + b), OpCode.Subtract => unchecked(a - b), OpCode.Multiply => unchecked(a * b),
                    OpCode.And => a & b, OpCode.Or => a | b, OpCode.Xor => a ^ b,
                    _ => b is >= 0 and < 64 ? a << (int)b : null,
                };
                break;
            }
            case OpCode.ShiftRight or OpCode.ShiftRightUnsigned:
            {
                // (gap-memory r23) a 32-bit shift by a register (lsr w10, w10, w9: the count taken mod 32, as the native code and
                // IL's 32-bit shr do - PoffinData.GetPoffineType's `0b11011 >> (MstID - 25)` case-set bit test, any count)
                if (d.Operands[1] is LocalVariable { Type: { } shiftedType } && Width(shiftedType) == 32 && d.Operands[2] is LocalVariable
                    && Arg(1) is { } a32 && Arg(2) is { } b32)
                {
                    var count32 = (int)(b32 & 31);
                    result = d.OpCode == OpCode.ShiftRight ? (int)a32 >> count32 : (long)((uint)a32 >> count32);
                    break;
                }
                if (Arg(1) is not { } a || Arg(2) is not { } b || b is < 0 or >= 32) return null;
                // only where the 32- and 64-bit views agree
                long r64 = d.OpCode == OpCode.ShiftRight ? a >> (int)b : (long)((ulong)a >> (int)b);
                long r32 = d.OpCode == OpCode.ShiftRight ? (int)a >> (int)b : (uint)a >> (int)b;
                if (a != (int)a && a != (uint)a || r64 != r32) return null;
                result = r64;
                break;
            }
            case OpCode.CheckEqual or OpCode.CheckNotEqual or OpCode.CheckLess or OpCode.CheckGreater or OpCode.CheckLessOrEqual
                or OpCode.CheckGreaterOrEqual:
            {
                if (Arg(1) is not { } a || Arg(2) is not { } b) return null;
                bool Compare(long x, long y, bool unsigned) => d.OpCode switch
                {
                    OpCode.CheckEqual => x == y, OpCode.CheckNotEqual => x != y,
                    OpCode.CheckLess => unsigned ? (ulong)x < (ulong)y : x < y,
                    OpCode.CheckGreater => unsigned ? (ulong)x > (ulong)y : x > y,
                    OpCode.CheckLessOrEqual => unsigned ? (ulong)x <= (ulong)y : x <= y,
                    _ => unsigned ? (ulong)x >= (ulong)y : x >= y,
                };
                // typed operands: what IL does (clt / clt.un per the instruction, at the operands' width); otherwise every
                // reading of the operands must give the same answer, or no proof
                var widths = d.Operands.Skip(1).Select(o => o switch { Immediate => 0, LocalVariable { Type: { } t } => Width(t), _ => -1 }).ToList();
                if (widths.All(x => x >= 0) && widths.Max() is 32 or 64 or 16 or 8)
                {
                    var narrow = widths.Max() <= 32;
                    result = (narrow ? (d.UnsignedComparison ? Compare((uint)a, (uint)b, true) : Compare((int)a, (int)b, false))
                        : Compare(a, b, d.UnsignedComparison)) ? 1 : 0;
                    break;
                }
                var readings = new[]
                {
                    Compare(a, b, false), Compare(a, b, true),
                    Compare((int)a, (int)b, false), Compare((uint)a, (uint)b, true),
                };
                if (readings.Distinct().Count() != 1) return null;
                result = readings[0] ? 1 : 0;
                break;
            }
            default: return null;
        }
        if (result is not { } value) return null;
        value = Wrap(value, local.Type);
        cache[local] = value;
        return value;
    }
}
