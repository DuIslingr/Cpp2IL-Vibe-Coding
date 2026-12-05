using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) clang reuses a register across a null test: x21 = GetMemberPointer(0); if (x21 == 0) goto merge; ...
// num = GetLevel() -> x21; merge: phi(x21 ...). On the edge taken because x == 0, the phi input that IS x (or an SSA
// copy of it) is the constant 0 - substituting it keeps a pointer's type out of an integer web (`num` typed
// PokemonParam, "stores I4 into a O local"). Runs in SSA form, before typing. Only a 64-bit (or width-unknown)
// compare proves the whole register zero; the zero edge may pass through one forwarding block.
public static class NullEdgePhiConstant
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var defs = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .Where(g => g.Count() == 1).ToDictionary(g => g.Key, g => g.Single());
        IOperand Root(IOperand operand)
        {
            for (var depth = 0; depth < 8 && operand is LocalVariable local && defs.TryGetValue(local, out var d)
                 && d is { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0, Operands: [_, LocalVariable copied] }; depth++)
                operand = copied;
            return operand;
        }
        var binary = method.AppContext.Binary;
        bool Narrow(IOperand operand, int depth)
        {
            if (operand is Immediate { Value: not 0 }) return true;
            if (depth > 6 || operand is not LocalVariable local || !defs.TryGetValue(local, out var d)) return false;
            if (d.NativeReadSize is >= 1 and <= 4 || d.NativeArithmeticSize == 4) return true;
            if (d is not { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, LocalVariable copied] }) return false;
            if (d.NativeAddress > 0)
            {
                try
                {
                    var bytes = binary.GetRawBinaryContent().Slice(checked((int)binary.MapVirtualAddressToRaw(d.NativeAddress)), 4);
                    var word = (uint)(bytes[0] | bytes[1] << 8 | bytes[2] << 16 | bytes[3] << 24);
                    // MOV Wd, Wm = ORR (shifted register), sf = 0: bits 31..21 = 0b0_01_01010_00_0, Rn = WZR
                    if ((word & 0xFFE0FFE0) == 0x2A0003E0) return true;
                }
                catch (System.Exception) { }
            }
            return Narrow(copied, depth + 1);
        }
        // (gap-eh verify r3) the merged value is what a method returning a bool / integer / enum returns: an integer, never
        // the pointer (IsSwapWaitPokemon: `cbz x0, ret` with x0 = GetSelectedPokeParam() returns false)
        var scalarReturn = method.ReturnType is { } returnType && (returnType.IsEnumType || returnType.FullName is "System.Boolean"
            or "System.SByte" or "System.Byte" or "System.Int16" or "System.UInt16" or "System.Char" or "System.Int32" or "System.UInt32"
            or "System.Int64" or "System.UInt64");
        // (gap-memory r22) also through further phis (BTL_CLIENT.main_Normal: `cbz x0, L` on the _m_viewCore just loaded into x0; L
        // merges it with the other arms' w0 = 0 and that phi feeds the method's return phi: the null view is `return false`)
        bool ReturnedAsScalar(Instruction phi)
        {
            if (!scalarReturn || phi.Destination is not LocalVariable merged) return false;
            var reaching = new HashSet<LocalVariable> { merged };
            for (var depth = 0; depth < 4; depth++)
            {
                if (graph.Instructions.Any(i => i is { OpCode: OpCode.Return, Operands: [LocalVariable returned] } && reaching.Contains(returned))) return true;
                var grew = false;
                foreach (var next in graph.Instructions.Where(i => i.OpCode == OpCode.Phi && i.Destination is LocalVariable
                             && i.Operands.Skip(1).Any(o => o is LocalVariable l && reaching.Contains(l))))
                    grew |= reaching.Add((LocalVariable)next.Destination!);
                if (!grew) return false;
            }
            return false;
        }
        var wordReturn = scalarReturn || method.ReturnType is PointerTypeAnalysisContext || method.ReturnType?.FullName is "System.IntPtr" or "System.UIntPtr";
        bool ReturnedValue(Instruction phi) => phi.Destination is LocalVariable merged && method.ReturnType is { IsValueType: false }
            && graph.Instructions.Any(i => i is { OpCode: OpCode.Return, Operands: [LocalVariable returned] } && ReferenceEquals(returned, merged));
        var count = 0;
        DominatorInfo? dominance = null;
        foreach (var guard in graph.Blocks.ToList())
        {
            if (guard.Successors.Count != 2 || guard.Successors.Distinct().Count() != 2
                || guard.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump, Operands: [Block target, LocalVariable condition] }
                || !guard.Successors.Contains(target)) continue;
            // the flag: (not)* CheckEqual/CheckNotEqual(x, 0)
            var inverted = false; IOperand flag = condition; Instruction? test = null;
            for (var depth = 0; depth < 6 && flag is LocalVariable f && defs.TryGetValue(f, out var d); depth++)
            {
                if (d is { OpCode: OpCode.Not, Operands: [_, LocalVariable inner] }) { inverted = !inverted; flag = inner; continue; }
                if (d is { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, LocalVariable copy] }) { flag = copy; continue; }
                test = d; break;
            }
            if (test is not { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var a, var b] }
                || test.NativeComparisonSize is not (0 or 8)) continue;
            var tested = a is Immediate { Value: 0 } ? b : b is Immediate { Value: 0 } ? a : null;
            if (tested is not LocalVariable) continue;
            var zeroOnTarget = (test.OpCode == OpCode.CheckEqual) != inverted;
            var zero = zeroOnTarget ? target : guard.Successors.Single(s => !ReferenceEquals(s, target));
            // the phi block: the zero successor itself, or through one forwarding block only the guard reaches
            Block edgeFrom = guard, phiBlock = zero;
            if (!zero.Instructions.Any(i => i.OpCode == OpCode.Phi)
                && zero.Predecessors.Count == 1 && zero.Successors.Count == 1
                && zero.Instructions.All(i => i.OpCode is OpCode.Nop or OpCode.Jump))
            { edgeFrom = zero; phiBlock = zero.Successors[0]; }
            var root = Root(tested);
            // (gap-rejects r11) and every phi edge from a block only the zero edge reaches (the zero successor dominates it): the
            // tested SSA value is 0 there too, however far (ZukanMovingEqualizer.UpdateLevels: cbz x1, L; L: fmov s8, wzr; then
            // the loop header's counter phi takes x20 = x1 - the null audioInstance's register as i = 0)
            var edges = new List<(Block Phi, Block From)>();
            if (phiBlock.Predecessors.Count(p => ReferenceEquals(p, edgeFrom)) == 1) edges.Add((phiBlock, edgeFrom));
            if (zero.Predecessors.Count == 1 && ReferenceEquals(zero.Predecessors[0], guard))
            {
                dominance ??= new DominatorInfo(graph);
                foreach (var block in graph.Blocks)
                {
                    if (!block.Instructions.Any(i => i.OpCode == OpCode.Phi)) continue;
                    foreach (var from in block.Predecessors.Distinct())
                        if (!(ReferenceEquals(block, phiBlock) && ReferenceEquals(from, edgeFrom)) && block.Predecessors.Count(p => ReferenceEquals(p, from)) == 1
                            && dominance.Dominates(zero, from))
                            edges.Add((block, from));
                }
            }
            // (gap-verify r8) the tested value returned in a block only the zero edge reaches, from a method returning a pointer /
            // native word / integer: `return x == null ? null : x.P()` with the null x itself left in X0 (BTL_CLIENT.GetRecordData:
            // `ldr x0, [x0, #0x40]; cbz x0, ret` - m_recData typed the void* return and its load "stores O into a I local")
            if (wordReturn && zero.Predecessors.Count == 1 && ReferenceEquals(zero.Predecessors[0], guard))
            {
                dominance ??= new DominatorInfo(graph);
                foreach (var block in graph.Blocks)
                {
                    if (!dominance.Dominates(zero, block)) continue;
                    foreach (var ret in block.Instructions)
                        if (ret is { OpCode: OpCode.Return, Operands: [LocalVariable returned] } && ReferenceEquals(Root(returned), root))
                        { ret.SetOperand(0, new Immediate(0)); count++; }
                }
            }
            foreach (var (phiTarget, from) in edges)
            {
                var slot = 1 + phiTarget.Predecessors.IndexOf(from);
                foreach (var phi in phiTarget.Instructions.Where(i => i.OpCode == OpCode.Phi))
                {
                    if (slot >= phi.Operands.Count || phi.Operands[slot] is not LocalVariable input) continue;
                    if (!ReferenceEquals(Root(input), root)) continue;
                    // only where the register was reused for an INTEGER: another input is provably narrow (a 32-bit register
                    // copy, a load of at most 4 bytes, 32-bit arithmetic, a non-zero constant). A phi of the same object on
                    // every edge (null bypass + cast success) is a cast kernel's shape and stays as it is.
                    // (gap-classmeta r6) or the merged value is returned and no other edge carries the tested object (not a cast
                    // kernel's shape): AkBank.get_valueGuid `if (data == null) return null; ... return guid.ToByteArray()` - the
                    // null-tested field read (an AK.Wwise.Bank) is the method's null result there, and as a phi input it typed
                    // the field read byte[] (its virtual call then read Il2CppClass<byte[]> vtable slots)
                    if (!phi.Operands.Skip(1).Where((_, n) => n + 1 != slot).Any(o => Narrow(o, 0)) && !ReturnedAsScalar(phi)
                        && !(ReturnedValue(phi) && phi.Operands.Skip(1).Where((_, n) => n + 1 != slot).All(o => !ReferenceEquals(Root(o), root)))) continue;
                    phi.SetOperand(slot, new Immediate(0));
                    count++;
                }
            }
        }
        return count;
    }

    // (gap-rejects r10/r11) the same register reuse straight into a call: `cbz x1, L; ... L: SetActive(img, x1)` -
    // CapsuleItemButton.SetInfo passes the null-tested pokeParam's register as SetActive's bool (false). In a block only the
    // zero edge reaches (dominated by it), the tested register is 0: an argument of an integer / bool / enum parameter that is
    // the tested value (or an SSA copy of it) and holds a reference there is the constant 0. Runs in SSA form after typing and
    // call resolution. Only a 64-bit (or width-unknown) compare, or a parameter of at most 4 bytes for a 32-bit one.
    public static int RunCallArguments(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var defs = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .Where(g => g.Count() == 1).ToDictionary(g => g.Key, g => g.Single());
        IOperand Root(IOperand operand)
        {
            for (var depth = 0; depth < 8 && operand is LocalVariable local && defs.TryGetValue(local, out var d)
                 && d is { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0, NativeBitCast: 0, Operands: [_, LocalVariable copied] }; depth++)
                operand = copied;
            return operand;
        }
        DominatorInfo? dominance = null;
        var homes = new Dictionary<Instruction, Block>();
        foreach (var block in graph.Blocks)
        foreach (var instruction in block.Instructions)
            homes.TryAdd(instruction, block);
        var count = 0;
        foreach (var guard in graph.Blocks)
        {
            if (guard.Successors.Count != 2 || guard.Successors.Distinct().Count() != 2
                || guard.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump, Operands: [Block target, LocalVariable condition] }
                || !guard.Successors.Contains(target)) continue;
            var inverted = false; IOperand flag = condition; Instruction? test = null;
            for (var depth = 0; depth < 6 && flag is LocalVariable f && defs.TryGetValue(f, out var d); depth++)
            {
                if (d is { OpCode: OpCode.Not, Operands: [_, LocalVariable inner] }) { inverted = !inverted; flag = inner; continue; }
                if (d is { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, LocalVariable copy] }) { flag = copy; continue; }
                test = d; break;
            }
            if (test is not { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var a, var b] }) continue;
            var tested = a is Immediate { Value: 0 } ? b : b is Immediate { Value: 0 } ? a : null;
            if (tested is not LocalVariable) continue;
            var narrowTest = test.NativeComparisonSize == 4;
            if (!narrowTest && test.NativeComparisonSize is not (0 or 8)) continue;
            var zero = (test.OpCode == OpCode.CheckEqual) != inverted ? target : guard.Successors.Single(s => !ReferenceEquals(s, target));
            if (zero.Predecessors.Count != 1 || !ReferenceEquals(zero.Predecessors[0], guard)) continue;
            var root = Root(tested);
            dominance ??= new DominatorInfo(graph);
            foreach (var call in graph.Instructions)
            {
                if (call is not { OpCode: OpCode.Call or OpCode.CallVoid } || call.Operands.Count == 0 || call.Operands[0] is not MethodAnalysisContext callee
                    || !homes.TryGetValue(call, out var home) || !dominance.Dominates(zero, home)) continue;
                var first = (call.OpCode == OpCode.Call ? 2 : 1) + (callee.IsStatic ? 0 : 1);
                for (var p = 0; p < callee.Parameters.Count && first + p < call.Operands.Count; p++)
                {
                    if (call.Operands[first + p] is not LocalVariable { Type: { IsValueType: false } } argument
                        || !ReferenceEquals(Root(argument), root)) continue;
                    var type = callee.Parameters[p].ParameterType;
                    var scalar = type.IsEnumType ? type.EnumUnderlyingType : type;
                    if (scalar?.FullName is not ("System.Boolean" or "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16"
                            or "System.Char" or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64")
                        || narrowTest && scalar.FullName is "System.Int64" or "System.UInt64") continue;
                    call.SetOperand(first + p, new Immediate(0));
                    count++;
                }
            }
        }
        return count;
    }
}
