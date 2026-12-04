using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) A struct field copied into a stack slot in 8/16-byte pieces (`ldr x8, [x19, #0x280]; ... stp x8, x9, [sp, #0x30]`
// for EvDataManager.BoardReq's OpenTalk(_msgOpenParam) copy) was seen as its first field only: the slot named after the copy took
// the 8-byte load of the field's first member. When, in one block and without a call between, loads from one base register at
// [base + c + k] are stored to [slot + k] for every k of a contiguous run of at least 16 bytes, and the slot's address is handed
// to a call, the slot is the whole value at [base + c]: one full-width read is added after the pieces (MetadataResolver binds it
// to the field of exactly that size, or leaves it an unmanaged read - refused - when there is none).
public static class HeapFieldStackCopy
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var passed = new HashSet<string>(graph.Instructions.Where(i => i is { OpCode: OpCode.Move, Operands: [Register, AddressOf { Target: Register s }] } && s.Name.StartsWith("stack_", StringComparison.Ordinal))
            .Select(i => ((Register)((AddressOf)i.Operands[1]).Target).Name));
        var count = 0;
        foreach (var block in graph.Blocks)
        {
            var loads = new Dictionary<string, (string Base, long Offset, int Width, int Load)>();
            var pieces = new List<(int Slot, string Base, long Offset, int Width, int Index, int Load)>();
            var baseWrites = new Dictionary<string, int>();   // register -> last index written
            for (var index = 0; index < block.Instructions.Count; index++)
            {
                var i = block.Instructions[index];
                if (i.IsCall) { loads.Clear(); Flush(); continue; }
                if (i is { OpCode: OpCode.Move, Operands: [Register to, MemoryOperand { Base: Register b, Index: null } m] } && i.NativeReadSize is 8 or 16 or 4
                    && !b.Name.StartsWith("stack_", StringComparison.Ordinal))
                {
                    loads[to.Name] = (b.Name, m.Addend, i.NativeReadSize, index);
                    baseWrites[to.Name] = index;
                    continue;
                }
                if (i is { OpCode: OpCode.Move, Operands: [Register slot, Register value] } && Offset(slot, out var at) && loads.TryGetValue(value.Name, out var load)
                    && i.NativeWriteSize == load.Width)
                {
                    pieces.Add((at, load.Base, load.Offset, load.Width, index, load.Load));
                    continue;
                }
                if (i.Destination is Register { Name: var written }) { loads.Remove(written); baseWrites[written] = index; }
            }
            Flush();
            void Flush()
            {
                foreach (var group in pieces.GroupBy(p => (p.Base, Delta: p.Offset - p.Slot)))
                {
                    var start = group.Min(p => p.Slot);
                    var covered = new HashSet<int>();
                    foreach (var p in group) for (var k = 0; k < p.Width; k++) covered.Add(p.Slot - start + k);
                    var n = 0; while (covered.Contains(n)) n++;
                    var slotName = start < 0 ? "stack_-" + (-start).ToString("X") : "stack_" + start.ToString("X");
                    if (n < 16) continue;
                    var last = group.Max(p => p.Index);
                    var firstLoad = group.Min(p => p.Load);
                    // the base register holds the same object from the loads to the insertion point
                    var lastLoad = group.Max(p => p.Load);
                    var insertAt = last + 1;
                    if (block.Instructions.Skip(firstLoad).Take(last - firstLoad + 1).Any(x => x.Destination is Register { Name: var d } && d == group.Key.Base))
                    {
                        // (gap-eh verify r3) the base register reused for an argument after the last load (mov x3, x8 before the
                        // call): the whole read goes right after the last load, while the base still holds it
                        if (block.Instructions.Skip(firstLoad).Take(lastLoad - firstLoad + 1).Any(x => x.Destination is Register { Name: var d2 } && d2 == group.Key.Base)) continue;
                        insertAt = lastLoad + 1;
                    }
                    var offset = start + group.Key.Delta;
                    // only `this`'s own struct field of exactly that size (its type is known before typing; anything else could
                    // leave a read nothing resolves, with the pieces gone)
                    // (BDSP fork) or exactly one ldp + one stp of 16 bytes through another pointer (a walk over a struct array:
                    // ldp x8, x9, [x22, #-0x8]; stp x8, x9, [sp]; Update(&slot)): the whole 16-byte value - left an unmanaged read,
                    // refused, unless the pointer's element resolves it; never the first 8 bytes alone, the rest dead to SSA
                    // (BDSP fork) or a whole `ref T` parameter's referent copied out in pieces (*resultRT into a spill slot:
                    // ldr x8, [x20]; ldp x8, x9, [x20, #0x8]; ldp x10, x11, [x20, #0x18] -> str ...): exactly sizeof(T) from 0
                    var refCopy = offset == 0 && RefParameterReferent(method, EntryRegister(block, firstLoad, group.Key.Base)) is { } referent
                        && TypeSizes.UnboxedSize(referent, 8) == n;
                    var pairCopy = refCopy || n == 16 && group.Count() == 2 && group.Select(p => block.Instructions[p.Load].NativeAddress).Distinct().Count() == 1
                        && group.Select(p => block.Instructions[p.Index].NativeAddress).Distinct().Count() == 1
                        && block.Instructions[group.First().Load].NativeAddress != 0 && EntryRegister(block, firstLoad, group.Key.Base) != "X0"
                        // (gap-memory r18) the same walk over a struct array with a wider element, copied in more pieces (ldp x8, x9,
                        // [x21]; ldr x10, [x21, #0x10]; stp/str into the receiver slot of SerializedMethod.Invoke: 24 bytes): every
                        // piece inside the contiguous run, one 8-byte-aligned whole; resolved only when the pointer's element is
                        // exactly that wide, else the read stays unmanaged (refused). Without it SSA dropped the later pieces as dead.
                        // The base must be a walking pointer: somewhere it steps by exactly the copied size (`add x21, x21, #0x18`),
                        // never an object's field (UILevelUp.OnUpdate copies panel+0x70 out the same way: no stride, left alone).
                        || n > 16 && n <= 64 && n % 8 == 0 && group.All(p => p.Slot - start + p.Width <= n)
                        && group.All(p => block.Instructions[p.Load].NativeAddress != 0)
                        && EntryRegister(block, firstLoad, group.Key.Base) != "X0"
                        && graph.Instructions.Any(x => x is { OpCode: OpCode.Add, Operands: [Register { Name: var stepped }, Register { Name: var from }, Immediate { Value: var by }] }
                            && stepped == group.Key.Base && from == group.Key.Base && by == n);
                    // (gap-eh verify r3) or the whole value of a > 16-byte struct parameter: its register is the address of the
                    // caller's copy (AAPCS64 B.4), every byte of it copied into a slot a call receives (FieldEncount forwarding its
                    // ENC_FLD_SPA) - IndirectStructParameterRead makes the full-width read the parameter itself
                    var parameterCopy = offset == 0 && EntryRegister(block, firstLoad, group.Key.Base) is { } entry
                        && method.Parameters.Select((parameter, p) => (parameter, p)).Any(q =>
                            method.ParameterOperands.Count > q.p + (method.IsStatic ? 0 : 1)
                            && method.ParameterOperands[q.p + (method.IsStatic ? 0 : 1)] is Register { Name: var name } && name == entry
                            && NativeIndirectValueArgumentRecovery.IsIndirectAggregate(q.parameter.ParameterType)
                            && TypeSizes.UnboxedSize(q.parameter.ParameterType, 8) == n);
                    if (!refCopy && !passed.Contains(slotName)) continue;
                    if (!pairCopy && !parameterCopy && (method.IsStatic || EntryRegister(block, firstLoad, group.Key.Base) != "X0" || method.DeclaringType is not { IsValueType: false } owner
                        || NestedFieldAccess.Find(owner, new LocalVariable("layout-proof", new Register(null, "X0"), owner), offset, n, method) is not { Parent: null } field
                        || !field.Field.FieldType.IsValueType || TypeSizes.UnboxedSize(field.Field.FieldType, 8) != n)) continue;
                    // the pieces are superseded by the whole value (no read of the slot's bytes between them): dropping them keeps
                    // the slot from being typed as its first member
                    var range = new Func<IOperand, bool>(o => o is Register r && Offset(r, out var ro) && ro >= start && ro < start + n);
                    var between = block.Instructions.Skip(firstLoad).Take(last - firstLoad + 1).ToList();
                    if (between.Any(x => !group.Any(p => ReferenceEquals(block.Instructions[p.Index], x)) && x.Operands.Skip(x.Destination != null ? 1 : 0).Any(range))) continue;
                    foreach (var p in group.Where(p => p.Slot - start < n))
                    {
                        var piece = block.Instructions[p.Index];
                        piece.OpCode = OpCode.Nop; piece.SetOperands(); piece.NativeWriteSize = 0;
                    }
                    block.Instructions.Insert(insertAt, new Instruction(-1, OpCode.Move, new Register(null, slotName),
                        new MemoryOperand(new Register(null, group.Key.Base), addend: offset)) { NativeReadSize = n });
                    count++;
                }
                pieces.Clear();
            }
        }
        count += ParameterHeapCopies(method);
        return count;
    }

    // (gap-memory r19, e2e boot: PlayerWork.set_transitionLocation) a by-value struct parameter over 16 bytes (its register is the
    // address of the caller's copy, AAPCS64 B.4) copied whole into heap memory in pieces (`ldp x10, x8, [x19, #8]; ldr x9, [x19];
    // str x9, [x0, #0x7d8]; str x10, [x0, #0x7e0]; str x8, [x0, #0x7e8]` - instance._transitionLocation = value): when, in one
    // block, loads of every byte [0, sizeof(T)) of the parameter's referent are stored at the same relative offsets through one
    // other register D, with no call, no other memory write and no write of D between the first piece and the last, the copy is
    // one full-width read of the parameter (IndirectStructParameterRead makes it the parameter) stored full-width at D + off
    // (MetadataResolver binds the field of exactly that size, or leaves an unmanaged store - refused).
    private static int ParameterHeapCopies(MethodAnalysisContext method)
    {
        var graph = method.ControlFlowGraph!;
        var count = 0;
        var serial = 0;
        foreach (var block in graph.Blocks)
        {
            var loads = new Dictionary<string, (string Base, long Offset, int Width, int Load)>();
            var pieces = new List<(string Dest, long At, string Base, long Offset, int Width, int Store, int Load)>();
            for (var index = 0; index < block.Instructions.Count; index++)
            {
                var i = block.Instructions[index];
                if (i.IsCall) { loads.Clear(); continue; }
                if (i is { OpCode: OpCode.Move, Operands: [Register to, MemoryOperand { Base: Register b, Index: null } m] } && i.NativeReadSize is 8 or 4
                    && !b.Name.StartsWith("stack_", StringComparison.Ordinal) && b.Name is not ("X31" or "SP" or "X29"))
                { loads[to.Name] = (b.Name, m.Addend, i.NativeReadSize, index); continue; }
                if (i is { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: Register d, Index: null } target, Register value] }
                    && !d.Name.StartsWith("stack_", StringComparison.Ordinal) && d.Name is not ("X31" or "SP" or "X29")
                    && loads.TryGetValue(value.Name, out var load) && i.NativeWriteSize == load.Width && d.Name != load.Base)
                { pieces.Add((d.Name, target.Addend, load.Base, load.Offset, load.Width, index, load.Load)); continue; }
                if (i.Destination is Register { Name: var written }) loads.Remove(written);
            }
            foreach (var group in pieces.GroupBy(p => (p.Dest, p.Base, Delta: p.At - p.Offset)).ToList())
            {
                var list = group.ToList();
                var covered = new HashSet<long>();
                var overlap = false;
                foreach (var p in list) for (var k = 0; k < p.Width; k++) if (!covered.Add(p.Offset + k)) overlap = true;
                if (overlap || covered.Min() != 0) continue;
                long n = 0; while (covered.Contains(n)) n++;
                if (n != covered.Count) continue;
                int firstLoad = list.Min(p => p.Load), lastLoad = list.Max(p => p.Load), firstStore = list.Min(p => p.Store), lastStore = list.Max(p => p.Store);
                if (firstStore < lastLoad) continue;   // every piece read before any is written
                // the base: the entry register of a by-value struct parameter of exactly n bytes passed by address
                if (EntryRegister(block, firstLoad, group.Key.Base) is not { } entry) continue;
                var parameter = method.Parameters.Select((q, k) => (q, k)).FirstOrDefault(x =>
                    method.ParameterOperands.Count > x.k + (method.IsStatic ? 0 : 1)
                    && method.ParameterOperands[x.k + (method.IsStatic ? 0 : 1)] is Register { Name: var pn } && pn == entry
                    && NativeIndirectValueArgumentRecovery.IsIndirectAggregate(x.q.ParameterType) && TypeSizes.UnboxedSize(x.q.ParameterType, 8) == n).q;
                if (parameter == null) continue;
                // nothing between: no call, no other memory write, the base unchanged over the loads, D unchanged over the stores
                var ok = true;
                for (var k = firstLoad; k <= lastStore && ok; k++)
                {
                    var x = block.Instructions[k];
                    if (list.Any(p => p.Store == k || p.Load == k)) continue;
                    if (x.IsCall || x.Destination is MemoryOperand) ok = false;
                    if (x.Destination is Register { Name: var w } && (w == group.Key.Base && k < lastLoad || w == group.Key.Dest && k > firstStore && k < lastStore)) ok = false;
                }
                // D holds the same value at every store (not rewritten between the first and the last)
                if (!ok) continue;
                var temp = new Register(null, "param_heap_copy_" + serial++);
                var read = new Instruction(-1, OpCode.Move, temp, new MemoryOperand(new Register(null, group.Key.Base), addend: 0)) { NativeReadSize = (int)n };
                var write = new Instruction(-1, OpCode.Move, new MemoryOperand(new Register(null, group.Key.Dest), addend: group.Key.Delta), temp) { NativeWriteSize = (int)n };
                foreach (var p in list)
                {
                    var piece = block.Instructions[p.Store];
                    piece.OpCode = OpCode.Nop; piece.SetOperands(); piece.NativeWriteSize = 0;
                }
                block.Instructions.Insert(lastStore + 1, write);
                block.Instructions.Insert(lastLoad + 1, read);
                count++;
                break;   // indices moved: one copy per block per run
            }
        }
        return count;
    }

    // the value type T of a `ref T` parameter arriving in this register (AAPCS64 placement), null otherwise
    private static TypeAnalysisContext? RefParameterReferent(MethodAnalysisContext method, string? register)
    {
        if (register == null || method.AppContext.InstructionSet.CallingConventionResolver is not Arm64CallingConventionResolver resolver) return null;
        var operands = resolver.ResolveForManaged(method);
        var first = method.IsStatic ? 0 : 1;
        for (var k = 0; k < method.Parameters.Count && first + k < operands.Length; k++)
            if (operands[first + k] is Register { Name: var name } && name == register
                // a `ref T` (a by-value struct over 16 bytes, also passed as a pointer, is ArgumentAggregateAssembly's)
                && (method.Parameters[k].ParameterType is ByRefTypeAnalysisContext { ElementType: { } r } ? r : null)
                    is { IsValueType: true, IsEnumType: false } referent
                && !TypeSizes.IsScalarValueType(referent) && !referent.HasAnyGenericParameters() && referent is not GenericInstanceTypeAnalysisContext)
                return referent;
        return null;
    }

    private static bool Offset(Register register, out int offset)
    {
        offset = 0;
        if (!register.Name.StartsWith("stack_", StringComparison.Ordinal)) return false;
        var text = register.Name.Substring(6); var negative = text.StartsWith("-", StringComparison.Ordinal);
        if (negative) text = text.Substring(1);
        if (!int.TryParse(text, NumberStyles.AllowHexSpecifier, CultureInfo.InvariantCulture, out var value) || value < 0) return false;
        offset = negative ? -value : value; return true;
    }

    // the entry register a register's value at (block, index) is a copy of, on every path back (null: written otherwise,
    // clobbered by a call, or paths disagree)
    private static string? EntryRegister(Cpp2IL.Core.Graphs.Block block, int index, string name)
    {
        string? found = null; var failed = false;
        var seen = new HashSet<(Cpp2IL.Core.Graphs.Block, string)>();
        void Walk(Cpp2IL.Core.Graphs.Block current, int end, string reg, int depth)
        {
            if (failed) return;
            if (depth > 1024) { failed = true; return; }   // (BDSP fork) was 64: big methods (Bloom.Build) spill the ref to the stack early
            for (var k = end - 1; k >= 0; k--)
            {
                var i = current.Instructions[k];
                if (i.IsCall && reg.Length > 1 && reg[0] == 'X' && int.TryParse(reg.Substring(1), out var n) && n <= 18) { failed = true; return; }
                if (i.Destination is not Register { Name: var w } || w != reg) continue;
                if (i is not { OpCode: OpCode.Move, Operands: [_, Register { Name: var source }] }) { failed = true; return; }
                reg = source;
            }
            if (current.Predecessors.Count == 0)
            {
                if (found != null && found != reg) failed = true;
                found = reg; return;
            }
            foreach (var predecessor in current.Predecessors)
                if (seen.Add((predecessor, reg))) Walk(predecessor, predecessor.Instructions.Count, reg, depth + 1);
        }
        Walk(block, index, name, 0);
        return failed ? null : found;
    }
}
