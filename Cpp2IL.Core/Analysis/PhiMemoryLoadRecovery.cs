using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// Distribute ONE leading read over a pointer phi, before SSA destruction.
// No speculative read: every predecessor has only this successor. No read
// crosses a call/store/other instruction in the join. This preserves each
// edge's pointer provenance instead of merging static storage and array data.
public static class PhiMemoryLoadRecovery
{
    // staticOnly (gap-classmeta): a second round distributes only class-static reads (the field read through the storage phi the
    // first round made); any other leading load stays where the first round left it
    public static int Run(MethodAnalysisContext method, bool staticOnly = false)
    {
        if (method.ControlFlowGraph is not { } cfg) return 0;
        var count = staticOnly ? 0 : CollapseEqualAddressPhis(method, cfg);
        var edgeReads = new HashSet<LocalVariable>();
        foreach (var block in cfg.Blocks.ToArray())
        // (gap-e2e) the next leading read once one has moved onto the edges (EvCmd_DISPLAY_MESSAGE: ShowDisplayMessage(
        // [x8], [x9]) of a shared tail - x8 and x9 each a literal slot on one way in, split[1] / split[0] on the other)
        for (int pass = 0, last = -1; pass < 8 && last != count; pass++)
        {
            last = count;
            var load = block.Instructions.FirstOrDefault(i => i.OpCode is not (OpCode.Phi or OpCode.Nop));
            // (gap-classmeta) plain reads into locals ahead of it in the join (`ldp s8, s9, [x20, #0xa8]` before the element load of a
            // shared tail): the pointer load may move above them - they neither write memory nor call
            for (var k = load == null ? -1 : block.Instructions.IndexOf(load); load != null && k < block.Instructions.Count; k++)
            {
                var candidate = block.Instructions[k];
                if (candidate is { OpCode: OpCode.Move, NativeReadSize: > 0, Operands: [LocalVariable, MemoryOperand { Base: LocalVariable b, Index: null, Scale: 0 }] }
                    && cfg.Instructions.Count(i => ReferenceEquals(i.Destination, b)) == 1
                    && cfg.Instructions.First(i => ReferenceEquals(i.Destination, b)) is { OpCode: OpCode.Phi } bPhi && block.Instructions.Contains(bPhi))
                { load = candidate; break; }
                if (candidate is not { OpCode: OpCode.Move, NativeWriteSize: 0, Operands: [LocalVariable, MemoryOperand or LocalVariable or Immediate] }
                    && candidate.OpCode is not (OpCode.Phi or OpCode.Nop)) break;
                // (gap-e2e) a later pass moves a read only over constants and copies, never above another read (a class test's
                // klass read before the field read it guards: BoxWindow.RestoreRangeSelect)
                if (pass > 0 && candidate is { Operands: [_, MemoryOperand] }) break;
            }
            if (load != null && block.Instructions.Take(block.Instructions.IndexOf(load)).Any(i => i.OpCode is not (OpCode.Phi or OpCode.Nop)
                    && (i.Operands.Count < 2 || i.Operands[0] is not LocalVariable || i.NativeWriteSize != 0 || i.OpCode != OpCode.Move
                        || load.Operands[1] is MemoryOperand { Base: LocalVariable lb } && i.Operands.Skip(1).Any(o => Contains(o, lb))
                        || load.Operands[1] is MemoryOperand { Base: LocalVariable lb2 } && ReferenceEquals(i.Destination, lb2)))) continue;
            if (load is not { OpCode: OpCode.Move, NativeReadSize: > 0,
                Operands: [LocalVariable value, MemoryOperand { Base: LocalVariable pointer, Index: null, Scale: 0 } memory] }
                || ReferenceEquals(value, pointer) || block.Predecessors.Count < 2
                || block.Predecessors.Distinct().Count() != block.Predecessors.Count) continue;
            var definitions = cfg.Instructions.Where(i => ReferenceEquals(i.Destination, pointer)).ToArray();
            if (staticOnly && !(definitions is [Instruction { OpCode: OpCode.Phi } staticPhi] && StaticStorageRead(cfg, staticPhi, memory))) continue;
            if (definitions is not [Instruction { OpCode: OpCode.Phi } phi]
                || !block.Instructions.Contains(phi) || phi.Operands.Count != block.Predecessors.Count + 1
                || phi.Operands.Skip(1).Any(o => o is not LocalVariable || ReferenceEquals(o, pointer))
                || cfg.Instructions.Count(i => ReferenceEquals(i.Destination, value)) != 1
                || block.Predecessors.Any(p => (p.Successors.Count != 1 || !ReferenceEquals(p.Successors[0], block)
                        || p.Instructions.LastOrDefault()?.OpCode is OpCode.ConditionalJump) && !StaticStorageRead(cfg, phi, memory)
                    || ReferenceEquals(p, cfg.EntryBlock) || ReferenceEquals(p, cfg.ExitBlock)
                    || ReferenceEquals(p, block)
                    || p.Instructions.LastOrDefault()?.OpCode is OpCode.IndirectJump or OpCode.Return or OpCode.Throw)
                || cfg.Instructions.Where(i => !ReferenceEquals(i, phi) && !ReferenceEquals(i, load))
                    .Any(i => i.Operands.Any(o => Contains(o, pointer)))) continue;
            var dominance = new DominatorInfo(cfg);
            var valid = true;
            for (var n = 0; n < block.Predecessors.Count; n++)
            {
                var input = (LocalVariable)phi.Operands[n + 1]; var predecessor = block.Predecessors[n];
                var writes = cfg.Instructions.Where(i => ReferenceEquals(i.Destination, input)).ToArray();
                if (method.ParameterLocals.Contains(input) && writes.Length == 0) continue;
                if (writes.Length != 1) { valid = false; break; }
                var owner = cfg.Blocks.SingleOrDefault(b => b.Instructions.Contains(writes[0]));
                if (owner == null || !dominance.Dominates(owner, predecessor)) { valid = false; break; }
            }
            if (!valid) continue;
            // (gap-e2e) a later pass takes a read through a phi of the original ways in only, never one through the values an
            // earlier pass read onto the edges (a chained dereference: navigator.userParam then its as-cast)
            if (pass > 0 && phi.Operands.Skip(1).Any(o => o is LocalVariable l && edgeReads.Contains(l))) continue;
            var inputs = new IOperand[phi.Operands.Count]; inputs[0] = value;
            for (var n = 0; n < block.Predecessors.Count; n++)
            {
                var predecessor = block.Predecessors[n];
                // (a later pass over the same join names its reads apart: one register name is one variable downstream)
                var edgeName = "phi_read_" + block.ID + "_" + n + (pass > 0 ? "_" + pass : "");
                var edgeValue = new LocalVariable(edgeName, new(null, edgeName), value.Type);
                method.Locals.Add(edgeValue); inputs[n + 1] = edgeValue; edgeReads.Add(edgeValue);
                IOperand edgeSource = new MemoryOperand(phi.Operands[n + 1], addend: memory.Addend);
                // Preserve a known object's split field address as [object+offset],
                // not an untyped pointer that survives until IL emission. This
                // is one exact SSA ADD, not recursive affine guessing. The usual
                // metadata/width resolver still owns the field identification.
                var incoming = (LocalVariable)phi.Operands[n + 1];
                var addressWrites = cfg.Instructions.Where(i => ReferenceEquals(i.Destination, incoming)).ToArray();
                if (addressWrites is [Instruction { OpCode: OpCode.Add,
                    Operands: [_, LocalVariable { Type: { IsValueType: false } ownerType } root, Immediate offset] }]
                    && ownerType is not (RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext
                        or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext or PointerTypeAnalysisContext or ByRefTypeAnalysisContext)
                    && offset.Value >= 0 && memory.Addend >= 0 && offset.Value <= int.MaxValue - memory.Addend
                    && cfg.Instructions.Count(i => ReferenceEquals(i.Destination, root)) <= 1)
                    edgeSource = new MemoryOperand(root, addend: offset.Value + memory.Addend);
                var edgeLoad = new Instruction(load.Index, OpCode.Move, edgeValue, edgeSource) { NativeReadSize = load.NativeReadSize };
                var insertion = predecessor.Instructions.Count;
                if (predecessor.Instructions.LastOrDefault()?.OpCode is OpCode.Jump or OpCode.ConditionalJump) insertion--;
                predecessor.Instructions.Insert(insertion, edgeLoad);
            }
            phi.SetOperands(inputs.ToList()); block.Instructions.Remove(load); count++;
        }
        return count;
    }

    // (gap-memory r15) A pointer phi whose every input is the SAME address - root + c, the root reached through single-definition
    // copies, one of them the frame slot clang spilled the object to and reloads on the loop's back edge (handler_Ikaku_MemberIn:
    // `add x11, x23, #0x18` before the loop, `ldr x11, [sp]; add x11, x11, #0x18` in the latch; `ldr x11, [x11]` in the header
    // reads desc.targetPokeID) - is that address: `phi = root + c` after the block's phis. The root's definition must dominate
    // the join; a frame slot counts as a copy only when nothing takes its address and no other frame local overlaps it.
    // A latch ending in a conditional branch kept the read from moving onto the edges; with one address there is no edge to move.
    private static int CollapseEqualAddressPhis(MethodAnalysisContext method, ISILControlFlowGraph cfg)
    {
        var definitions = new Dictionary<LocalVariable, List<Instruction>>();
        foreach (var i in cfg.Instructions)
            if (i.Destination is LocalVariable d) { if (!definitions.TryGetValue(d, out var l)) definitions[d] = l = new(); l.Add(i); }
        var bases = cfg.Instructions.SelectMany(i => i.Operands).OfType<MemoryOperand>().Select(m => m.Base).OfType<LocalVariable>().ToHashSet();
        var phis = cfg.Instructions.Where(i => i is { OpCode: OpCode.Phi } && i.Operands.Count > 2 && i.Operands[0] is LocalVariable p && bases.Contains(p)).ToList();
        if (phis.Count == 0) return 0;
        HashSet<string>? addressed = null;
        bool PlainSlot(LocalVariable slot)
        {
            if (!slot.Register.Name.StartsWith("stack_", System.StringComparison.Ordinal)) return true;
            addressed ??= cfg.Instructions.SelectMany(i => i.Operands).OfType<AddressOf>().Select(a => a.Target).OfType<LocalVariable>()
                .Select(l => l.Register.Name).ToHashSet();
            if (addressed.Contains(slot.Register.Name) || FrameOffset(slot.Register.Name) is not { } at) return false;
            // no other frame register within 8 bytes either side (a wider or overlapping piece store)
            return !cfg.Instructions.Any(i => i.Destination is LocalVariable w && w.Register.Name != slot.Register.Name
                && FrameOffset(w.Register.Name) is { } other && other < at + 8 && at < other + System.Math.Max(8, i.NativeWriteSize));
        }
        LocalVariable? Root(LocalVariable value, int depth)
        {
            if (depth > 8) return null;
            if (!definitions.TryGetValue(value, out var writes)) return method.ParameterLocals.Contains(value) ? value : null;
            if (writes is not [var write]) return null;
            if (write is { OpCode: OpCode.Move, NativeReadSize: 0 or 8, Operands: [_, LocalVariable copied] } && PlainSlot(value)
                && (copied.Type == null || !copied.Type.IsValueType || value.Type == null || TrivialConstructorRecovery.SameType(copied.Type, value.Type)))
            {
                if (PlainSlot(copied)) return Root(copied, depth + 1);
                // a reload of a frame slot (not renamed in SSA: several stores, its address taken elsewhere): the value of the one
                // store every path back from the reload meets first
                if (ReachingStore(write, copied) is { Operands: [_, LocalVariable stored] } store && store.OpCode == OpCode.Move
                    && store.NativeReadSize == 0 && !stored.Register.Name.StartsWith("stack_", System.StringComparison.Ordinal))
                    return Root(stored, depth + 1);
            }
            return value;
        }
        // the store into `slot` that every backward path from `read` reaches first, when no instruction taking the slot's address
        // (or handing the slot to a call) can reach the read: then only direct stores change the slot's bytes on those paths
        Instruction? ReachingStore(Instruction read, LocalVariable slot)
        {
            var name = slot.Register.Name;
            if (FrameOffset(name) is not { } at) return null;
            var home = cfg.Blocks.FirstOrDefault(b => b.Instructions.Contains(read));
            if (home == null) return null;
            bool Touches(Instruction i) => i.Operands.Any(o => o is AddressOf { Target: LocalVariable t } && t.Register.Name == name)
                || i.IsCall && i.Operands.Any(o => o is LocalVariable l && l.Register.Name == name);
            bool Writes(Instruction i) => i.Destination is LocalVariable w && FrameOffset(w.Register.Name) is { } o
                && o < at + 8 && at < o + System.Math.Max(1, i.NativeWriteSize == 0 ? 8 : i.NativeWriteSize);
            // no address escape can reach the read
            var reaching = new HashSet<Block>();
            var stack = new Stack<Block>(); stack.Push(home);
            while (stack.Count > 0) { var b = stack.Pop(); if (reaching.Add(b)) foreach (var p in b.Predecessors) stack.Push(p); }
            foreach (var b in reaching)
                for (var k = 0; k < b.Instructions.Count; k++)
                    if (Touches(b.Instructions[k]) && !(ReferenceEquals(b, home) && k > b.Instructions.IndexOf(read)
                            && !home.Predecessors.Any(reaching.Contains))) return null;
            Instruction? found = null;
            var seen = new HashSet<Block>();
            var work = new Stack<(Block Block, int From)>();
            work.Push((home, home.Instructions.IndexOf(read) - 1));
            while (work.Count > 0)
            {
                var (b, from) = work.Pop();
                var stopped = false;
                for (var k = from; k >= 0; k--)
                {
                    var i = b.Instructions[k];
                    if (!Writes(i)) continue;
                    if (i.Destination is not LocalVariable w || w.Register.Name != name || found != null && !ReferenceEquals(found, i)) return null;
                    found = i; stopped = true; break;
                }
                if (stopped) continue;
                if (b.Predecessors.Count == 0) return null;
                foreach (var p in b.Predecessors) if (seen.Add(p)) work.Push((p, p.Instructions.Count - 1));
            }
            return found;
        }
        DominatorInfo? dominance = null;
        var count = 0;
        foreach (var phi in phis)
        {
            var block = cfg.Blocks.FirstOrDefault(b => b.Instructions.Contains(phi));
            if (block == null || phi.Operands[0] is not LocalVariable destination) continue;
            LocalVariable? root = null; long? offset = null; var same = true;
            foreach (var input in phi.Operands.Skip(1))
            {
                if (input is not LocalVariable address || ReferenceEquals(address, destination)
                    || !definitions.TryGetValue(address, out var writes) || writes is not [{ OpCode: OpCode.Add, Operands: [_, LocalVariable left, Immediate { Value: var c }] }]
                    || Root(left, 0) is not { } r || r.Type is { IsValueType: true }
                    || root != null && !ReferenceEquals(root, r) || offset != null && offset != c) { same = false; break; }
                root = r; offset = c;
            }
            if (!same || root == null || offset == null) continue;
            if (definitions.TryGetValue(root, out var rootWrites))
            {
                if (rootWrites is not [var rootWrite]) continue;
                var owner = cfg.Blocks.FirstOrDefault(b => b.Instructions.Contains(rootWrite));
                if (owner == null || ReferenceEquals(owner, block) || !(dominance ??= new DominatorInfo(cfg)).Dominates(owner, block)) continue;
            }
            var at = block.Instructions.FindLastIndex(i => i.OpCode == OpCode.Phi) + 1;
            block.Instructions.Insert(at, new Instruction(phi.Index, OpCode.Add, destination, root, new Immediate(offset.Value)) { NativeArithmeticSize = 8 });
            phi.OpCode = OpCode.Nop; phi.SetOperands();
            count++;
        }
        return count;
    }

    private static long? FrameOffset(string name)
        => name.StartsWith("stack_", System.StringComparison.Ordinal) && long.TryParse(name.AsSpan(6).TrimStart('-'),
            System.Globalization.NumberStyles.HexNumber, null, out var magnitude) ? (name[6] == '-' ? -magnitude : magnitude) : null;

    // (gap-classmeta) a read of class static storage through a phi of class handles (`klass = c ? typeof(A) : typeof(B);
    // klass->static_fields`, BattleStr.getTextDataModel), or of a static field through a phi of such storage: in IL these become
    // ldsfld of each class's own field, which never faults (the type initializer runs first), so a predecessor that also branches
    // elsewhere (its class-init check) may read it ahead of its branch
    // Only for a phi of DIFFERENT classes: one class on every path is an exact pointer the metadata resolver already reads as is.
    // (gap-battlelogic) a phi whose inputs became class constants by copy propagation (`Phi p, typeof(A), typeof(B)`) and whose
    // result is read as [p + 0xB8] (static storage): each constant input moves back into a local set at the end of its predecessor,
    // the shape StaticStorageRead accepts. Returns the number of inputs materialized.
    // a phi read as [phi + 0xB8] (static storage) with a class constant among its inputs and nothing but locals / class constants
    public static bool HasClassStoragePhi(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } cfg) return false;
        var storageBases = cfg.Instructions.SelectMany(i => i.Operands).OfType<MemoryOperand>()
            .Where(m => m is { Addend: 0xB8, Index: null, Scale: 0 }).Select(m => m.Base).OfType<LocalVariable>().ToHashSet();
        return cfg.Instructions.Any(phi => phi.OpCode == OpCode.Phi && phi.Operands[0] is LocalVariable result && storageBases.Contains(result)
            && phi.Operands.Skip(1).Any(o => o is TypeAnalysisContext and not RuntimeClassTypeAnalysisContext)
            && phi.Operands.Skip(1).All(o => o is LocalVariable || o is TypeAnalysisContext and not RuntimeClassTypeAnalysisContext));
    }

    public static int MaterializeClassPhiInputs(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } cfg) return 0;
        var storageBases = cfg.Instructions.SelectMany(i => i.Operands).OfType<MemoryOperand>()
            .Where(m => m is { Addend: 0xB8, Index: null, Scale: 0 }).Select(m => m.Base).OfType<LocalVariable>().ToHashSet();
        var count = 0;
        foreach (var block in cfg.Blocks)
        foreach (var phi in block.Instructions.Where(i => i.OpCode == OpCode.Phi).ToList())
        {
            if (phi.Operands[0] is not LocalVariable result || !storageBases.Contains(result) || phi.Operands.Count != block.Predecessors.Count + 1
                || !phi.Operands.Skip(1).Any(o => o is TypeAnalysisContext and not RuntimeClassTypeAnalysisContext)
                || phi.Operands.Skip(1).Any(o => o is not (LocalVariable or TypeAnalysisContext) || o is RuntimeClassTypeAnalysisContext)) continue;
            for (var n = 0; n < block.Predecessors.Count; n++)
            {
                if (phi.Operands[n + 1] is not TypeAnalysisContext klass) continue;
                var predecessor = block.Predecessors[n];
                if (predecessor.Successors.Count(s => ReferenceEquals(s, block)) != 1) continue;
                var name = "class_input_" + block.ID + "_" + n;
                var local = new LocalVariable(name, new(null, name), new RuntimeClassTypeAnalysisContext(klass, klass.DeclaringAssembly));
                method.Locals.Add(local);
                var insertion = predecessor.Instructions.Count;
                if (predecessor.Instructions.LastOrDefault()?.OpCode is OpCode.Jump or OpCode.ConditionalJump) insertion--;
                var index = cfg.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
                predecessor.Instructions.Insert(insertion, new Instruction(index, OpCode.Move, local, klass));
                phi.SetOperand(n + 1, local);
                count++;
            }
        }
        return count;
    }

    private static bool StaticStorageRead(ISILControlFlowGraph cfg, Instruction phi, MemoryOperand memory)
    {
        var owners = new List<string>();
        foreach (var operand in phi.Operands.Skip(1))
        {
            if (operand is not LocalVariable input || cfg.Instructions.Where(i => ReferenceEquals(i.Destination, input)).ToArray() is not [var def]) return false;
            if (memory.Addend == 0xB8 && def is { OpCode: OpCode.Move, Operands: [_, TypeAnalysisContext klass] }) owners.Add(klass.FullName);
            else if (input.Type is StaticFieldStorageTypeAnalysisContext storage && def is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Addend: 0xB8 }] })
                owners.Add(storage.OwnerType.FullName);
            else return false;
        }
        return owners.Distinct().Count() > 1;
    }

    private static bool Contains(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable v => ReferenceEquals(v, local),
        MemoryOperand m => m.Base != null && Contains(m.Base, local) || m.Index != null && Contains(m.Index, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Contains(f.Parent, local),
        ArrayAccess a => ReferenceEquals(a.Array, local) || Contains(a.Index, local),
        ArrayLength a => ReferenceEquals(a.Array, local), AddressOf a => Contains(a.Target, local), _ => false
    };
}
