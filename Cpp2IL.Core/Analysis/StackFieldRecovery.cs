using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// A by-address native struct write does not define each synthetic stack slot in
// SSA. Reconnect ONLY otherwise-undefined slot reads to metadata-known fields.
// Assigned slots, whole-value writes, ambiguous storage and unknown calls remain
// untouched. This is not permission to invent values or clear a structure.
public static class StackFieldRecovery
{
    private static readonly HashSet<string> Scalars = new(StringComparer.Ordinal)
    {
        "System.Boolean","System.Byte","System.SByte","System.Char","System.Int16","System.UInt16",
        "System.Int32","System.UInt32","System.Int64","System.UInt64","System.Single","System.Double",
        "System.IntPtr","System.UIntPtr"
    };
    // OutOnly: the storage is a by-ref argument the callee may leave partly untouched (a `ref` parameter): only an otherwise
    // never-defined slot can be its field
    private sealed record Writer(Instruction Call, Block Block, LocalVariable Storage, int Offset, bool UndefinedOnly = false);

    public static bool Run(MethodAnalysisContext method) => Run(method, out _);

    // pointerLeaves: slots used as pointers that became a reference leaf of a writer (their arrays / objects are read through
    // them: the caller re-runs the array recovery)
    public static bool Run(MethodAnalysisContext method, out int pointerLeaves)
    {
        pointerLeaves = 0;
        var graph = method.ControlFlowGraph!;
        var definitions = new HashSet<LocalVariable>(graph.Instructions.Select(i=>i.Destination).OfType<LocalVariable>());
        var writers = new List<Writer>();
        // (BDSP fork) in SSA (the early run) the address reaches the call through a register copy: r = &S; call(r)
        // (gap-memory r10 recheck) through further copies and phis too: a loop's MoveNext gets `X0 = X20` where X20 is the phi of
        // the `&enumerator` copies made on each entry path (ParticleFollowPoke) - one address, still the struct's writer, else
        // the Current read after it is not killed and stays the zero stored before the loop
        var singleDefinitions = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .Where(g => g.Count() == 1).ToDictionary(g => g.Key, g => g.Single());
        var addressCopies = new Dictionary<LocalVariable, AddressOf?>();
        var resolving = new HashSet<LocalVariable>();
        AddressOf? Resolve(LocalVariable copy)
        {
            if (addressCopies.TryGetValue(copy, out var known)) return known;
            if (!singleDefinitions.TryGetValue(copy, out var definition) || !resolving.Add(copy)) return null;
            AddressOf? found = null;
            switch (definition)
            {
                case { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: LocalVariable } address] }: found = address; break;
                case { OpCode: OpCode.Move, Operands: [_, LocalVariable source] }: found = Resolve(source); break;
                case { OpCode: OpCode.Phi }:
                    foreach (var input in definition.Operands.Skip(1))
                    {
                        // (a loop phi's own back edge carries the same value)
                        if (input is LocalVariable self && resolving.Contains(self)) continue;
                        var one = input is LocalVariable l ? Resolve(l) : null;
                        if (one == null || found != null && !ReferenceEquals(one.Target, found.Target)) { found = null; break; }
                        found = one;
                    }
                    break;
            }
            resolving.Remove(copy);
            // (a phi left unresolved because of an input still being resolved higher up is not cached)
            if (found != null || resolving.Count == 0) addressCopies[copy] = found;
            return found;
        }
        IOperand Address(IOperand operand) => operand is LocalVariable copy && Resolve(copy) is { } address ? address : operand;
        var trace = Environment.GetEnvironmentVariable("CPP2IL_TRACE_CONSTRUCTOR_RVAS")?.Split(',')
            .Any(r => string.Equals(r.Trim(),method.UnderlyingPointer.ToString("X"),StringComparison.OrdinalIgnoreCase)) == true;
        foreach (var block in graph.Blocks)
        foreach (var call in block.Instructions)
        {
            if (!call.IsCall || call.Operands[0] is not MethodAnalysisContext target) continue;
            var first = call.OpCode == OpCode.CallVoid ? 1 : 2;
            if (!target.IsStatic && target.DeclaringType?.IsValueType == true && call.Operands.Count > first
                && Address(call.Operands[first]) is AddressOf { Target: LocalVariable storage }
                // (BDSP gap-triage) SameType, not ==: one closed generic struct can have several equal instance contexts (a
                // MoveNext bound through a different methodof than the first loop's: UIBag.OnChangeBagPanelSelectItem's second and
                // third foreach read Current as the zero stored before the loop -> null -> NRE, the bag opening aborted)
                && TrivialConstructorRecovery.SameType(storage.Type, target.DeclaringType) && TryOffset(storage,out var offset))
                writers.Add(new(call,block,storage,offset));
            // (BDSP fork) a struct passed by address to an `out` (or `ref`) parameter: the callee writes it whole through the
            // pointer (GetTownMapPos(out zone, out Vector3 pos); then ldp s0, s1, [sp] reads pos.x and pos.y)
            var parameterBase = first + (target.IsStatic ? 0 : 1);
            for (var p = 0; p < target.Parameters.Count && parameterBase + p < call.Operands.Count; p++)
            {
                if (target.Parameters[p].ParameterType is not ByRefTypeAnalysisContext { ElementType: { IsValueType: true } referent }
                    || Address(call.Operands[parameterBase + p]) is not AddressOf { Target: LocalVariable byRefStorage }
                    || byRefStorage.Type is not { } storageType || !TrivialConstructorRecovery.SameType(storageType, referent)
                    || TypeSizes.IsScalarValueType(storageType) || storageType.IsEnumType
                    || !TryOffset(byRefStorage, out var byRefOffset)) continue;
                var attributes = target.Parameters[p].Attributes & (System.Reflection.ParameterAttributes.In | System.Reflection.ParameterAttributes.Out);
                if ((attributes & System.Reflection.ParameterAttributes.In) != 0) continue;   // `in`: read only, writes nothing
                writers.Add(new(call, block, byRefStorage, byRefOffset, attributes != System.Reflection.ParameterAttributes.Out));
            }
            if (call.Destination is LocalVariable result && result.Type?.IsValueType == true
                && TrivialConstructorRecovery.SameType(result.Type, target.ReturnType) && TryOffset(result,out var resultOffset))
                writers.Add(new(call,block,result,resultOffset));
        }
        if (trace)
        {
            Console.Error.WriteLine("StackFieldRecovery: " + method.FullName);
            foreach (var writer in writers)
                Console.Error.WriteLine("writer " + writer.Storage + " fields: " + string.Join(",",writer.Storage.Type!.Fields.Select(f=>f.Name+"="+f.Offset)));
            foreach (var local in graph.Instructions.SelectMany(i=>i.Operands).OfType<LocalVariable>().Distinct().Where(l=>TryOffset(l,out _)))
                Console.Error.WriteLine("slot " + local + " defined=" + definitions.Contains(local));
        }
        if (writers.Count == 0) return false;
        DominatorInfo? dominance = null;
        var changed = false;
        // (gap-memory r9) the lanes of a struct handed to a `ref` parameter, kept in slots of their own, become its fields
        // (gap-calls r13 report) every writer: a whole write through the slot's address (a ctor, a hidden return buffer, an out
        // parameter) must reach the lanes too - SSA otherwise resolves a lane read to a stale store of another path
        foreach (var writer in writers.ToList())
                changed |= FoldLanes(method, graph, writer, Address, ref dominance, trace);
        void ResolveReads()
        {
            foreach (var block in graph.Blocks)
            foreach (var instruction in block.Instructions)
            for (var i=0;i<instruction.Operands.Count;i++)
            {
                if (instruction.Operands[i] is not LocalVariable local
                    || ReferenceEquals(instruction.Destination,local) || !TryOffset(local,out var offset)) continue;
                // A defined slot (typically the zeroing of the whole struct before a
                // by-address call) is still the writer's field when every path back
                // from this read reaches a writer before any definition of the slot.
                var defined = definitions.Contains(local);
                var matches = new List<FieldReference>();
                var matchWriters = new List<Writer>();
                foreach (var writer in writers)
                {
                    // Field zero is indistinguishable from an entire struct value at
                    // the same address. Do not project it without width evidence.
                    var delta = offset - writer.Offset;
                    if (delta <= 0) continue;
                    FieldAnalysisContext field;
                    FieldReference? access = null;
                    // (BDSP fork) an untyped slot (the early run, before uses typed it) read by a plain load of a known width:
                    // the leaf of exactly that width, which must be a reference or a scalar
                    var readWidth = local.Type == null && i == 1 && instruction is { OpCode: OpCode.Move, NativeReadSize: 1 or 2 or 4 or 8 }
                        ? instruction.NativeReadSize : 0;
                    if (local.Type == null && readWidth > 0)
                    {
                        if (NestedFieldAccess.Find(writer.Storage.Type!,writer.Storage,delta,readWidth,method) is not { } leaf
                            || ChainOffset(leaf) != delta || leaf.Field.FieldType.IsValueType && !leaf.Field.FieldType.IsEnumType
                                && !Scalars.Contains(leaf.Field.FieldType.FullName)
                            || leaf.Field.FieldType is GenericParameterTypeAnalysisContext) continue;
                        field = leaf.Field; access = leaf;
                    }
                    else if (writer.Storage.Type is GenericInstanceTypeAnalysisContext closed)
                    {
                        // Closed generic values carry all-zero metadata offsets; use the
                        // validated per-instantiation layout and an exact-width leaf.
                        var reference = local.Type is { IsValueType: false } && local.Type is not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext);
                        // (2026-12-04 gap-boot r2) or a whole non-generic struct field (an HFA argument read whole from inside a
                        // returned tuple: OpLoadPokemonModel b__1's parameters.Item2, a Vector3 slot nothing defines)
                        var wholeStruct = local.Type is { IsValueType: true, IsEnumType: false } structType && !Scalars.Contains(structType.FullName)
                            && structType is not GenericInstanceTypeAnalysisContext && !structType.HasAnyGenericParameters() && TypeSizes.UnboxedSize(structType, 8) > 0;
                        if (local.Type == null || !reference && !wholeStruct && !Scalars.Contains(local.Type.FullName) && !local.Type.IsEnumType
                            || NestedFieldAccess.Find(closed,writer.Storage,delta,reference ? 8 : (int)TypeSizes.UnboxedSize(local.Type,8),method)
                                is not { } nested || ChainOffset(nested) != delta) continue;
                        // (a nested leaf - enumerator.current.value - keeps its parent chain)
                        field = nested.Field; access = nested;
                        // (gap-dispatch r3b) a field of the method's own generic parameter T that is a reference in every instance
                        // sharing this body (List<T>.Enumerator.current in shared code): an 8-byte pointer, read as whatever
                        // reference type its use gave the slot
                        if (field.FieldType.FullName != local.Type.FullName
                            && !(reference && !field.FieldType.IsValueType && field.FieldType is not GenericParameterTypeAnalysisContext
                                 && DerivesFrom(field.FieldType,local.Type))
                            && !(reference && SharedGenericContext.IsReferenceShared(method, field.FieldType))) continue;
                    }
                    else
                    {
                        var fields = writer.Storage.Type!.Fields.Where(f=>!f.IsStatic && f.Offset == delta).ToArray();
                        if (fields.Length != 1 || fields[0].FieldType.IsValueType && !fields[0].FieldType.IsEnumType
                            && !Scalars.Contains(fields[0].FieldType.FullName)) continue;
                        field = fields[0];
                        if (local.Type != null && local.Type != field.FieldType) continue;
                    }
                    var preceding = writer.Block == block
                        ? block.Instructions.IndexOf(writer.Call) < block.Instructions.IndexOf(instruction)
                        : (dominance ??= new DominatorInfo(graph)).Dominates(writer.Block,block);
                    if (!preceding) continue;
                    if (defined && writer.UndefinedOnly) continue;
                    if (defined && !KilledOnEveryPath(graph,local,block,instruction,writers.Where(w=>ReferenceEquals(w.Storage,writer.Storage) && !w.UndefinedOnly).Select(w=>w.Call))) continue;
                    // the same leaf through another writer of the same storage (a closed generic's field contexts are made per lookup:
                    // compare the leaf by name and offset, not by reference)
                    if (!matches.Any(m=>ReferenceEquals(m.Local,writer.Storage) && ChainOffset(m) == delta
                            && (m.Field == field || m.Field.Name == field.Name && TrivialConstructorRecovery.SameType(m.Field.FieldType,field.FieldType))))
                    {
                        matches.Add(access ?? new(field,writer.Storage,delta));
                        matchWriters.Add(writer);
                    }
                }
                // (gap-typetail r8) writers of different occupants of one frame slot (its webs, split by type): a writer that
                // precedes another matching writer which itself precedes the read was overwritten by it on every path
                if (matches.Count > 1)
                {
                    bool Before(Writer a, Writer b) => a.Block == b.Block
                        ? a.Block.Instructions.IndexOf(a.Call) < a.Block.Instructions.IndexOf(b.Call)
                        : (dominance ??= new DominatorInfo(graph)).Dominates(a.Block, b.Block);
                    var keep = Enumerable.Range(0, matches.Count).Where(k => !matchWriters.Any(other => !ReferenceEquals(other, matchWriters[k])
                        && !ReferenceEquals(other.Storage, matchWriters[k].Storage) && !other.UndefinedOnly && Before(matchWriters[k], other)
                        && !ReachesAvoiding(matchWriters[k], other, block, instruction))).ToList();
                    if (keep.Count == 1) { matches = [matches[keep[0]]]; }
                }
                if (trace) Console.Error.WriteLine("read " + instruction + " slot " + local + " defined=" + defined + " matches=" + matches.Count);
                if (matches.Count != 1) continue;
                instruction.SetOperand(i,matches[0]); changed = true;
            }
        }
        ResolveReads();
        // (gap-typetail r5b) an undefined untyped slot used as a POINTER (a memory base, a pointer add) is read whole (8 bytes)
        // into a temp first, so that read can become the writer's reference leaf (InterviewWork.Check: get_tvData into [sp],
        // then [sp + 0x48] - MyTopic.int_data - used as the array base); reverted below where no leaf takes it
        var pointerReads = new List<(Block Block, Instruction Read, Instruction Use, LocalVariable Slot, LocalVariable Temp)>();
        foreach (var block in graph.Blocks)
            for (var n = 0; n < block.Instructions.Count; n++)
            {
                var use = block.Instructions[n];
                LocalVariable? slot = null;
                foreach (var operand in use.Operands.Skip(use.IsAssignment ? 1 : 0).Concat(use.Destination is MemoryOperand ? [use.Operands[0]] : []))
                {
                    // (a pointer add only: 64-bit integer arithmetic whose result is untyped or an integer/pointer and whose other
                    // operand is an integer - never float arithmetic reading a float leaf of the slot, which the loop below resolves)
                    var candidate = operand is MemoryOperand { Base: LocalVariable b } ? b
                        : use.OpCode is OpCode.Add or OpCode.Subtract && operand is LocalVariable l && PointerAdd(use, l) ? l : null;
                    if (candidate is { Type: null } && !definitions.Contains(candidate) && TryOffset(candidate, out _)) { slot = candidate; break; }
                }
                if (slot == null) continue;
                var name = "slotPointer" + n + "_" + pointerReads.Count;
                var temp = new LocalVariable(name, new Register(null, name));
                var read = new Instruction(-1, OpCode.Move, temp, slot) { NativeReadSize = 8 };
                for (var k = 0; k < use.Operands.Count; k++)
                    if (use.Operands[k] is MemoryOperand { Base: LocalVariable mb } m && ReferenceEquals(mb, slot))
                        use.SetOperand(k, new MemoryOperand(temp, m.Index, m.Addend, m.Scale));
                    else if (use.OpCode is OpCode.Add or OpCode.Subtract && k >= 1 && ReferenceEquals(use.Operands[k], slot))
                        use.SetOperand(k, temp);
                block.Instructions.Insert(n, read);
                method.Locals.Add(temp);
                pointerReads.Add((block, read, use, slot, temp));
                n++;
            }
        if (pointerReads.Count > 0) ResolveReads();
        foreach (var (block, read, use, slot, temp) in pointerReads)
        {
            if (read.Operands[1] is FieldReference leaf) { temp.Type ??= leaf.Field.FieldType; pointerLeaves++; continue; }
            // no leaf: the slot back in place, the temp gone
            for (var k = 0; k < use.Operands.Count; k++)
                if (use.Operands[k] is MemoryOperand { Base: LocalVariable mb } m && ReferenceEquals(mb, temp))
                    use.SetOperand(k, new MemoryOperand(slot, m.Index, m.Addend, m.Scale));
                else if (ReferenceEquals(use.Operands[k], temp)) use.SetOperand(k, slot);
            block.Instructions.Remove(read);
            method.Locals.Remove(temp);
        }
        return changed;
    }

    // (gap-typetail r8) whether `read` is reachable from right after `from`'s call without passing `through`'s call
    private static bool ReachesAvoiding(Writer from, Writer through, Block readBlock, Instruction read)
    {
        var pending = new Stack<(Block Block, int Start)>();
        var seen = new HashSet<Block>();
        pending.Push((from.Block, from.Block.Instructions.IndexOf(from.Call) + 1));
        while (pending.Count > 0)
        {
            var (block, start) = pending.Pop();
            var stopped = false;
            for (var i = start; i < block.Instructions.Count; i++)
            {
                var instruction = block.Instructions[i];
                if (ReferenceEquals(instruction, through.Call)) { stopped = true; break; }
                if (ReferenceEquals(instruction, read)) return true;
            }
            if (stopped) continue;
            if (seen.Count > 4096) return true;
            foreach (var successor in block.Successors)
                if (seen.Add(successor)) pending.Push((successor, 0));
        }
        return false;
    }

    // (gap-memory r9) A struct handed to a `ref` parameter (SeqComFunc_CalcPokeDir(..., ref rot, ...)) whose lanes clang keeps in
    // slots of their own inside its bytes (`str x9, [sp+0x20]` = rot.xy, `ldr s0, [sp+0x24]` = rot.y after the call, `str s8,
    // [sp+0x24]` = rot.y -= ofs): SSA named the lane slot apart from the struct, so the read after the call saw the lane's older
    // value (the previous loop turn's), not what the callee left. When every access of a lane slot is a plain read or a Move
    // into it, its type is the struct's leaf at that offset and the struct's slot is one local (address-taken, not split),
    // every access of the lane becomes an access of the struct's field: the slot IS that memory, so the struct carries the
    // lane's value into the call and the read after it sees the callee's write. Only lanes read after the call (in its block or
    // one it dominates) are rewritten.
    private static bool FoldLanes(MethodAnalysisContext method, ISILControlFlowGraph graph, Writer writer, Func<IOperand, IOperand> address,
        ref DominatorInfo? dominance, bool trace)
    {
        var storage = writer.Storage;
        if (storage.Type is not { IsValueType: true } type || type.IsEnumType || type is GenericParameterTypeAnalysisContext
            || Scalars.Contains(type.FullName)) return false;
        var size = (int)TypeSizes.UnboxedSize(type, 8);
        if (size <= 0) return false;
        IEnumerable<LocalVariable> Mentioned(IOperand operand) => operand switch
        {
            LocalVariable l => [l],
            AddressOf a => Mentioned(a.Target),
            MemoryOperand m => (m.Base != null ? Mentioned(m.Base) : []).Concat(m.Index != null ? Mentioned(m.Index) : []),
            FieldReference f => f.Parent != null ? Mentioned(f.Parent).Append(f.Local) : [f.Local],
            _ => []
        };
        var all = graph.Instructions.SelectMany(i => i.Operands).SelectMany(Mentioned).Distinct().ToList();
        if (all.Any(l => !ReferenceEquals(l, storage) && l.Register.Name == storage.Register.Name)) { if (trace) Console.Error.WriteLine("fold: storage split " + storage); return false; }
        // (r10 recheck) the slot also holds a struct of ANOTHER type: its address handed as `this` of another struct's method or to a
        // ref / out parameter of another struct type (clang reuses the frame slot: a Vector2, later a Color built by Color..ctor) -
        // a lane there is the other variable's field, folding would name it as this type's (Demo_PokeViewer.<Enter>: Vector2.y read
        // through the Color; FieldConnector.OnUpdate: Color.g/b/a through a Matrix4x4)
        bool OtherStruct(TypeAnalysisContext? seen) => seen is { IsValueType: true } && !seen.IsEnumType && !TypeSizes.IsScalarValueType(seen)
            && seen is not GenericParameterTypeAnalysisContext && !TrivialConstructorRecovery.SameType(seen, type);
        foreach (var use in graph.Instructions)
        {
            // (a whole value of another struct type put into the slot: a call returning it there - the hidden buffer of
            // Transform.get_localToWorldMatrix into the slot of a Color - or a copy of another struct local)
            if (use.IsCall && use.Operands[0] is MethodAnalysisContext producer && ReferenceEquals(use.Destination, storage)
                && OtherStruct(producer.ReturnType)
                || use is { OpCode: OpCode.Move, Operands: [LocalVariable to, LocalVariable from] } && ReferenceEquals(to, storage) && OtherStruct(from.Type))
            { if (trace) Console.Error.WriteLine("fold: slot also gets another struct " + use); return false; }
            if (!use.IsCall || use.Operands[0] is not MethodAnalysisContext callee) continue;
            var firstArgument = use.OpCode == OpCode.CallVoid ? 1 : 2;
            for (var o = firstArgument; o < use.Operands.Count; o++)
            {
                if (address(use.Operands[o]) is not AddressOf { Target: LocalVariable taken } || !ReferenceEquals(taken, storage)) continue;
                var position = o - firstArgument - (callee.IsStatic ? 0 : 1);
                TypeAnalysisContext? seen = position < 0 ? (callee.DeclaringType is { IsValueType: true } d ? d : null)
                    : position < callee.Parameters.Count && callee.Parameters[position].ParameterType is ByRefTypeAnalysisContext { ElementType: { IsValueType: true } e } ? e : null;
                if (seen != null && !seen.IsEnumType && !TypeSizes.IsScalarValueType(seen) && !TrivialConstructorRecovery.SameType(seen, type))
                { if (trace) Console.Error.WriteLine("fold: slot also a " + seen.FullName + " " + use); return false; }
            }
        }
        var callIndex = writer.Block.Instructions.IndexOf(writer.Call);
        // the struct is never read whole except by address (the calls): a lane write placed later than the native store (an
        // out-of-SSA copy at a block end) cannot be seen early through a whole read; such a copy must not follow a call handed
        // the struct in its block (it would undo the callee's write)
        // (a read of the first leaf through the struct's own slot - `ldr s0, [sp]` = rot.x, typed by its destination - is no
        // whole read)
        bool FirstLeafRead(Instruction i)
        {
            if (i is not { OpCode: OpCode.Move, Operands: [LocalVariable destination, LocalVariable] }) return false;
            if (destination.Type is { } narrow)
                return (Scalars.Contains(narrow.FullName) || narrow.IsEnumType)
                    && NestedFieldAccess.Find(type, storage, 0, (int)TypeSizes.UnboxedSize(narrow, 8), method) is { } first
                    && TrivialConstructorRecovery.SameType(first.Field.FieldType, narrow);
            // untyped yet (SSA): a native load of exactly the first scalar leaf's width
            return i.NativeReadSize is 1 or 2 or 4 or 8 && i.NativeReadSize < size
                && NestedFieldAccess.Find(type, storage, 0, i.NativeReadSize, method) is { } leaf && ChainOffset(leaf) == 0
                && (Scalars.Contains(leaf.Field.FieldType.FullName) || leaf.Field.FieldType.IsEnumType);
        }
        var whole = graph.Instructions.FirstOrDefault(i => i.Operands.Skip(i.IsAssignment ? 1 : 0).Any(o => o is LocalVariable l && ReferenceEquals(l, storage))
            && !FirstLeafRead(i));
        if (whole != null && trace) Console.Error.WriteLine("fold: whole read " + whole);
        bool CallsWithStorage(Block block, int after) => block.Instructions.Skip(after + 1)
            .Any(i => (i.IsCall || i.OpCode == OpCode.IndirectCall) && i.Operands.SelectMany(Mentioned).Any(l => ReferenceEquals(l, storage)));
        var changed = false;
        foreach (var lane in all.Where(l => TryOffset(l, out var o) && o > writer.Offset && o < writer.Offset + size)
                     .GroupBy(l => l.Register.Name))
        {
            var group = new HashSet<LocalVariable>(lane);
            TryOffset(group.First(), out var offset);
            // (versions only copied around may still be untyped: the typed ones decide)
            // (in SSA no version may be typed yet: then the native access width picks the leaf)
            var laneType = group.FirstOrDefault(l => l.Type != null)?.Type;
            if (group.Any(l => l.Type != null && !TrivialConstructorRecovery.SameType(l.Type, laneType!)))
            { if (trace) Console.Error.WriteLine($"fold: lane {lane.Key} type " + laneType); continue; }
            var widths = graph.Instructions.Where(i => i.Operands.Any(o => o is LocalVariable l && group.Contains(l)))
                .Select(i => ReferenceEquals(i.Destination, i.Operands[0]) && i.Operands[0] is LocalVariable d && group.Contains(d) ? i.NativeWriteSize : i.NativeReadSize)
                .Where(w => w > 0).Distinct().ToList();
            var width = laneType != null ? (laneType.IsValueType ? (int)TypeSizes.UnboxedSize(laneType, 8) : 8) : widths.Count == 1 ? widths[0] : 0;
            if (width <= 0 || widths.Any(w => w != width)) { if (trace) Console.Error.WriteLine($"fold: lane {lane.Key} widths"); continue; }
            if (laneType != null && laneType.IsValueType && !laneType.IsEnumType && !Scalars.Contains(laneType.FullName)) continue;
            var delta = offset - writer.Offset;
            if (NestedFieldAccess.Find(type, storage, delta, width, method) is not { } leaf || ChainOffset(leaf) != delta
                || laneType != null && !TrivialConstructorRecovery.SameType(leaf.Field.FieldType, laneType)
                || laneType == null && !(Scalars.Contains(leaf.Field.FieldType.FullName) || leaf.Field.FieldType.IsEnumType || !leaf.Field.FieldType.IsValueType))
            { if (trace) Console.Error.WriteLine($"fold: lane {lane.Key} no leaf"); continue; }
            // (r10 recheck) a lane of a non-public field whose only writes are zero constants (an enumerator's current / index
            // slots cleared before the struct is assigned): left to the per-read writer mapping below. Folding it turned the
            // clear into a write of the private field, which the getter restoration then rebuilt as `t = e.Current; t = null`
            // - a get_Current before the first MoveNext (harmless for BCL struct enumerators, but a call the source never makes,
            // and a throw for an enumerator whose Current checks its state). The reads after the writer calls are mapped all the
            // same; the zero is the initialization's, dead under the struct's own initialization.
            var publicLeaf = true;
            for (var link = leaf; link != null; link = link.Parent)
                if ((link.Field.Attributes & System.Reflection.FieldAttributes.FieldAccessMask) != System.Reflection.FieldAttributes.Public) publicLeaf = false;
            if (!publicLeaf && graph.Instructions.Where(i => i.Operands.Count > 0 && i.Operands[0] is LocalVariable dl && group.Contains(dl)
                        && ReferenceEquals(i.Destination, dl))
                    .All(i => i is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 }] }))
            { if (trace) Console.Error.WriteLine($"fold: lane {lane.Key} non-public, zero only"); continue; }
            var phis = new List<Instruction>();
            // every access: a plain operand read or the destination of a Move; one read after the call
            var plain = true; var readAfter = false;
            foreach (var block in graph.Blocks)
                for (var k = 0; k < block.Instructions.Count && plain; k++)
                {
                    var instruction = block.Instructions[k];
                    // a phi of versions of the lane only: the same memory, gone with the lane
                    if (instruction.OpCode == OpCode.Phi && instruction.Operands.Any(o => o is LocalVariable l && group.Contains(l)))
                    {
                        if (instruction.Operands.All(o => o is LocalVariable l && group.Contains(l))) { phis.Add(instruction); continue; }
                        plain = false; break;
                    }
                    for (var o = 0; o < instruction.Operands.Count; o++)
                    {
                        var operand = instruction.Operands[o];
                        if (operand is LocalVariable direct && group.Contains(direct))
                        {
                            var isDestination = o == 0 && ReferenceEquals(instruction.Destination, direct);
                            if (isDestination && (instruction.OpCode != OpCode.Move || instruction.NativeAddress == 0 && CallsWithStorage(block, k))) { plain = false; break; }
                            if (!isDestination && (block == writer.Block ? k > callIndex
                                    : (dominance ??= new DominatorInfo(graph)).Dominates(writer.Block, block))) readAfter = true;
                        }
                        else if (operand is not LocalVariable && Mentioned(operand).Any(group.Contains)) { plain = false; break; }
                    }
                }
            // a lane written by an out-of-SSA copy (no native address: a phi's copy at a block end, later than the native store)
            // cannot be folded while the struct is read whole somewhere - the whole read could see the lane too early
            if (whole != null && graph.Instructions.Any(i => i.NativeAddress == 0 && i.OpCode == OpCode.Move
                    && i.Operands.Count > 0 && i.Operands[0] is LocalVariable dl && group.Contains(dl))) plain = false;
            if (trace) Console.Error.WriteLine($"fold: lane {lane.Key} plain={plain} readAfter={readAfter}");
            if (!plain || !readAfter) continue;
            foreach (var phi in phis) { phi.OpCode = OpCode.Nop; phi.SetOperands(); }
            foreach (var instruction in graph.Instructions)
                for (var o = 0; o < instruction.Operands.Count; o++)
                    if (instruction.Operands[o] is LocalVariable direct && group.Contains(direct)
                        && NestedFieldAccess.Find(type, storage, delta, width, method) is { } access)
                        instruction.SetOperand(o, access);
            changed = true;
        }
        // (r10 recheck) with the lanes now the struct's fields, a narrow native write of the FIRST leaf through the struct's own
        // slot (`stp s0, s1, [sp]` = pos.x, pos.y with y a lane) is that field too: left a whole-slot write of a float, a later
        // web split made it a Single local whose .y / .z were the folded lanes (LoadObjectCreate_BOX: stfld Vector3.y on a float)
        if (changed)
            foreach (var instruction in graph.Instructions)
            {
                if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable written, LocalVariable value] }
                    || !ReferenceEquals(written, storage) || instruction.NativeWriteSize is not (1 or 2 or 4 or 8)
                    || instruction.NativeWriteSize >= size
                    || NestedFieldAccess.Find(type, storage, 0, instruction.NativeWriteSize, method) is not { } first || ChainOffset(first) != 0
                    || !(Scalars.Contains(first.Field.FieldType.FullName) || first.Field.FieldType.IsEnumType)
                    || value.Type != null && !TrivialConstructorRecovery.SameType(value.Type, first.Field.FieldType)) continue;
                // untyped yet (the SSA run): the register class must be the leaf's - clang reuses the slot for other temporaries
                // (an int boxed for String.Format at a Vector3's slot: GMSCamera.PerformRotate, CreateRoadsignTextureArray)
                var floatLeaf = first.Field.FieldType.FullName is "System.Single" or "System.Double";
                if (value.Type == null && floatLeaf != value.Register.Name.StartsWith("V", StringComparison.Ordinal)) continue;
                if (trace) Console.Error.WriteLine("fold: first leaf write " + instruction);
                instruction.SetOperand(0, first);
            }
        return changed;
    }

    private static long ChainOffset(FieldReference access)
    {
        long total = 0;
        for (var link = access; link != null; link = link.Parent) total += link.Offset;
        return total;
    }

    // Backward walk from the read: every path must meet a by-address writer of the
    // enclosing struct before it meets a definition of the slot (or the entry).
    private static bool KilledOnEveryPath(ISILControlFlowGraph graph,LocalVariable local,Block start,Instruction read,IEnumerable<Instruction> writerCalls)
    {
        var writes = new HashSet<Instruction>(writerCalls,ReferenceEqualityComparer.Instance);
        bool Scan(Block block,int from,out bool stopped)
        {
            stopped = false;
            for (var k = from; k >= 0; k--)
            {
                var candidate = block.Instructions[k];
                if (writes.Contains(candidate)) { stopped = true; return true; }
                if (ReferenceEquals(candidate.Destination,local)) return false;
            }
            return true;
        }
        var at = -1;
        for (var k = 0; k < start.Instructions.Count; k++) if (ReferenceEquals(start.Instructions[k],read)) { at = k; break; }
        if (at < 0 || !Scan(start,at - 1,out var done)) return false;
        if (done) return true;
        var seen = new HashSet<Block>();
        var work = new Stack<Block>(start.Predecessors);
        while (work.Count > 0)
        {
            var block = work.Pop();
            if (!seen.Add(block)) continue;
            if (!Scan(block,block.Instructions.Count - 1,out var stopped)) return false;
            if (stopped) continue;
            if (block.Predecessors.Count == 0) return false;   // reached the entry without a writer
            foreach (var predecessor in block.Predecessors) work.Push(predecessor);
        }
        return true;
    }

    // The slot's type came from a use (op_Equality(Object, Object)); the stored
    // reference is the field's type, an implicit upcast for that use.
    private static bool DerivesFrom(TypeAnalysisContext type,TypeAnalysisContext target)
    {
        if (target.FullName == "System.Object") return true;
        var seen = new HashSet<TypeAnalysisContext>();
        for (var current = type; current != null && seen.Add(current) && seen.Count <= 64; current = current.BaseType)
            if (TrivialConstructorRecovery.SameType(current,target) || current.FullName == target.FullName) return true;
        return false;
    }

    private static bool PointerAdd(Instruction add, LocalVariable slot)
    {
        static bool Integer(TypeAnalysisContext? t) => t?.FullName is "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr"
            or "System.Int32" or "System.UInt32";
        if (add.Operands is not [LocalVariable destination, var left, var right]) return false;
        if (destination.Type != null && !Integer(destination.Type) && destination.Type is not PointerTypeAnalysisContext) return false;
        var other = ReferenceEquals(left, slot) ? right : left;
        return other is Immediate || other is LocalVariable { Type: var t } && Integer(t);
    }

    private static bool TryOffset(LocalVariable local,out int offset)
    {
        offset = 0;
        var name = local.Register.Name;
        if (!name.StartsWith("stack_",StringComparison.Ordinal)) return false;
        var text = name.Substring(6);
        var negative = text.StartsWith("-",StringComparison.Ordinal);
        if (negative) text = text.Substring(1);
        if (!int.TryParse(text,NumberStyles.AllowHexSpecifier,CultureInfo.InvariantCulture,out var value) || value < 0) return false;
        offset = negative ? -value : value;
        return true;
    }
}
