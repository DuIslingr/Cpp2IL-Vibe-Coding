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

    public static bool Run(MethodAnalysisContext method)
    {
        var graph = method.ControlFlowGraph!;
        var definitions = new HashSet<LocalVariable>(graph.Instructions.Select(i=>i.Destination).OfType<LocalVariable>());
        var writers = new List<Writer>();
        // (BDSP fork) in SSA (the early run) the address reaches the call through a register copy: r = &S; call(r)
        var addressCopies = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .Where(g => g.Count() == 1 && g.Single() is { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: LocalVariable }] })
            .ToDictionary(g => g.Key, g => (AddressOf)g.Single().Operands[1]);
        IOperand Address(IOperand operand) => operand is LocalVariable copy && addressCopies.TryGetValue(copy, out var address) ? address : operand;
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
                    if (local.Type == null || !reference && !Scalars.Contains(local.Type.FullName) && !local.Type.IsEnumType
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
                    matches.Add(access ?? new(field,writer.Storage,delta));
            }
            if (trace) Console.Error.WriteLine("read " + instruction + " slot " + local + " defined=" + defined + " matches=" + matches.Count);
            if (matches.Count != 1) continue;
            instruction.SetOperand(i,matches[0]); changed = true;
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
