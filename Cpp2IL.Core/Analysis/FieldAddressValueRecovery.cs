using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) A field ADDRESS kept as a value: `ref SaveBoxData GetBoxData() => ref instance._saveData.boxData`
// (add x0, x0, #0x70; ret), or `ref float a = cond ? ref this.f : ref path.g; x = a` (two adds, a csel, one load).
// After SSA they are `A = obj + off` locals, merged by copies, read/written through [A]. When every value in such a
// copy-connected set is an exact field start of a reference-type object (one field type for all), and every use is a
// full-width load/store through it, another member of the set, or the method's `ref` return, the adds become
// `A = &obj.field` (ldflda) and the set is typed `ref T`. Anything else leaves the arithmetic as it was.
public static class FieldAddressValueRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var defs = graph.Instructions.Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.ToList());
        // field address candidates
        var adds = new Dictionary<LocalVariable, (Instruction Add, FieldReference Field)>();
        foreach (var (local, list) in defs)
        {
            if (list is not [{ OpCode: OpCode.Add, NativeArithmeticSize: 8, Operands: [_, LocalVariable root, Immediate { Value: > 0 and <= int.MaxValue } offset] } add]
                || root.Type is not { IsValueType: false } owner || owner is SzArrayTypeAnalysisContext or ByRefTypeAnalysisContext
                    or PointerTypeAnalysisContext or RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext
                || owner.HasAnyGenericParameters()
                || defs.TryGetValue(root, out var rootDefs) && rootDefs.Count != 1) continue;
            // already typed `ref T` (a ref return): the (possibly nested) field of exactly T at that offset
            var field = local.Type is ByRefTypeAnalysisContext { ElementType: { } wanted }
                && NestedFieldAccess.FindAddress(owner, root, offset.Value, (int)(wanted.IsValueType ? TypeSizes.UnboxedSize(wanted, 8) : 8), method) is { } nested
                && TrivialConstructorRecovery.SameType(nested.Field.FieldType, wanted)
                ? nested : FieldAt(owner, root, offset.Value, method);
            if (field != null) adds[local] = (add, field);
        }
        if (adds.Count == 0) return 0;
        // copy-connected sets: a member is a candidate, or a local whose every definition copies a member
        var members = new HashSet<LocalVariable>(adds.Keys);
        bool grew;
        do
        {
            grew = false;
            foreach (var (local, list) in defs)
                if (!members.Contains(local) && list.All(d => d is { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, LocalVariable source] } && members.Contains(source)))
                { members.Add(local); grew = true; }
        } while (grew);
        // union-find over copies
        var parent = members.ToDictionary(m => m, m => m);
        LocalVariable Find(LocalVariable x) { while (!ReferenceEquals(parent[x], x)) x = parent[x] = parent[parent[x]]; return x; }
        foreach (var local in members.Where(m => !adds.ContainsKey(m)))
            foreach (var d in defs[local]) parent[Find(local)] = Find((LocalVariable)d.Operands[1]);
        var count = 0;
        foreach (var set in members.GroupBy(Find))
        {
            var sources = set.Where(adds.ContainsKey).Select(m => adds[m].Field).ToList();
            if (sources.Count == 0) continue;
            var fieldType = sources[0].Field.FieldType;
            if (sources.Any(f => !TrivialConstructorRecovery.SameType(f.Field.FieldType, fieldType))) continue;
            var size = fieldType.IsValueType ? TypeSizes.UnboxedSize(fieldType, 8) : 8;
            var byref = new ByRefTypeAnalysisContext(fieldType);
            var setMembers = set.ToHashSet();
            if (!graph.Instructions.All(i => UsesAllowed(i, setMembers, size, method, fieldType))) continue;
            foreach (var local in setMembers)
            {
                if (adds.TryGetValue(local, out var candidate))
                {
                    candidate.Add.OpCode = OpCode.Move;
                    candidate.Add.SetOperands(local, new AddressOf(candidate.Field));
                    candidate.Add.NativeArithmeticSize = 0;
                }
                local.Type = byref;
            }
            count++;
        }
        return count;
    }

    // the one instance field of the object (or a base class) that starts exactly at offset
    private static FieldReference? FieldAt(TypeAnalysisContext owner, LocalVariable root, long offset, MethodAnalysisContext method)
    {
        FieldAnalysisContext? found = null;
        for (var type = owner; type != null; type = type.BaseType)
        {
            if (type is GenericInstanceTypeAnalysisContext || type.HasAnyGenericParameters()) return null;
            foreach (var field in type.Fields)
            {
                if (field.IsStatic || (field.Attributes & System.Reflection.FieldAttributes.Literal) != 0 || field.Offset != offset) continue;
                if (found != null) return null;
                found = field;
            }
        }
        return found == null ? null : new FieldReference(found, root, (int)offset);
    }

    private static bool UsesAllowed(Instruction instruction, HashSet<LocalVariable> set, long size, MethodAnalysisContext method, TypeAnalysisContext fieldType)
    {
        for (var slot = 0; slot < instruction.Operands.Count; slot++)
        {
            var operand = instruction.Operands[slot];
            bool Mentions(IOperand? o) => o is LocalVariable l && set.Contains(l)
                || o is MemoryOperand m && (Mentions(m.Base) || Mentions(m.Index))
                || o is FieldReference f && set.Contains(f.Local)
                || o is AddressOf a && Mentions(a.Target) || o is ArrayAccess aa && (Mentions(aa.Array) || Mentions(aa.Index));
            if (!Mentions(operand)) continue;
            // the definition of a member (add or copy) is checked by the caller
            if (slot == 0 && instruction.Destination is LocalVariable d && set.Contains(d)) continue;
            if (instruction.OpCode == OpCode.Add && slot == 0) continue;
            if (instruction is { OpCode: OpCode.Move } && slot == 1 && operand is LocalVariable && instruction.Operands[0] is LocalVariable target && set.Contains(target)) continue;
            // [member] full-width load or store
            if (instruction.OpCode == OpCode.Move && operand is MemoryOperand { Base: LocalVariable, Index: null, Scale: 0, Addend: 0 }
                && (slot == 1 ? instruction.NativeReadSize : instruction.NativeWriteSize) is var width && (width == size || width == 0 && size == 8)) continue;
            // the receiver of an instance method of the field's own value type (struct calls take `ref this`: ldflda; call),
            // or a ref/in argument of exactly that type
            if (instruction.OpCode is OpCode.Call or OpCode.CallVoid && instruction.Operands[0] is MethodAnalysisContext callee
                && operand is LocalVariable && fieldType.IsValueType)
            {
                var first = instruction.OpCode == OpCode.Call ? 2 : 1;
                var ordinal = slot - first - (callee.IsStatic ? 0 : 1);
                if (!callee.IsStatic && slot == first && TrivialConstructorRecovery.SameType(callee.DeclaringType, fieldType)) continue;
                if (ordinal >= 0 && ordinal < callee.Parameters.Count
                    && callee.Parameters[ordinal].ParameterType is ByRefTypeAnalysisContext { ElementType: { } byRefParam }
                    && TrivialConstructorRecovery.SameType(byRefParam, fieldType)) continue;
            }
            // the method's ref return
            if (instruction.OpCode == OpCode.Return && operand is LocalVariable
                && method.ReturnType is ByRefTypeAnalysisContext { ElementType: { } returned } && TrivialConstructorRecovery.SameType(returned, fieldType)) continue;
            return false;
        }
        return true;
    }
}
