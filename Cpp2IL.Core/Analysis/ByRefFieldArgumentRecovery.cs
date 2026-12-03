using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Analysis;

// ADD object, exact field offset is an address, not a field value or a local
// temporary. Recover only known ref/out parameters and unambiguous complete
// metadata fields. Keep the native address computation and original call order.
public static class ByRefFieldArgumentRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not {} graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var instructions = graph.Instructions.ToArray();
        if (!instructions.Any(i => i.OpCode == OpCode.Add && i.NativeArithmeticSize == 8)) return 0;
        var writes = instructions.Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.ToArray());
        var dominance = new DominatorInfo(graph);
        var singles = writes.Where(p => p.Value.Length == 1).ToDictionary(p => p.Key, p => p.Value[0]);
        bool Before(Instruction definition, Instruction use)
        {
            var a = graph.Blocks.Single(b => b.Instructions.Contains(definition));
            var b = graph.Blocks.Single(b => b.Instructions.Contains(use));
            return ReferenceEquals(a, b) ? a.Instructions.IndexOf(definition) < a.Instructions.IndexOf(use) : dominance.Dominates(a, b);
        }
        var changes = 0;
        var trace = System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_BYREF_RVAS")?.Split(',')
            .Any(r => string.Equals(r.Trim(), method.UnderlyingPointer.ToString("X"), System.StringComparison.OrdinalIgnoreCase)) == true;
        foreach (var call in instructions)
        {
            if (call.OpCode is not (OpCode.Call or OpCode.CallVoid)
                || call.Operands.FirstOrDefault() is not MethodAnalysisContext callee) continue;
            var first = (call.OpCode == OpCode.CallVoid ? 1 : 2) + (callee.IsStatic ? 0 : 1);
            // (BDSP fork) parameter -1: a struct method's receiver is a reference to the struct as well (StatueItemData.ToSaveData:
            // this+0xC passed to Vector2Int.get_x is &this.pos, not a Vector2Int local holding an address)
            for (var parameter = callee.IsStatic || callee.DeclaringType is not { IsValueType: true } ? 0 : -1;
                 parameter < callee.Parameters.Count && first + parameter < call.Operands.Count; parameter++)
            {
                var parameterType = parameter < 0 ? new ByRefTypeAnalysisContext(callee.DeclaringType!)
                    : callee.Parameters[parameter].ParameterType;
                if (trace) System.Console.Error.WriteLine($"BYREF {call.Index} p{parameter} {callee.GetType().Name} {parameterType} arg={call.Operands[first + parameter]}");
                if (parameterType is not ByRefTypeAnalysisContext {ElementType: {} element}
                    || element.HasAnyGenericParameters()
                    || call.Operands[first + parameter] is not LocalVariable pointer
                    || !writes.TryGetValue(pointer, out var addressWrites) || addressWrites.Length != 1
                    || SsaFieldAddressRecovery.Flatten(addressWrites[0], singles) is not {OpCode: OpCode.Add, NativeArithmeticSize: 8,
                        Operands: [_, LocalVariable {Type: {} rootType} root, Immediate {Value: >= 0} offset] }
                    || !Before(addressWrites[0], call)) { if (trace) System.Console.Error.WriteLine("  gate shape"); continue; }
                var address = addressWrites[0];
                var owner = rootType is ByRefTypeAnalysisContext {ElementType: {IsValueType: true} value} ? value : rootType;
                // (BDSP fork) a struct method's own `this` is a reference to the struct, typed as the struct itself
                var structThis = root.IsThis && ReferenceEquals(owner, rootType) && owner.IsValueType && !owner.IsEnumType;
                if (owner.HasAnyGenericParameters()
                    || (ReferenceEquals(owner, rootType) && !structThis && (owner.IsValueType || owner.Type is not
                        (Il2CppTypeEnum.IL2CPP_TYPE_CLASS or Il2CppTypeEnum.IL2CPP_TYPE_GENERICINST or Il2CppTypeEnum.IL2CPP_TYPE_STRING)))) { if (trace) System.Console.Error.WriteLine("  gate owner"); continue; }
                if (instructions.Any(i => i.ImplicitDefinition != null
                    && (Equals(i.ImplicitDefinition, root.Register) || Equals(i.ImplicitDefinition, pointer.Register)))) { if (trace) System.Console.Error.WriteLine("  gate implicit"); continue; }
                if (writes.TryGetValue(root, out var rootWrites))
                {
                    if (rootWrites.Length != 1 || method.ParameterLocals.Contains(root) || !Before(rootWrites[0], address)) { if (trace) System.Console.Error.WriteLine("  gate rootwrites"); continue; }
                }
                else if (!method.ParameterLocals.Contains(root)) { if (trace) System.Console.Error.WriteLine("  gate rootparam"); continue; }
                var referenceSlot = !element.IsValueType && element.Type is
                    Il2CppTypeEnum.IL2CPP_TYPE_CLASS or Il2CppTypeEnum.IL2CPP_TYPE_STRING or Il2CppTypeEnum.IL2CPP_TYPE_OBJECT
                    or Il2CppTypeEnum.IL2CPP_TYPE_SZARRAY or Il2CppTypeEnum.IL2CPP_TYPE_ARRAY or Il2CppTypeEnum.IL2CPP_TYPE_GENERICINST;
                // (BDSP fork) a pointer slot (ref SEND_DATA_BUFFER* p: SEND_DATA_BUFFER.GetSerialNumber(in m_buffer)) is 8 bytes too
                var size = element.IsValueType ? TypeSizes.UnboxedSize(element, 8) : referenceSlot || element is PointerTypeAnalysisContext ? 8 : 0;
                if (size <= 0 || size > int.MaxValue) { if (trace) System.Console.Error.WriteLine("  gate size"); continue; }
                var field = NestedFieldAccess.FindAddress(owner, root, offset.Value, (int)size, method);
                // (gap-dispatch r5) a field of a DERIVED class reached through a reference of the base type after an isinst of that
                // class succeeded (`if (this is BOTrainer) ((BOTrainer)this).Entity`: GetComponentThis(this, ref _battlePlayerEntity)
                // inlined as this + 0xF0): the field of the isinst result, the same object, where only that success edge leads
                if (field == null && !owner.IsValueType && ReferenceEquals(owner, rootType)
                    && GuardingIsInst(graph, dominance, root, call) is { } narrowed)
                    field = NestedFieldAccess.FindAddress(narrowed.Type!, narrowed, offset.Value, (int)size, method);
                if (field == null || !SameSlotType(field.Field.FieldType, element)) { if (trace) System.Console.Error.WriteLine($"  gate field {field?.Field.FieldType} vs {element}"); continue; }
                // (BDSP fork) an `in` parameter only reads through the reference: C# passes a readonly field's own address
                // (BattleEnv.CopyFrom(in m_pSrcBattleEnv)), as the native code does
                var readOnlyParameter = parameter >= 0
                    && (callee.Parameters[parameter].Attributes & (ParameterAttributes.In | ParameterAttributes.Out)) == ParameterAttributes.In;
                var writable = true;
                for (var part = field; part != null; part = part.Parent)
                    writable &= (part.Field.Attributes & FieldAttributes.InitOnly) == 0;
                if (!writable && !readOnlyParameter) { if (trace) System.Console.Error.WriteLine("  gate readonly"); continue; }
                call.SetOperand(first + parameter, new AddressOf(field));
                changes++;
            }
        }
        return changes;
    }

    // `r = isinst T, root; if (r != null) { ... use ... }`: r (one definition, of a class deriving from root's type) when the use's
    // block is dominated by the success successor of that test, which only the test block enters; root is never written again
    internal static LocalVariable? GuardingIsInst(ISILControlFlowGraph graph, DominatorInfo dominance, LocalVariable root, Instruction use)
    {
        var useBlock = graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(use));
        if (useBlock == null || root.Type is not { IsValueType: false } rootType) return null;
        var rootWrites = graph.Instructions.Where(i => ReferenceEquals(i.Destination, root)).ToList();
        LocalVariable? found = null;
        foreach (var guard in graph.Blocks)
        {
            var body = guard.Instructions.Where(i => i.OpCode != OpCode.Nop).ToList();
            var cast = body.FirstOrDefault(i => i is { OpCode: OpCode.IsInst, Operands: [LocalVariable, TypeAnalysisContext, LocalVariable source] }
                && ReferenceEquals(source, root));
            if (cast is not { Operands: [LocalVariable result, TypeAnalysisContext target, _] } || result.Type == null
                || !TrivialConstructorRecovery.SameType(result.Type, target) || target.IsValueType || target.IsInterface
                || !Derives(target, rootType)
                || graph.Instructions.Count(i => ReferenceEquals(i.Destination, result)) != 1
                || body.LastOrDefault() is not { OpCode: OpCode.ConditionalJump, Operands: [Block taken, LocalVariable condition] }
                || guard.Successors.Count != 2 || guard.Successors.Distinct().Count() != 2 || !guard.Successors.Contains(taken)) continue;
            // the condition: (r != 0) jumps to success, (r == 0) jumps away; one Not flips it
            var flip = false;
            var tested = condition;
            var tests = body.Where(i => ReferenceEquals(i.Destination, condition)).ToList();
            if (tests is [{ OpCode: OpCode.Not, Operands: [_, LocalVariable negated] }])
            { flip = true; tested = negated; tests = body.Where(i => ReferenceEquals(i.Destination, negated)).ToList(); }
            bool nonNullJumps;
            if (tests is [{ OpCode: OpCode.CheckNotEqual, Operands: [_, var a, Immediate { Value: 0 }] }] && ReferenceEquals(a, result)) nonNullJumps = true;
            else if (tests is [{ OpCode: OpCode.CheckEqual, Operands: [_, var b, Immediate { Value: 0 }] }] && ReferenceEquals(b, result)) nonNullJumps = false;
            else continue;
            if (graph.Instructions.Count(i => ReferenceEquals(i.Destination, tested)) != 1
                || graph.Instructions.Count(i => ReferenceEquals(i.Destination, condition)) != 1) continue;
            var success = nonNullJumps != flip ? taken : guard.Successors.Single(b => !ReferenceEquals(b, taken));
            if (success.Predecessors.Count != 1 || !ReferenceEquals(success.Predecessors[0], guard)
                || !ReferenceEquals(success, useBlock) && !dominance.Dominates(success, useBlock)) continue;
            // root unchanged since the cast: a parameter never written, or one definition dominating the guard
            if (rootWrites.Count > 1) continue;
            if (rootWrites.Count == 1)
            {
                var home = graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(rootWrites[0]));
                if (home == null || ReferenceEquals(home, guard) && home.Instructions.IndexOf(rootWrites[0]) > home.Instructions.IndexOf(cast)
                    || !ReferenceEquals(home, guard) && !dominance.Dominates(home, guard)) continue;
            }
            if (found != null && !ReferenceEquals(found, result)) return null;
            found = result;
        }
        return found;
    }

    private static bool Derives(TypeAnalysisContext derived, TypeAnalysisContext baseType)
    {
        for (var t = derived.BaseType; t != null; t = t.BaseType)
            if (TrivialConstructorRecovery.SameType(t is GenericInstanceTypeAnalysisContext g ? g.GenericType : t, baseType)) return true;
        return false;
    }

    // the field's declared type is the parameter's referent: the same context, an equal generic instance (an inherited field
    // of a generic base is a fresh concrete context), or pointers to the same type
    private static bool SameSlotType(TypeAnalysisContext fieldType, TypeAnalysisContext element)
        => TrivialConstructorRecovery.SameType(fieldType, element)
           || fieldType is PointerTypeAnalysisContext { ElementType: { } a } && element is PointerTypeAnalysisContext { ElementType: { } b }
              && SameSlotType(a, b);
}
