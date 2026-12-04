using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-misc r2) A generic definition's body is its first instantiation's code; when that is a VALUE-type instantiation
// (PlayerWork.LoadBytes<SaveData> / ToBytes<SaveData>: T is the 1976-byte SaveData in every instance at the address,
// SharedGenericContext.ValueBinding), clang moves T values with libc memcpy(dst, src, sizeof(T)) and passes them to the
// methods of the generic context (Marshal.SizeOf<T>(T), StructureToPtr<T>(T, IntPtr, bool)) through the RGCTX MethodInfo
// as the address of a caller copy (AAPCS64 B.4, > 16 bytes). In IL these are whole T values:
//   memcpy(&tmp, &obj, n)  (obj a by-value T parameter)     -> tmp = obj
//   memcpy(&tmp, obj, n)   (obj a T& parameter)             -> tmp = *obj             (ldobj !!T)
//   memcpy(obj, p, n)      (p = unbox T of an object)       -> *obj = unbox.any T     (stobj !!T)
//   memcpy(&b, &a, n)      (frame copies)                   -> b = a
//   blr [mi] (&b, ..., mi)  mi = methodof(M) of the context -> M(b, ...)
// n must be the bound type's size. All or nothing per method: every use of a frame local that becomes a T must be one of
// these copies or a T argument of such a call (a by-value copy nothing reads afterwards); else nothing changes and the
// "Method not found" marker stays.
public static class GenericValueCopyRecovery
{
    private sealed record Copy(Block Block, Instruction Call, IOperand Destination, IOperand Source);

    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8
            || method.AppContext.InstructionSet is not NewArmV8InstructionSet
            || method is ConcreteGenericMethodAnalysisContext || method.UnderlyingPointer == 0
            || method.GenericParameters.Count == 0 && method.DeclaringType?.GenericParameters.Count is null or 0) return 0;
        var copies = NativeStructCopyRecovery.CopyAddresses();
        if (copies.Count == 0) return 0;
        var calls = graph.Blocks.SelectMany(b => b.Instructions.Select(i => (Block: b, Call: i)))
            .Where(x => x.Call is { OpCode: OpCode.Call or OpCode.CallVoid, Operands: [Immediate target, ..] } && copies.Contains(target.UnsignedValue)).ToList();
        if (calls.Count == 0) return 0;
        var trace = System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_GENERIC_COPY") == "1";
        void Trace(string why) { if (trace) System.Console.Error.WriteLine($"generic-copy {method.FullName}: {why}"); }

        var definitions = new Dictionary<LocalVariable, List<Instruction>>();
        foreach (var i in graph.Instructions)
            if (i.Destination is LocalVariable d) { if (!definitions.TryGetValue(d, out var l)) definitions[d] = l = []; l.Add(i); }
        Instruction? Single(LocalVariable l) => definitions.TryGetValue(l, out var d) && d.Count == 1 ? d[0] : null;
        bool Undefined(LocalVariable l) => !definitions.ContainsKey(l)
            && !graph.Instructions.Any(i => i.Operands.Any(o => o is AddressOf { Target: var t } && ReferenceEquals(t, l)));

        // the bound generic parameter and its size, per copy
        TypeAnalysisContext? Bound(TypeAnalysisContext? type) => SharedGenericContext.ValueBinding(method, type);
        var typed = new Dictionary<LocalVariable, GenericParameterTypeAnalysisContext>();   // frame locals that become T
        var unboxes = new Dictionary<Instruction, (LocalVariable Pointer, Instruction Unbox)>();
        var plan = new List<(Copy Copy, GenericParameterTypeAnalysisContext Type)>();
        var pending = new List<(Block Block, Instruction Call)>(calls);
        for (var grew = true; grew && pending.Count > 0;)
        {
            grew = false;
            foreach (var (block, call) in pending.ToList())
            {
                var first = call.OpCode == OpCode.Call ? 2 : 1;
                if (call.Operands.Count < first + 3 || call.Operands[first + 2] is not Immediate { Value: > 16 and <= 4096 } size) { Trace($"size {call}"); return 0; }
                if (call.OpCode == OpCode.Call && call.Operands[1] is LocalVariable result
                    && graph.Instructions.Any(i => !ReferenceEquals(i, call) && i.Operands.Any(o => Mentions(o, result)))) { Trace($"result used {call}"); return 0; }
                var destination = Side(call.Operands[first], size.Value, false);
                var source = Side(call.Operands[first + 1], size.Value, true);
                var type = destination.Type ?? source.Type;
                if (type == null) continue;   // two untyped frame locals: maybe after another copy types one
                if (destination.Type != null && source.Type != null && !SameParameter(destination.Type, source.Type)) { Trace($"types {call}"); return 0; }
                if (destination.Operand == null && destination.Frame == null || source.Operand == null && source.Frame == null) { Trace($"side {call}"); return 0; }
                if (destination.Frame is { } df && typed.TryGetValue(df, out var dt) && !SameParameter(dt, type)
                    || source.Frame is { } sf0 && typed.TryGetValue(sf0, out var st) && !SameParameter(st, type)) { Trace($"conflict {call}"); return 0; }
                if (destination.Frame is { } df1) typed[df1] = type;
                if (source.Frame is { } sf) typed[sf] = type;
                plan.Add((new Copy(block, call, destination.Operand ?? destination.Frame!, source.Operand ?? source.Frame!), type));
                pending.Remove((block, call));
                grew = true;
            }
        }
        if (pending.Count > 0) { Trace($"untyped copies {pending.Count}"); return 0; }

        // the RGCTX calls that take those locals
        var resolutions = new List<(Instruction Call, MethodAnalysisContext Target, List<IOperand> Arguments)>();
        foreach (var call in graph.Instructions.Where(i => i.OpCode == OpCode.IndirectCall && i.Operands.Any(o => o is AddressOf { Target: LocalVariable l } && typed.ContainsKey(l))))
        {
            if (Resolve(call) is not { } resolved) { Trace($"call {call}"); return 0; }
            resolutions.Add(resolved);
        }
        // every use of a typed frame local: a planned copy, or a by-value argument of a resolved call that nothing reads after
        var planned = new HashSet<Instruction>(plan.Select(p => p.Copy.Call).Concat(resolutions.Select(r => r.Call)), ReferenceEqualityComparer.Instance);
        foreach (var local in typed.Keys)
        {
            if (local.Type != null || method.ParameterLocals.Contains(local) || !method.Locals.Contains(local)) { Trace($"frame local {local}"); return 0; }
            if (graph.Instructions.Any(i => !planned.Contains(i) && i.Operands.Any(o => Mentions(o, local)))) { Trace($"other use of {local}"); return 0; }
            // a local handed to a call is that call's copy: written by one copy, read by nothing but that call
            var passedTo = resolutions.Where(r => r.Arguments.Any(a => ReferenceEquals(a, local))).ToList();
            if (passedTo.Count > 1 || passedTo.Count == 1 && plan.Any(p => p.Copy.Source is var s && ReferenceEquals(s, local))) { Trace($"copy {local} read again"); return 0; }
        }

        // rewrite
        foreach (var (local, type) in typed) local.Type = type;
        foreach (var (copy, type) in plan)
        {
            var source = copy.Source;
            if (source is LocalVariable pointer && unboxes.TryGetValue(copy.Call, out var unbox))
            {
                var value = new LocalVariable($"unboxed_{copy.Call.Index}", new Register(null, $"unboxed_{copy.Call.Index}"), type);
                method.Locals.Add(value);
                unbox.Unbox.OpCode = OpCode.UnboxAny;
                unbox.Unbox.SetOperands(value, type, unbox.Unbox.Operands[2]);
                source = value;
            }
            copy.Call.OpCode = OpCode.Move;
            copy.Call.SetOperands(copy.Destination, source);
            copy.Call.NativeReadSize = copy.Call.NativeWriteSize = 0;
            copy.Call.ImplicitDefinition = null;
            copy.Block.CalculateBlockType();
        }
        foreach (var (call, target, arguments) in resolutions)
        {
            var operands = new List<IOperand> { target };
            if (!target.IsVoid)
            {
                var result = (LocalVariable)call.Operands[1];
                result.Type = target.ReturnType;
                operands.Add(result);
            }
            operands.AddRange(arguments);
            call.SetOperands(operands);
            call.OpCode = target.IsVoid ? OpCode.CallVoid : OpCode.Call;
        }
        foreach (var block in graph.Blocks) block.CalculateBlockType();
        DeadCodeEliminator.Run(method);
        Trace($"rewrote {plan.Count} copies, {resolutions.Count} calls");
        return plan.Count + resolutions.Count;

        // one side of a copy: (the operand it is in IL, or the frame local that becomes T; the bound parameter when known)
        (IOperand? Operand, LocalVariable? Frame, GenericParameterTypeAnalysisContext? Type) Side(IOperand operand, long size, bool isSource)
        {
            GenericParameterTypeAnalysisContext? Fits(TypeAnalysisContext? type)
                => type is GenericParameterTypeAnalysisContext parameter && Bound(parameter) is { } bound
                   && TypeSizes.UnboxedSize(bound, 8) == size ? parameter : null;
            switch (operand)
            {
                case AddressOf { Target: LocalVariable frame } when frame.Type == null && !method.ParameterLocals.Contains(frame):
                    return (null, frame, typed.TryGetValue(frame, out var known) ? known : null);
                // a by-value T parameter (> 16 bytes: the register is the address of the caller's copy) - the parameter
                case LocalVariable parameter when method.ParameterLocals.Contains(parameter) && !parameter.IsThis
                    && Fits(parameter.Type) is { } own && Undefined(parameter):
                    return (parameter, null, own);
                // a T& parameter: *obj
                case LocalVariable reference when method.ParameterLocals.Contains(reference) && !reference.IsThis
                    && reference.Type is ByRefTypeAnalysisContext { ElementType: var element } && Fits(element) is { } referent && Undefined(reference):
                    return (new MemoryOperand(reference), null, referent);
                // the unboxed data of an object, read whole right after the unbox
                case LocalVariable pointer when isSource && Single(pointer) is { OpCode: OpCode.Unbox, Operands: [_, TypeAnalysisContext unboxed, _] } unbox
                    && Fits(unboxed) is { } boxedType:
                {
                    var copy = calls.Where(c => c.Call.Operands.Skip(c.Call.OpCode == OpCode.Call ? 3 : 2).Take(1).Any(o => ReferenceEquals(o, pointer))).ToList();
                    if (copy is not [var only] || !Adjacent(unbox, only.Call)
                        || graph.Instructions.Count(i => i.Operands.Any(o => Mentions(o, pointer))) != 2) return (null, null, null);
                    unboxes[only.Call] = (pointer, unbox);
                    return (pointer, null, boxedType);
                }
                default:
                    return (null, null, null);
            }
        }

        // unbox and copy in one block with nothing between them that calls or writes memory
        bool Adjacent(Instruction unbox, Instruction copy)
        {
            var block = graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(unbox));
            if (block == null || !block.Instructions.Contains(copy)) return false;
            var from = block.Instructions.IndexOf(unbox); var to = block.Instructions.IndexOf(copy);
            return from < to && block.Instructions.Skip(from + 1).Take(to - from - 1)
                .All(i => i.OpCode == OpCode.Nop || i.OpCode == OpCode.Move && i.Destination is LocalVariable && !i.Sources.Any(o => o is MemoryOperand));
        }

        // blr [mi] with mi = methodof(M), M's hidden MethodInfo after its arguments: M(arguments), T arguments by value
        (Instruction, MethodAnalysisContext, List<IOperand>)? Resolve(Instruction call)
        {
            if (call.Operands.Count != 18 || call.Operands[0] is not LocalVariable pointer
                || Single(pointer) is not { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: LocalVariable info, Index: null, Scale: 0, Addend: 0 }] }
                || Info(info) is not { RepresentedMethod: { } target }
                || !target.IsStatic || target.GenericParameters.Count > 0 && target is not ConcreteGenericMethodAnalysisContext) return null;
            var arguments = new List<IOperand>();
            var next = 0;
            foreach (var parameter in target.Parameters)
            {
                var type = parameter.ParameterType;
                if (next > 6 || BaseCallingConventionResolver.IsFloatingPoint(type)) return null;
                var operand = call.Operands[2 + next++];
                if (type is GenericParameterTypeAnalysisContext generic)
                {
                    if (Bound(generic) is not { } bound || !NativeIndirectValueArgumentRecovery.IsIndirectAggregate(bound)
                        || operand is not AddressOf { Target: LocalVariable copy } || !typed.TryGetValue(copy, out var copyType)
                        || !SameParameter(copyType, generic)) return null;
                    arguments.Add(copy);
                }
                else if (!type.IsValueType && type is not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext) && !type.HasAnyGenericParameters()
                         || MethodInfoTailRecovery.IsSupportedWordValue(type))
                {
                    if (operand is not (LocalVariable { Type: not null } or Immediate)) return null;
                    arguments.Add(operand);
                }
                else return null;
            }
            // the hidden MethodInfo: the very method called
            if (next > 7 || Info(call.Operands[2 + next]) is not { } hidden || !MethodInfoTailRecovery.SameMethod(hidden.RepresentedMethod, target)) return null;
            if (target.IsVoid)
            {
                if (call.Operands[1] is LocalVariable unused && graph.Instructions.Any(i => !ReferenceEquals(i, call) && i.Operands.Any(o => Mentions(o, unused)))) return null;
            }
            else if (call.Operands[1] is not LocalVariable { Register.Name: "X0" } || target.ReturnType is GenericParameterTypeAnalysisContext
                     || target.ReturnType.IsValueType && !MethodInfoTailRecovery.IsSupportedWordValue(target.ReturnType)
                     || method.AppContext.InstructionSet.CallingConventionResolver?.ReturnRegister(target).Name != "X0") return null;
            return (call, target, arguments);
        }

        RuntimeMethodInfoAnalysisContext? Info(IOperand operand) => operand switch
        {
            RuntimeMethodInfoAnalysisContext i => i,
            LocalVariable { Type: RuntimeMethodInfoAnalysisContext i } => i,
            LocalVariable l when Single(l) is { OpCode: OpCode.Move, Operands: [_, RuntimeMethodInfoAnalysisContext i] } => i,
            _ => null,
        };
    }

    private static bool SameParameter(TypeAnalysisContext a, TypeAnalysisContext b)
        => ReferenceEquals(a, b) || a is GenericParameterTypeAnalysisContext pa && b is GenericParameterTypeAnalysisContext pb
            && ReferenceEquals(pa.Owner, pb.Owner) && pa.Index == pb.Index && pa.Type == pb.Type;

    private static bool Mentions(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        AddressOf a => Mentions(a.Target, local),
        MemoryOperand m => m.Base is { } b && Mentions(b, local) || m.Index is { } x && Mentions(x, local),
        FieldReference f => ReferenceEquals(f.Local, local),
        _ => false,
    };
}
