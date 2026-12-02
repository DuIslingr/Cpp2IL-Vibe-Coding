using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Recover a bound virtual delegate from the MethodInfo half of a verified vtable slot.</summary>
public static class VirtualDelegateRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.AppContext.InstructionSet is not NewArmV8InstructionSet
            || !RuntimeMetadataLayout.IsVerifiedProfile(method.AppContext.UnityVersion))
            return 0;
        return Run(method, RuntimeMetadataLayout.For(method));
    }

    internal static int Run(MethodAnalysisContext method, RuntimeMetadataLayout layout)
    {
        if (method.ControlFlowGraph is not { } graph
            || method.AppContext.Binary.PointerSizeBytes != 8 || !layout.IsVerified64) return 0;
        var instructions = graph.Instructions.ToArray();
        var writes = instructions.Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.ToArray());
        var changed = 0;
        foreach (var load in instructions)
        {
            if (load is not { OpCode: OpCode.Move, NativeReadSize: 8,
                    Operands: [LocalVariable { Type.FullName: "System.IntPtr" } pointer,
                        MemoryOperand { Base: LocalVariable { Type: RuntimeClassTypeAnalysisContext klassType } klass,
                            Index: null, Scale: 0 } memory] }
                || !writes.TryGetValue(pointer, out var pointerWrites) || pointerWrites.Length != 1
                || !writes.TryGetValue(klass, out var klassWrites) || klassWrites.Length != 1
                || klassWrites[0] is not { OpCode: OpCode.Move, NativeReadSize: 8,
                    Operands: [_, MemoryOperand { Base: LocalVariable receiver, Addend: 0, Index: null, Scale: 0 }] }
                // The immutable canonical incoming this, or (BDSP gap-classmeta) any other receiver that holds ONE value for the
                // whole method: a parameter never written, or a local with a single definition (it must dominate the class
                // read and the allocation - checked below). Phi/multiply written receivers need a separate timing proof.
                || !(receiver.IsThis && method.ParameterLocals.Contains(receiver) && !writes.ContainsKey(receiver)
                    && TrivialConstructorRecovery.SameType(receiver.Type, method.DeclaringType!)
                    || !receiver.IsThis && method.ParameterLocals.Contains(receiver) && !writes.ContainsKey(receiver)
                    || !receiver.IsThis && !method.ParameterLocals.Contains(receiver)
                        && writes.TryGetValue(receiver, out var receiverWrites) && receiverWrites.Length == 1)
                || receiver.Type is not { IsValueType: false, GenericParameters.Count: 0 } receiverType
                || receiverType is GenericInstanceTypeAnalysisContext
                || !TrivialConstructorRecovery.SameType(receiverType, klassType.RepresentedType)
                || instructions.Any(i => i.Operands.Any(o => AddressEscapes(o, receiver, klass, pointer))))
            {
                Trace(51, load);
                if (TraceOn && load.Operands is [LocalVariable p, MemoryOperand { Base: LocalVariable k }])
                    Console.Error.WriteLine("  at " + load.NativeAddress.ToString("X") + " pointer writes " + (writes.TryGetValue(p, out var pw) ? pw.Length : 0)
                        + ", class writes " + (writes.TryGetValue(k, out var kw) ? string.Join(" | ", kw.Select(w => w.ToString())) : "none")
                        + (kw is [{ Operands: [_, MemoryOperand { Base: LocalVariable r }] }]
                            ? " | receiver " + r + " this " + r.IsThis + " param " + method.ParameterLocals.Contains(r) + " written "
                              + (writes.TryGetValue(r, out var rw) ? string.Join(" ; ", rw.Select(w => w.ToString())) : "no")
                              + " escapes " + instructions.Any(i => i.Operands.Any(o => AddressEscapes(o, r, k, p)))
                            : ""));
                continue;
            }

            var offset = memory.Addend - layout.VTable - 8;
            if (offset < 0 || offset % 16 != 0 || offset / 16 > int.MaxValue) { Trace(54, load); continue; }
            var target = MetadataResolver.ResolveVTableSlot(method.AppContext, receiverType, (int)(offset / 16));
            if (target is not { IsVirtual: true, IsStatic: false, GenericParameters.Count: 0 }
                || target.ReturnType.HasAnyGenericParameters()
                || target.Parameters.Any(p => p.ParameterType.HasAnyGenericParameters())) { Trace(58, load); continue; }

            var consumers = instructions.Where(i => !ReferenceEquals(i, load)
                && i.Operands.Any(o => Uses(o, pointer))).ToArray();
            if (consumers.Length != 1 || consumers[0] is not { OpCode: OpCode.CallVoid,
                    Operands: [MethodAnalysisContext { Name: ".ctor", IsStatic: false,
                        DeclaringType: { IsDelegate: true } delegateType } constructor,
                        LocalVariable delegateObject, LocalVariable boundReceiver, LocalVariable argument] } call
                || !ReferenceEquals(boundReceiver, receiver) || !ReferenceEquals(argument, pointer)
                || delegateObject.Type == null || !TrivialConstructorRecovery.SameType(delegateObject.Type, delegateType)
                || constructor.Parameters.Count != 2
                || constructor.Parameters[0].ParameterType.FullName != "System.Object"
                || constructor.Parameters[1].ParameterType.FullName != "System.IntPtr"
                || !ForwardNullCheckRecovery.DefinitionDominates(graph, klassWrites[0], load)
                || !ForwardNullCheckRecovery.DefinitionDominates(graph, load, call))
            {
                Trace(72, load);
                if (TraceOn) foreach (var consumer in consumers) Console.Error.WriteLine("  consumer: " + consumer);
                continue;
            }
            var invoke = DelegateInvoke(delegateType);
            if (invoke == null || !TrivialConstructorRecovery.SameType(invoke.ReturnType, target.ReturnType)
                || invoke.Parameters.Count != target.Parameters.Count
                || invoke.Parameters.Where((p, i) => !TrivialConstructorRecovery.SameType(
                    p.ParameterType, target.Parameters[i].ParameterType)).Any()) { Trace(77, load); continue; }

            // a receiver computed in the method is evaluated at the allocation: its one definition must come first, and the
            // allocation, class read, slot read and constructor call sit in one block (no loop can redefine it in between)
            if (writes.TryGetValue(receiver, out var receiverDefinitions) && receiverDefinitions is [var receiverDefinition]
                && (!ForwardNullCheckRecovery.DefinitionDominates(graph, receiverDefinition, klassWrites[0])
                    || !writes.TryGetValue(delegateObject, out var allocated) || allocated is not [var newobj]
                    || !ForwardNullCheckRecovery.DefinitionDominates(graph, receiverDefinition, newobj)
                    || !StraightLine(graph, newobj, klassWrites[0], load, call)))
            {
                Trace(86, load);
                if (TraceOn)
                {
                    Console.Error.WriteLine("  receiver def " + receiverDefinition + " | dominates class read "
                        + ForwardNullCheckRecovery.DefinitionDominates(graph, receiverDefinition, klassWrites[0]));
                    if (writes.TryGetValue(delegateObject, out var allocatedTrace))
                        foreach (var a in allocatedTrace) Console.Error.WriteLine("  allocation " + a + " | receiver first "
                            + ForwardNullCheckRecovery.DefinitionDominates(graph, receiverDefinition, a)
                            + " | straight " + StraightLine(graph, a, klassWrites[0], load, call));
                }
                continue;
            }
            if (!writes.TryGetValue(delegateObject, out var allocations) || allocations.Length != 1
                || allocations[0] is not { OpCode: OpCode.Newobj, Operands: [_, TypeAnalysisContext allocatedType] } allocation
                || !TrivialConstructorRecovery.SameType(allocatedType, delegateType)
                || !ForwardNullCheckRecovery.DefinitionDominates(graph, allocation, load)
                || !ForwardNullCheckRecovery.DefinitionDominates(graph, allocation, call)
                || instructions.Any(i => !ReferenceEquals(i, allocation) && !ReferenceEquals(i, call)
                    && i.Operands.Any(o => Uses(o, delegateObject))
                    && !ForwardNullCheckRecovery.DefinitionDominates(graph, call, i))) { Trace(94, load); continue; }

            // Only immutable NONNULL incoming this: virtual lookup is pure and
            // the runtime delegate ctor has exactly its standard bound shape.
            // Fuse at the original allocation, not by passing a future local
            // into IlGenerator's general earlier-allocation constructor fusion.
            allocation.OpCode = OpCode.NewVirtualDelegate;
            allocation.SetOperands(delegateObject, constructor, target, receiver);
            load.OpCode = OpCode.Nop; load.SetOperands();
            call.OpCode = OpCode.Nop; call.SetOperands();
            changed++;
        }
        return changed;
    }

    // the instructions in this order on one straight path: a block, then single-successor blocks each entered only from the
    // one before (an allocation or a call ends its block until MergeCallBlocks) - no loop can run between them
    private static bool StraightLine(Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, params Instruction[] ordered)
    {
        var block = graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(ordered[0]));
        if (block == null) return false;
        var index = block.Instructions.IndexOf(ordered[0]);
        for (var n = 1; n < ordered.Length; n++)
        {
            for (var hops = 0; ; hops++)
            {
                var at = block.Instructions.IndexOf(ordered[n]);
                if (at > index || at >= 0 && at == index && ReferenceEquals(ordered[n], ordered[n - 1])) { index = at; break; }
                // (a null check's edge to a throw does not leave the path)
                if (at >= 0 || hops >= 8 || block.Successors.Where(b => !Throws(b)).ToArray() is not [var next]
                    || next.Predecessors.Count != 1) return false;
                block = next; index = -1;
            }
        }
        return true;
    }

    private static bool Throws(Cpp2IL.Core.Graphs.Block block)
        => block.Instructions.Where(i => i.OpCode != OpCode.Nop).ToArray() is [.., { OpCode: OpCode.Throw }] && block.Successors.Count <= 1;

    // CPP2IL_TRACE_VIRTUAL_DELEGATE=1: why each IntPtr read from a class was not taken (the refusing line)
    private static readonly bool TraceOn = Environment.GetEnvironmentVariable("CPP2IL_TRACE_VIRTUAL_DELEGATE") == "1";
    private static void Trace(int line, Instruction load)
    {
        if (TraceOn && load.Operands is [LocalVariable { Type.FullName: "System.IntPtr" }, MemoryOperand { Base: LocalVariable { Type: RuntimeClassTypeAnalysisContext } }])
            Console.Error.WriteLine("virtual delegate refused L" + line + " at " + load.NativeAddress.ToString("X") + ": " + load);
    }

    private static MethodAnalysisContext? DelegateInvoke(TypeAnalysisContext delegateType)
    {
        // Referenced closed contexts intentionally do not duplicate the owner's
        // Methods collection. Bind its ONE actual Invoke definition using the
        // exact metadata arguments, never infer them from the target method.
        var definition = delegateType is GenericInstanceTypeAnalysisContext closed ? closed.GenericType : delegateType;
        var invokes = definition.Methods.Where(m => m.Name == "Invoke" && !m.IsStatic).ToArray();
        if (invokes.Length != 1 || invokes[0].GenericParameters.Count != 0) return null;
        if (delegateType is not GenericInstanceTypeAnalysisContext generic) return invokes[0];
        if (generic.GenericArguments.Count != definition.GenericParameters.Count
            || generic.GenericArguments.Count == 0 || generic.GenericArguments.Any(t => t.HasAnyGenericParameters())) return null;
        return new ConcreteGenericMethodAnalysisContext(invokes[0], generic.GenericArguments, []);
    }

    private static bool AddressEscapes(IOperand operand, params LocalVariable[] values)
        => operand switch
        {
            // (BDSP gap-classmeta) the address of a field of the object a reference-typed local points to (ldflda for an
            // Interlocked event accessor) does not alias the local itself
            AddressOf { Target: FieldReference { Parent: null, Local: { Type: { IsValueType: false } } owner } field }
                when values.Contains(owner) && !values.Any(v => !ReferenceEquals(v, owner) && Uses(field, v)) => false,
            AddressOf address => values.Any(v => Uses(address.Target, v)),
            MemoryOperand memory => memory.Base != null && AddressEscapes(memory.Base, values)
                || memory.Index != null && AddressEscapes(memory.Index, values),
            _ => false
        };

    private static bool Uses(IOperand operand, LocalVariable value)
        => ReferenceEquals(operand, value) || operand switch
        {
            MemoryOperand memory => memory.Base != null && Uses(memory.Base, value)
                || memory.Index != null && Uses(memory.Index, value),
            AddressOf address => Uses(address.Target, value),
            FieldReference field => ReferenceEquals(field.Local, value)
                || field.Parent != null && Uses(field.Parent, value),
            ArrayAccess access => Uses(access.Array, value) || Uses(access.Index, value),
            ArrayLength length => Uses(length.Array, value),
            _ => false
        };
}
