using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) IL2CPP inlines a delegate constructor: d = alloc(D); d.method = M (MethodInfo); d.method_ptr = M->methodPointer;
// d.m_target = target. CoreCLR's Delegate has none of those fields ("the player has no field System.Delegate.method"). With
// the allocation, a constant method and a target available at the allocation (this, a parameter, null or a local defined
// before it), the stores become the delegate's (object, IntPtr) constructor call, which the IL fuses into
// `ldarg target; ldftn M; newobj D::.ctor`. Only on a straight path, and only those three fields.
public static class DelegateConstructionRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var count = 0; var virtualSlots = 0;
        foreach (var block in graph.Blocks.ToList())
        foreach (var allocation in block.Instructions.ToArray())
        {
            if (allocation is not { OpCode: OpCode.Newobj, Operands: [LocalVariable created, TypeAnalysisContext { IsDelegate: true } delegateType] }
                || IlGenerator.FindConstructorCall(method, allocation) != null) continue;
            var constructor = delegateType.Methods.FirstOrDefault(m => m.Name == ".ctor" && !m.IsStatic && m.Parameters.Count == 2
                && m.Parameters[0].ParameterType.FullName == "System.Object" && m.Parameters[1].ParameterType.FullName == "System.IntPtr");
            if (constructor == null) continue;
            // the straight path after the allocation: this block, then single-successor / single-predecessor blocks
            var stores = new List<(Block Block, Instruction Store, string Field)>();
            IOperand? target = null; RuntimeMethodInfoAnalysisContext? function = null; LocalVariable? slotMethod = null;
            var current = block; var index = block.Instructions.IndexOf(allocation) + 1; var ok = true; var done = false;
            for (var hops = 0; hops < 4 && !done && ok; hops++)
            {
                for (; index < current.Instructions.Count; index++)
                {
                    var i = current.Instructions[index];
                    if (i is { OpCode: OpCode.Move, Operands: [FieldReference { Local: var owner, Field.Name: var name } , var value] } && ReferenceEquals(owner, created)
                        && name is "method" or "method_ptr" or "m_target")
                    {
                        stores.Add((current, i, name));
                        if (name == "method") { function = value as RuntimeMethodInfoAnalysisContext; slotMethod = value as LocalVariable; }
                        if (name == "m_target") target = value;
                        if (stores.Count == 3) { done = true; break; }
                        continue;
                    }
                    if (i.Operands.Any(o => Mentions(o, created))) { ok = false; break; }
                }
                if (done || !ok) break;
                // (BDSP gap-classmeta) the target's null check (`if (this == null)` throw) on the way does not leave the path
                if (current.Successors.Where(b => !(b.Instructions.Where(x => x.OpCode != OpCode.Nop).ToArray() is [.., { OpCode: OpCode.Throw }]
                        && b.Successors.Count <= 1)).ToArray() is not [var next] || next.Predecessors.Count != 1) { ok = false; break; }
                current = next; index = 0;
            }
            // (BDSP gap-classmeta) the MethodInfo read from a vtable slot of the target's class (a virtual method: `new D(obj.M)`
            // with M virtual): the (object, IntPtr) constructor call with that pointer, which VirtualDelegateRecovery (run again
            // below) turns into ldvirtftn when it proves the slot - otherwise the raw class read stays and the body is refused
            var slotPointer = function == null && slotMethod is { Type.FullName: "System.IntPtr" }
                && graph.Instructions.Where(i => ReferenceEquals(i.Destination, slotMethod)).ToList() is [{ OpCode: OpCode.Move, NativeReadSize: 8,
                    Operands: [_, MemoryOperand { Base: LocalVariable { Type: RuntimeClassTypeAnalysisContext }, Index: null }] }];
            if (!ok || !done || function == null && !slotPointer || target == null || stores.Select(s => s.Field).Distinct().Count() != 3) continue;
            // the target must exist at the allocation
            if (target is LocalVariable t && !t.IsThis && !method.ParameterLocals.Contains(t))
            {
                var definitions = graph.Instructions.Where(i => ReferenceEquals(i.Destination, t)).ToList();
                if (definitions is not [var def] || graph.Blocks.First(b => b.Instructions.Contains(def)) != block
                    || block.Instructions.IndexOf(def) > block.Instructions.IndexOf(allocation)) continue;
            }
            else if (target is not (LocalVariable or Immediate { Value: 0 })) continue;
            var last = stores[^1];
            var call = new Instruction(last.Store.Index, OpCode.CallVoid, constructor, created, target, (IOperand?)function ?? slotMethod!);
            if (function == null) virtualSlots++;
            last.Block.Instructions.Insert(last.Block.Instructions.IndexOf(last.Store) + 1, call);
            // (BDSP gap-classmeta) the code pointer read out of a vtable slot's MethodInfo for method_ptr (`ldr x9, [x8]`) has no
            // other use once its store is gone: drop it, so the slot read feeds the constructor alone
            Instruction? pointerRead = null;
            if (function == null && stores.FirstOrDefault(s => s.Field == "method_ptr").Store?.Operands is [_, LocalVariable codePointer]
                && graph.Instructions.Where(i => ReferenceEquals(i.Destination, codePointer)).ToList() is [{ OpCode: OpCode.Move, Operands: [_, var readFrom] } read]
                && (readFrom is FieldReference { Local: var viaField } && ReferenceEquals(viaField, slotMethod)
                    || readFrom is MemoryOperand { Base: LocalVariable viaMemory } && ReferenceEquals(viaMemory, slotMethod))
                && graph.Instructions.Count(i => i.Operands.Any(o => Mentions(o, codePointer))) == 2)
                pointerRead = read;
            foreach (var (_, store, _) in stores) { store.OpCode = OpCode.Nop; store.SetOperands(); }
            if (pointerRead != null) { pointerRead.OpCode = OpCode.Nop; pointerRead.SetOperands(); }
            count++;
        }
        if (count > 0) DeadCodeEliminator.Run(method);
        // (the fused delegate leaves the receiver's class read without a use)
        if (virtualSlots > 0 && VirtualDelegateRecovery.Run(method) > 0) DeadCodeEliminator.Run(method);
        return count;
    }

    private static bool Mentions(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        MemoryOperand m => m.Base is LocalVariable b && ReferenceEquals(b, local) || m.Index is LocalVariable x && ReferenceEquals(x, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Mentions(f.Parent, local),
        _ => false,
    };
}
