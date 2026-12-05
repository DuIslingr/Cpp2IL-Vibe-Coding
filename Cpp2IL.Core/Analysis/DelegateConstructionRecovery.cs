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
        SinkCopiedAllocations(method, graph);
        var count = 0; var virtualSlots = 0;
        Cpp2IL.Core.Graphs.DominatorInfo? dominance = null;
        var work = graph.Blocks.ToList().SelectMany(b => b.Instructions.ToArray().Select(i => (Block: b, Allocation: i))).ToList();
        for (var w = 0; w < work.Count; w++)
        {
            var (block, allocation) = work[w];
            if (allocation is not { OpCode: OpCode.Newobj, Operands: [LocalVariable created, TypeAnalysisContext { IsDelegate: true } delegateType] }
                || IlGenerator.FindConstructorCall(method, allocation) != null) continue;
            // (2026-12-04 gap-boot r2) an allocation followed by a two-way branch, each arm entered only from here, and nothing after
            // the allocation in its block mentioning the object: the allocation moves into both arms, where each initialises it
            // (MainModule.setSubProcForSetup: `new SubProc(this, multi ? setup_alone_double_multi : setup_alone_double)` - a
            // csel of the two MethodInfo slots after the allocation, the shared initialisation copied into both arms)
            if (block.Instructions.LastOrDefault() is { OpCode: OpCode.ConditionalJump } && block.Successors is [var armA, var armB] && armA != armB
                && block.Successors.All(arm => arm.Predecessors is [var only] && only == block && arm != graph.ExitBlock
                    // (each arm initialises it itself: a store of its MethodInfo - not a null-check throw arm of a straight path)
                    && InitialisesOnPath(arm, created))
                && !block.Instructions.Skip(block.Instructions.IndexOf(allocation) + 1).Any(i => i.Operands.Any(o => Mentions(o, created)))
                && !graph.Instructions.Any(i => !ReferenceEquals(i, allocation) && ReferenceEquals(i.Destination, created)))
            {
                foreach (var arm in block.Successors)
                {
                    var moved = allocation.CloneWithIndex(allocation.Index);
                    arm.Instructions.Insert(0, moved);
                    work.Add((arm, moved));
                }
                allocation.OpCode = OpCode.Nop; allocation.SetOperands();
                continue;
            }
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
                if (definitions is not [var def]) continue;
                var defBlock = graph.Blocks.First(b => b.Instructions.Contains(def));
                // (2026-12-04 gap-boot r2) or in a block that dominates the allocation's (an iterator's `<>4__this` read once at
                // the top of MoveNext: BattleProc.<ActivateOperation>d__25 - `updateCore = UpdateInitialze` in a later state)
                if (defBlock == block ? block.Instructions.IndexOf(def) > block.Instructions.IndexOf(allocation)
                    : !(dominance ??= new Cpp2IL.Core.Graphs.DominatorInfo(graph)).Dominates(defBlock, block)) continue;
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

    // (gap-boot r2) the arm stores the delegate's MethodInfo on its straight path (the arm, then single-entry single-exit blocks)
    private static bool InitialisesOnPath(Block arm, LocalVariable created)
    {
        var current = arm;
        for (var hops = 0; hops < 4; hops++)
        {
            if (current.Instructions.Any(i => i is { OpCode: OpCode.Move, Operands: [FieldReference { Local: var owner, Field.Name: "method" }, _] }
                    && ReferenceEquals(owner, created))) return true;
            if (current.Successors is not [var next] || next.Predecessors is not [var only] || only != current) return false;
            current = next;
        }
        return false;
    }

    private static bool Mentions(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        MemoryOperand m => m.Base is LocalVariable b && ReferenceEquals(b, local) || m.Index is LocalVariable x && ReferenceEquals(x, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Mentions(f.Parent, local),
        _ => false,
    };

    // (gap-battlelogic r3) one delegate allocation reaching several initialising arms through copies (out of SSA: `d = alloc(D)` before
    // the branch, `a = d` / `b = d` on the edges, each arm initialising its own local - MainModule.setupseq_comm_start_server's
    // setMainLoop(Server ? MainLoop_Comm_Server : MainLoop_Comm_NotServer), each arm also entered from another path): a local L of a
    // delegate type whose every definition copies an allocation local A (one definition, `A = alloc(D)`, every use a plain copy), and
    // every use of which lies in ONE block after the first store into one of L's delegate fields there, gets its own allocation at the
    // top of that block; the copies go, and an allocation nothing reads any more goes too. The object is only ever seen through L,
    // so allocating it later changes nothing observable (the inlined constructor's stores all follow).
    private static void SinkCopiedAllocations(MethodAnalysisContext method, ISILControlFlowGraph graph)
    {
        var defs = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.ToList());
        bool Allocation(LocalVariable a, out TypeAnalysisContext? type)
        {
            type = null;
            if (!defs.TryGetValue(a, out var ad) || ad is not [{ OpCode: OpCode.Newobj, Operands: [_, TypeAnalysisContext { IsDelegate: true } t] } alloc]
                || IlGenerator.FindConstructorCall(method, alloc) != null) return false;
            type = t;
            return graph.Instructions.Where(i => !ReferenceEquals(i, alloc) && i.Operands.Any(o => Mentions(o, a)))
                .All(i => i is { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable src] } && ReferenceEquals(src, a));
        }
        foreach (var (local, list) in defs.ToList())
        {
            if (local.Type is not { IsDelegate: true }) continue;
            TypeAnalysisContext? delegateType = null; var ok = true;
            foreach (var d in list)
            {
                if (d is not { OpCode: OpCode.Move, Operands: [_, LocalVariable source] } || !Allocation(source, out var t)
                    || delegateType != null && !ReferenceEquals(delegateType, t)) { ok = false; break; }
                delegateType = t;
            }
            if (!ok || delegateType == null) continue;
            var uses = graph.Instructions.Where(i => !list.Contains(i) && i.Operands.Any(o => Mentions(o, local))).ToList();
            if (uses.Count == 0) continue;
            var home = graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(uses[0]));
            if (home == null || uses.Any(u => !home.Instructions.Contains(u))) continue;
            var first = uses.Min(u => home.Instructions.IndexOf(u));
            if (home.Instructions[first] is not { OpCode: OpCode.Move, Operands: [FieldReference { Local: var owner, Field.Name: "method" or "method_ptr" or "m_target" }, _] }
                || !ReferenceEquals(owner, local)) continue;
            // nothing before the first use in the block writes L (the copies are on the edges, in the predecessors)
            if (home.Instructions.Take(first).Any(i => ReferenceEquals(i.Destination, local))) continue;
            home.Instructions.Insert(0, new Instruction(list[0].Index, OpCode.Newobj, local, delegateType));
            foreach (var copy in list) { copy.OpCode = OpCode.Nop; copy.SetOperands(); }
        }
        // allocations nothing reads any more
        foreach (var alloc in graph.Instructions.Where(i => i is { OpCode: OpCode.Newobj, Operands: [LocalVariable, TypeAnalysisContext { IsDelegate: true }] }).ToList())
        {
            var a = (LocalVariable)alloc.Operands[0];
            if (!graph.Instructions.Any(i => !ReferenceEquals(i, alloc) && i.Operands.Any(o => Mentions(o, a)))
                && IlGenerator.FindConstructorCall(method, alloc) == null
                && graph.Instructions.Count(i => ReferenceEquals(i.Destination, a)) == 1)
            { alloc.OpCode = OpCode.Nop; alloc.SetOperands(); }
        }
    }
}
