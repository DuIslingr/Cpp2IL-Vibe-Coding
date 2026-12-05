using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-verify r3) A plain copy into a local of a value of another kind (an address into an interface local, an object into an
// IntPtr local, a float into a struct local), where the local is DEAD after the copy (no path reads it before writing it
// again): out of SSA the copy coalescer merged a register that briefly held something else (FieldPlayerEntity.
// UpdateInputOperation: x1 = &hitNormal for one CheckGriCollisionMoveEntity call, later the ICheckGridFunc argument of the
// next one, joined in one local - "stores M into a O local"). The copy carries nothing anyone reads, and as CIL it is an
// invalid store: dropped. Only pure sources (locals, addresses of locals, constants), never in a method with native try
// regions (a handler could read the local), never parameters / this / the return buffer.
public static class DeadMismatchedStoreRemoval
{
    private enum Kind { Unknown, Reference, Integer, Float, Pointer, Struct }

    private static (Kind Kind, TypeAnalysisContext? Type) KindOf(TypeAnalysisContext? type) => type switch
    {
        null => (Kind.Unknown, null),
        PointerTypeAnalysisContext or ByRefTypeAnalysisContext => (Kind.Pointer, null),
        GenericParameterTypeAnalysisContext => (Kind.Unknown, null),
        _ when type.FullName is "System.IntPtr" or "System.UIntPtr" => (Kind.Pointer, null),
        _ when type.FullName is "System.Single" or "System.Double" => (Kind.Float, null),
        _ when type.IsEnumType || TypeSizes.IsScalarValueType(type) => (Kind.Integer, null),
        _ when type.IsValueType => (Kind.Struct, type),
        _ => (Kind.Reference, null),
    };

    private static bool Mismatched((Kind Kind, TypeAnalysisContext? Type) value, (Kind Kind, TypeAnalysisContext? Type) slot)
    {
        if (value.Kind == Kind.Unknown || slot.Kind == Kind.Unknown) return false;
        if (value.Kind == Kind.Struct && slot.Kind == Kind.Struct)
            return !TrivialConstructorRecovery.SameType(value.Type!, slot.Type!) && value.Type!.FullName != slot.Type!.FullName;
        // native ints and integers mix freely in CIL
        if (value.Kind is Kind.Integer or Kind.Pointer && slot.Kind is Kind.Integer or Kind.Pointer) return false;
        return value.Kind != slot.Kind;
    }

    private static (Kind Kind, TypeAnalysisContext? Type) ValueKind(IOperand source) => source switch
    {
        AddressOf { Target: LocalVariable } => (Kind.Pointer, null),
        LocalVariable { Type: var sourceType } => KindOf(sourceType),
        FloatLiteral or DoubleLiteral => (Kind.Float, null),
        Immediate { Value: not 0 } => (Kind.Integer, null),
        // (gap-verify r4) a MethodInfo left in an argument register (emitted as a native-int 0), copied into the local on a
        // phi edge where nothing reads it (SceneBrowser.Open: HashSet.Add's MethodInfo in X2, later the SceneEntity
        // argument of ChangeSceneCallback.Invoke - "stores I into a O local")
        RuntimeMethodInfoAnalysisContext => (Kind.Pointer, null),
        _ => (Kind.Unknown, null),
    };

    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        // (gap-verify r4) with native try regions a handler could read the local on an edge the graph does not show: there, only
        // a local no block reads before writing it itself (every read follows a write in its own block) - its copies are dead
        // on any edge (SceneBrowser.Open: a foreach over a HashSet makes a try/finally)
        var tryRegions = method.NativeTryRegions is { Count: > 0 };
        var removed = 0;
        HashSet<Instruction>? useful = null;
        var reaches = new Dictionary<Instruction, List<Instruction>?>();
        var removedCopies = new List<Instruction>();
        foreach (var block in graph.Blocks)
            for (var index = 0; index < block.Instructions.Count; index++)
            {
                var instruction = block.Instructions[index];
                if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable { Type: { } slotType } destination, var source] }
                    || destination.IsThis || destination.IsMethodInfo || destination.IsReturnBuffer || destination.IsReturn
                    || destination.ParameterIndex >= 0 || method.ParameterLocals.Contains(destination))
                    continue;
                var value = ValueKind(source);
                // (gap-verify r8) or a local nothing reads at all (EvDataManager.EvCmdTemotiBoxPokemonName: a coalesced local that
                // held `this` early and an int later, read nowhere - the search above gives up on the long loop)
                if (!Mismatched(value, KindOf(slotType))
                    || !(NeverRead(graph, destination)
                        || (tryRegions ? OnlyReadAfterOwnWrites(graph, destination, KindOf(slotType)) : HiddenBufferReturnRecovery.DeadAfter(block, index, destination))
                        || !tryRegions && !(useful ??= UsefulDefinitions(graph, reaches)).Contains(instruction))) continue;
                if (useful != null && !useful.Contains(instruction) && reaches.TryGetValue(instruction, out var downstream) && downstream != null)
                    removedCopies.AddRange(downstream);
                instruction.OpCode = OpCode.Nop;
                instruction.SetOperands();
                removed++;
            }
        // (gap-verify r8) the copies a removed dead copy's value reached are dead too (nothing useful reads them): dropped with it, so
        // none reads a local left unassigned on that path
        for (var n = 0; n < removedCopies.Count; n++)
        {
            var copy = removedCopies[n];
            if (copy.OpCode != OpCode.Move || useful!.Contains(copy) || copy.Operands is not [LocalVariable, LocalVariable]) continue;
            if (reaches.TryGetValue(copy, out var further) && further != null) removedCopies.AddRange(further);
            copy.OpCode = OpCode.Nop;
            copy.SetOperands();
            removed++;
        }
        return removed;
    }

    // (gap-verify r8) definitions of locals whose value something other than a dead copy reads: a local-to-local copy's value counts
    // only when the copy is itself useful (UGBaseState.StateUpdate: the coalesced register holding a System.Type is copied into the
    // MoveType local on a phi edge and from there into another local, and no real use reads either before they are rewritten)
    private static HashSet<Instruction> UsefulDefinitions(Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, Dictionary<Instruction, List<Instruction>?> reaches)
    {
        var useful = new HashSet<Instruction>();
        var homes = new Dictionary<Instruction, (Cpp2IL.Core.Graphs.Block Block, int Index)>();
        foreach (var b in graph.Blocks) for (var k = 0; k < b.Instructions.Count; k++) homes[b.Instructions[k]] = (b, k);
        bool IsCopy(Instruction i) => i is { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable] } && !ReferenceEquals(i.Operands[0], i.Operands[1]);
        // the instructions each definition's value reaches (reads before the local is written again); null: gave up (all useful)
        List<Instruction>? Reached(Instruction def, LocalVariable local)
        {
            var reached = new List<Instruction>();
            var (start, index) = homes[def];
            var work = new Stack<(Cpp2IL.Core.Graphs.Block Block, int From)>();
            var visited = new HashSet<Cpp2IL.Core.Graphs.Block>();
            work.Push((start, index + 1));
            while (work.TryPop(out var item))
            {
                var (block, from) = item;
                var killed = false;
                for (var k = from; k < block.Instructions.Count; k++)
                {
                    var i = block.Instructions[k];
                    var writes = ReferenceEquals(i.Destination, local);
                    for (var o = 0; o < i.Operands.Count; o++)
                    {
                        if (o == (i.OpCode == OpCode.Call ? 1 : 0) && writes && i.Operands[o] is LocalVariable) continue;
                        if (Uses(i.Operands[o], local)) { reached.Add(i); break; }
                    }
                    if (writes) { killed = true; break; }
                }
                if (killed) continue;
                foreach (var next in block.Successors)
                    if (visited.Add(next)) { if (visited.Count > 4096) return null; work.Push((next, 0)); }
            }
            return reached;
        }
        foreach (var i in graph.Instructions)
            if (i.Destination is LocalVariable d && homes.ContainsKey(i)) reaches[i] = Reached(i, d);
        // seeds: a definition reaching anything but a local-to-local copy
        foreach (var (def, reached) in reaches)
            if (reached == null || reached.Any(r => !IsCopy(r))) useful.Add(def);
        for (var grew = true; grew;)
        {
            grew = false;
            foreach (var (def, reached) in reaches)
                if (!useful.Contains(def) && reached!.Any(r => useful.Contains(r))) { useful.Add(def); grew = true; }
        }
        return useful;
    }

    // no instruction uses `local` other than as the plain destination of a write
    private static bool NeverRead(Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, LocalVariable local)
    {
        foreach (var instruction in graph.Instructions)
            for (var o = 0; o < instruction.Operands.Count; o++)
            {
                if (instruction.Operands[o] is LocalVariable plain && ReferenceEquals(plain, local)
                    && ReferenceEquals(instruction.Destination, local) && (o == 0 || instruction.OpCode == OpCode.Call && o == 1)) continue;
                if (Uses(instruction.Operands[o], local)) return false;
            }
        return true;
    }

    private static bool Uses(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        MemoryOperand m => m.Base is { } b && Uses(b, local) || m.Index is { } x && Uses(x, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Uses(f.Parent, local),
        AddressOf a => Uses(a.Target, local),
        ArrayAccess a => ReferenceEquals(a.Array, local) || Uses(a.Index, local),
        ArrayLength a => ReferenceEquals(a.Array, local),
        _ => false,
    };

    // every read of `local` comes after a WHOLE write of it earlier in the same block: a copy of a value of the local's own kind
    // (a field of it too), or a call / arithmetic result. A copy of another kind is no such write: into a struct local it is the
    // offset-0 field (NexPlugin Subscriber.Exchange: `array.count = count` before `array.ToList(ref arrays)`), and it may be the
    // very copy being judged
    private static bool OnlyReadAfterOwnWrites(Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, LocalVariable local, (Kind Kind, TypeAnalysisContext? Type) slot)
    {
        bool Whole(Instruction write)
        {
            if (write.OpCode != OpCode.Move) return slot.Kind != Kind.Struct;
            var source = write.Operands[1] is FieldReference f ? KindOf(f.Field.FieldType) : ValueKind(write.Operands[1]);
            if (write.Operands[1] is Immediate { Value: 0 } && slot.Kind is Kind.Reference or Kind.Integer or Kind.Pointer) return true;
            return source.Kind != Kind.Unknown && !Mismatched(source, slot) && (source.Kind == Kind.Struct) == (slot.Kind == Kind.Struct);
        }
        static bool Mentions(IOperand operand, LocalVariable local) => operand switch
        {
            LocalVariable l => ReferenceEquals(l, local),
            MemoryOperand m => m.Base is { } b && Mentions(b, local) || m.Index is { } x && Mentions(x, local),
            FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Mentions(f.Parent, local),
            AddressOf a => Mentions(a.Target, local),
            ArrayAccess a => ReferenceEquals(a.Array, local) || Mentions(a.Index, local),
            ArrayLength a => ReferenceEquals(a.Array, local),
            _ => false,
        };
        foreach (var block in graph.Blocks)
        {
            foreach (var instruction in block.Instructions)
            {
                var writes = ReferenceEquals(instruction.Destination, local);
                for (var o = 0; o < instruction.Operands.Count; o++)
                {
                    if (o == 0 && writes && instruction.Operands[0] is LocalVariable) continue;
                    if (Mentions(instruction.Operands[o], local)) return false;
                }
                if (writes && Whole(instruction)) break;
            }
        }
        return true;
    }
}
