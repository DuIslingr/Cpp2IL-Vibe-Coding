using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-dispatch r3b) A constrained interface call on a struct of an open type in shared generic code (the foreach's
// ((IDisposable)enumerator).Dispose() over List<T>.Enumerator) is made by IL2CPP through a box on the stack: header
// B = the struct's class (+8: monitor), B+0x10 = a copy of the struct local L, the call on &B (the interface resolved against the
// exact class), then the box's data copied back into L. The same as calling the struct's own implementation on L by reference:
// that call replaces it, the box header, the copy in and the copy back go. Proven shape only, else unchanged.
public static class StackBoxConstrainedCallRecovery
{
    public static bool Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return false;
        var changed = false;
        _trace = System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_BOX_RVAS")?.Split(',')
            .Any(r => string.Equals(r.Trim(), method.UnderlyingPointer.ToString("X"), System.StringComparison.OrdinalIgnoreCase)) == true;
        foreach (var block in graph.Blocks.ToList())
            foreach (var call in block.Instructions.ToList())
                changed |= TryRewrite(method, graph, block, call);
        return changed;
    }

    [System.ThreadStatic] private static bool _trace;
    private static bool No(Instruction call, string gate)
    {
        if (_trace) System.Console.Error.WriteLine($"BOX index={call.Index} gate={gate}: {call}");
        return false;
    }

    private static bool TryRewrite(MethodAnalysisContext method, ISILControlFlowGraph graph, Block block, Instruction call)
    {
        if (!call.IsCall || call.Operands[0] is not MethodAnalysisContext target || target.IsStatic
            || target.DeclaringType is not { IsInterface: true }) return No(call, "g1");
        var first = call.OpCode == OpCode.CallVoid ? 1 : 2;
        if (call.Operands.Count <= first) return No(call, "g2");
        // the receiver: &B (through one register copy)
        Instruction? receiverCopy = null;
        LocalVariable? box = null;
        if (call.Operands[first] is AddressOf { Target: LocalVariable direct }) box = direct;
        else if (call.Operands[first] is LocalVariable receiver
                 && Single(graph, receiver) is { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: LocalVariable copied }] } copy)
        { box = copied; receiverCopy = copy; }
        if (box == null || SlotOffset(box) is not { } boxOffset) return No(call, "g3");
        var dataName = SlotName(boxOffset + 0x10);
        // back from the call: the last write of B is its class (a struct's), the last write of B+0x10 a copy of a struct local
        Instruction? header = null, copyIn = null;
        LocalVariable? data = null;
        var between = new List<Instruction>();
        foreach (var earlier in Backward(block, call))
        {
            if (earlier.IsCall || earlier.OpCode is OpCode.IndirectCall or OpCode.IndirectJump) return No(call, "g4");
            if (earlier.Destination is LocalVariable written)
            {
                if (ReferenceEquals(written, box) && header == null) header = earlier;
                else if (written.Register.Name == dataName && copyIn == null) { copyIn = earlier; data = written; }
            }
            between.Add(earlier);
            if (header != null && copyIn != null) break;
        }
        if (header is not { OpCode: OpCode.Move, Operands: [_, var klass] } || copyIn is not { OpCode: OpCode.Move, Operands: [_, LocalVariable copiedValue] }
            || data == null) return No(call, "g5");
        // the struct local the copy came from, through register copies (t = L; D = t)
        var local = copiedValue;
        for (var hops = 0; hops < 4 && !local.Register.Name.StartsWith("stack_", System.StringComparison.Ordinal)
             && Single(graph, local) is { OpCode: OpCode.Move, Operands: [_, LocalVariable source] }; hops++)
            local = source;
        var structType = klass switch
        {
            LocalVariable { Type: RuntimeClassTypeAnalysisContext { RepresentedType: var represented } } => represented,
            RuntimeClassTypeAnalysisContext { RepresentedType: var represented } => represented,
            TypeAnalysisContext constant and not (RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext) => constant,
            _ => null,
        };
        if (structType is not { IsValueType: true, IsEnumType: false } || local.Type is not { } localType
            || !TrivialConstructorRecovery.SameType(localType, structType)) return No(call, "g6");
        // L unchanged between its copy and the call
        var copyIndex = between.IndexOf(copyIn);
        if (between.Take(copyIndex).Any(i => ReferenceEquals(i.Destination, local))) return No(call, "g7");
        // after the call: the box data only read back into L (t = D; L = t or L = D), nothing else reads D or B
        var copyBack = new List<Instruction>();
        var callIndex = block.Instructions.IndexOf(call);
        LocalVariable? carrier = null;
        for (var i = callIndex + 1; i < block.Instructions.Count && copyBack.Count < 2; i++)
        {
            var later = block.Instructions[i];
            if (later is { OpCode: OpCode.Move, Operands: [LocalVariable to, LocalVariable from] } && ReferenceEquals(from, data))
            {
                if (ReferenceEquals(to, local)) { copyBack.Add(later); break; }
                carrier = to; copyBack.Add(later); continue;
            }
            if (carrier != null && later is { OpCode: OpCode.Move, Operands: [LocalVariable target2, LocalVariable source2] }
                && ReferenceEquals(source2, carrier) && ReferenceEquals(target2, local)) { copyBack.Add(later); break; }
        }
        // the copy back is what makes the box call act on L; without it L is not the receiver
        if (copyBack.Count == 0 || !ReferenceEquals(copyBack[^1].Destination, local)) return No(call, "g8");
        var removable = new HashSet<Instruction>(copyBack) { header, copyIn };
        if (receiverCopy != null) removable.Remove(receiverCopy);
        foreach (var other in graph.Instructions)
        {
            if (removable.Contains(other) || ReferenceEquals(other, call) || ReferenceEquals(other, receiverCopy)) continue;
            if (Reads(other, data) || carrier != null && Reads(other, carrier)) return No(call, "g9");
            if (Reads(other, box) && ReferenceEquals(other.Destination, box) is false && IsAfter(graph, block, call, other)) return No(call, "g10");
        }
        if (Implementation(structType, target) is not { } implementation) return No(call, "g11");

        // rewrite: the struct's own method on L by reference
        if (receiverCopy != null)
        {
            receiverCopy.SetOperand(1, new AddressOf(local));
            ((LocalVariable)receiverCopy.Operands[0]).Type = localType;
        }
        else call.SetOperand(first, new AddressOf(local));
        call.SetOperand(0, implementation);
        call.NativeVirtualDispatch = false;
        // the trailing MethodInfo of the interface method is not the implementation's
        for (var i = call.Operands.Count - 1; i > first; i--)
            if (call.Operands[i] is RuntimeMethodInfoAnalysisContext) call.RemoveOperandAt(i);
        foreach (var instruction in removable)
        {
            instruction.OpCode = OpCode.Nop;
            instruction.SetOperands();
        }
        if (box.Type is RuntimeClassTypeAnalysisContext) box.Type = structType;
        return true;
    }

    private static bool IsAfter(ISILControlFlowGraph graph, Block block, Instruction call, Instruction other)
        => block.Instructions.Contains(other) && block.Instructions.IndexOf(other) > block.Instructions.IndexOf(call);

    private static bool Reads(Instruction instruction, LocalVariable local)
        => instruction.Operands.Skip(instruction.Destination != null ? 1 : 0).Any(o => o switch
        {
            LocalVariable l => ReferenceEquals(l, local),
            AddressOf { Target: LocalVariable addressed } => ReferenceEquals(addressed, local),
            MemoryOperand { Base: LocalVariable b } => ReferenceEquals(b, local),
            FieldReference { Local: var owner } => ReferenceEquals(owner, local),
            _ => false,
        }) || instruction.Destination is FieldReference { Local: var written } && ReferenceEquals(written, local);

    // the struct's implementation of an interface method: the one method of that name (or its explicit name) and arity
    private static MethodAnalysisContext? Implementation(TypeAnalysisContext structType, MethodAnalysisContext interfaceMethod)
    {
        var generic = structType as GenericInstanceTypeAnalysisContext;
        var definition = generic?.GenericType ?? structType;
        var explicitName = interfaceMethod.DeclaringType!.FullName + "." + interfaceMethod.Name;
        var candidates = definition.Methods.Where(m => !m.IsStatic && m.Parameters.Count == interfaceMethod.Parameters.Count
            && (m.Name == interfaceMethod.Name || m.Name == explicitName || m.Name.EndsWith("." + interfaceMethod.Name))).ToList();
        if (candidates.Count != 1) return null;
        return generic == null ? candidates[0] : new ConcreteGenericMethodAnalysisContext(candidates[0], generic.GenericArguments, []);
    }

    private static Instruction? Single(ISILControlFlowGraph graph, LocalVariable local)
    {
        Instruction? found = null;
        foreach (var instruction in graph.Instructions)
            if (ReferenceEquals(instruction.Destination, local))
            {
                if (found != null) return null;
                found = instruction;
            }
        return found;
    }

    // instructions before the call, newest first, through blocks with one predecessor
    private static IEnumerable<Instruction> Backward(Block block, Instruction from)
    {
        var index = block.Instructions.IndexOf(from);
        for (var hops = 0; hops < 32; hops++)
        {
            for (var i = index - 1; i >= 0; i--) yield return block.Instructions[i];
            if (block.Predecessors.Count != 1) yield break;
            block = block.Predecessors[0];
            index = block.Instructions.Count;
        }
    }

    private static int? SlotOffset(LocalVariable local)
    {
        var name = local.Register.Name;
        if (!name.StartsWith("stack_", System.StringComparison.Ordinal)) return null;
        var text = name[6..];
        var negative = text.StartsWith('-');
        if (negative) text = text[1..];
        return int.TryParse(text, System.Globalization.NumberStyles.AllowHexSpecifier, System.Globalization.CultureInfo.InvariantCulture, out var value)
            ? negative ? -value : value : null;
    }

    private static string SlotName(int offset) => offset < 0 ? $"stack_-{-offset:X}" : $"stack_{offset:X}";
}
