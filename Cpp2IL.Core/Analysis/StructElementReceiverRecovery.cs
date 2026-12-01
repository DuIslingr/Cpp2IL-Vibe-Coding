using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) `keys[i].time`: an instance method of a struct element is called on the element's ADDRESS -
// A = arr + i*size (Multiply/ShiftLeft) + 0x20 (+ k*size), A passed as `this` (struct calls take ref this). When every use of
// A is such a receiver (or a ref/in argument of the element type), A = &arr[i + k] typed `ref T`. The index computation stays
// for its other uses; the bounds check before the access keeps i*size from wrapping.
public static class StructElementReceiverRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var system = method.AppContext.SystemTypes;
        var defs = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .Where(g => g.Count() == 1).ToDictionary(g => g.Key, g => g.Single());
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        var count = 0;
        foreach (var (address, def) in defs.ToList())
        {
            // A = P + c with P = arr + scaled, or A = arr + c (a constant index)
            if (def is not { OpCode: OpCode.Add, Operands: [_, LocalVariable p, Immediate { Value: >= 0x20 and < 1 << 20 } c] }) continue;
            LocalVariable? array = null, index = null;
            TypeAnalysisContext? element = null; long size = 0;
            if (p.Type is SzArrayTypeAnalysisContext direct)
            {
                array = p; element = direct.ElementType;
            }
            else if (defs.TryGetValue(p, out var pDef) && pDef is { OpCode: OpCode.Add, Operands: [_, LocalVariable x, LocalVariable y] })
            {
                var (a, scaled) = x.Type is SzArrayTypeAnalysisContext ? (x, y) : y.Type is SzArrayTypeAnalysisContext ? (y, x) : (null, null);
                if (a == null || scaled == null || !defs.TryGetValue(scaled, out var scaledDef)) continue;
                array = a; element = ((SzArrayTypeAnalysisContext)a.Type!).ElementType;
                size = element.IsValueType ? TypeSizes.UnboxedSize(element, 8) : 0;
                index = scaledDef switch
                {
                    { OpCode: OpCode.Multiply, Operands: [_, LocalVariable i, Immediate { Value: var m }] } when m == size => i,
                    { OpCode: OpCode.ShiftLeft, Operands: [_, LocalVariable i, Immediate { Value: >= 0 and < 32 } s] } when 1L << (int)s.Value == size => i,
                    _ => null,
                };
                if (index == null || index.Type?.FullName is not ("System.Int32" or "System.Int64" or "System.UInt32" or "System.UInt64")) continue;
            }
            if (array == null || element == null) continue;
            if (!element.IsValueType || element.IsEnumType || TypeSizes.IsScalarValueType(element) || element.HasAnyGenericParameters()) continue;
            size = TypeSizes.UnboxedSize(element, 8);
            if (size <= 0 || (c.Value - 0x20) % size != 0) continue;
            // every use: receiver of an instance method of the element type, or a ref/in argument of it
            var ok = true;
            foreach (var use in graph.Instructions)
            {
                if (ReferenceEquals(use, def)) continue;
                for (var slot = 0; slot < use.Operands.Count && ok; slot++)
                {
                    if (!ReferenceEquals(use.Operands[slot], address)) { if (Mentions(use.Operands[slot], address)) ok = false; continue; }
                    if (use.OpCode is OpCode.Call or OpCode.CallVoid && use.Operands[0] is MethodAnalysisContext callee)
                    {
                        var first = use.OpCode == OpCode.Call ? 2 : 1;
                        if (!callee.IsStatic && slot == first && TrivialConstructorRecovery.SameType(callee.DeclaringType, element)) continue;
                        var ordinal = slot - first - (callee.IsStatic ? 0 : 1);
                        if (ordinal >= 0 && ordinal < callee.Parameters.Count
                            && callee.Parameters[ordinal].ParameterType is ByRefTypeAnalysisContext { ElementType: { } pt }
                            && TrivialConstructorRecovery.SameType(pt, element)) continue;
                    }
                    ok = false;
                }
                if (!ok) break;
            }
            if (!ok) continue;
            var block = graph.Blocks.First(b => b.Instructions.Contains(def));
            var extra = (c.Value - 0x20) / size;
            var prefix = new List<Instruction>();
            IOperand final = index ?? (IOperand)new Immediate(extra);
            if (index == null) extra = 0;
            else if (index.Type!.FullName != "System.Int32")
            {
                var name = "element_index_" + nextIndex;
                var narrow = new LocalVariable(name, new Register(null, name), system.SystemInt32Type);
                method.Locals.Add(narrow);
                prefix.Add(new Instruction(nextIndex++, OpCode.NumericConvert, narrow, system.SystemInt32Type, index.Type, index));
                final = narrow;
            }
            if (extra != 0)
            {
                var name = "element_index_" + nextIndex;
                var plus = new LocalVariable(name, new Register(null, name), system.SystemInt32Type);
                method.Locals.Add(plus);
                prefix.Add(new Instruction(nextIndex++, OpCode.Add, plus, final, new Immediate(extra)));
                final = plus;
            }
            block.Instructions.InsertRange(block.Instructions.IndexOf(def), prefix);
            def.OpCode = OpCode.Move;
            def.SetOperands(address, new AddressOf(new ArrayAccess(array, final)));
            def.NativeArithmeticSize = 0;
            address.Type = new ByRefTypeAnalysisContext(element);
            count++;
        }
        if (count > 0) DeadCodeEliminator.Run(method);
        return count;
    }

    private static bool Mentions(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        MemoryOperand m => m.Base != null && Mentions(m.Base, local) || m.Index != null && Mentions(m.Index, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Mentions(f.Parent, local),
        AddressOf a => Mentions(a.Target, local),
        ArrayAccess aa => Mentions(aa.Array, local) || Mentions(aa.Index, local),
        _ => false,
    };
}
