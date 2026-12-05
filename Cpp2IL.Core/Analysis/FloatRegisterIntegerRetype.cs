using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (gap-battleui r4) a local in a SIMD/FP register (V8, V13) typed as a 32-bit integer while every value it receives is a Single
// (BattleSequenceSystem.BTL_SEQ_FUNC_DEF_ParticleMovePosition: V8 / V13 took Int32 from an early misread of a struct field at
// that offset, then held _translation.z, products and sums of floats - "stores F into a I4 local"). Each such local whose every
// definition copies a Single (a float field, a float-typed local, float arithmetic) or another such local, at least one of them a
// real Single, and that is read nowhere as an integer operand, becomes Single.
public static class FloatRegisterIntegerRetype
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var single = method.AppContext.SystemTypes.SystemSingleType;
        var candidates = graph.Instructions.Select(i => i.Destination).OfType<LocalVariable>().Distinct()
            .Where(l => l.Register.Name is ['V', ..] && l.Type?.FullName is "System.Int32" or "System.UInt32").ToHashSet();
        if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_FPRETYPE") == "1") System.Console.Error.WriteLine($"FPRETYPE {method.FullName} candidates {string.Join(", ", candidates)}");
        if (candidates.Count == 0) return 0;
        bool IsSingle(IOperand o) => o switch
        {
            LocalVariable l => l.Type?.FullName == "System.Single",
            FieldReference f => f.Field.FieldType.FullName == "System.Single",
            FloatLiteral => true,
            _ => false,
        };
        // drop candidates with a definition that is not a float copy / float arithmetic, or a read as an integer
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var l in candidates.ToArray())
            {
                var ok = true; Instruction? why = null;
                foreach (var d in graph.Instructions.Where(i => ReferenceEquals(i.Destination, l)))
                {
                    var sources = d.OpCode switch
                    {
                        OpCode.Move => d.Operands.Skip(1).ToArray(),
                        OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide => d.Operands.Skip(1).ToArray(),
                        _ => null,
                    };
                    if (sources == null || sources.Length == 0) { ok = false; why = d; break; }
                    if (d.OpCode != OpCode.Move && !sources.Any(IsSingle)) { ok = false; why = d; break; }
                    foreach (var s in sources)
                    {
                        if (IsSingle(s)) continue;
                        if (s is LocalVariable c && candidates.Contains(c)) continue;
                        ok = false; why = d; break;
                    }
                    if (!ok) break;
                }
                // reads: only where a Single fits (moves into float places / other candidates, float arithmetic, float-typed args are
                // not checked here: a read in a call or compare against an integer keeps it out)
                if (ok)
                    foreach (var u in graph.Instructions.Where(i => i.Operands.Skip(i.Destination != null ? 1 : 0).Any(o => ReferenceEquals(o, l))))
                    {
                        if (u.OpCode == OpCode.Move && u.Operands.Count == 2 && ReferenceEquals(u.Operands[1], l)
                            && (IsSingle(u.Operands[0]) || u.Operands[0] is LocalVariable dl && candidates.Contains(dl))) continue;
                        if (u.OpCode is OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide
                            && u.Destination is LocalVariable ad && (ad.Type?.FullName == "System.Single" || candidates.Contains(ad))) continue;
                        ok = false; why = u; break;
                    }
                if (!ok)
                {
                    if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_FPRETYPE") == "1") System.Console.Error.WriteLine($"FPRETYPE drop {l} at {why}");
                    candidates.Remove(l); changed = true;
                }
            }
        }
        // per web (candidates joined by the copies / arithmetic between them): only a web with a real Single source
        var parent = candidates.ToDictionary(l => l, l => l);
        LocalVariable Find(LocalVariable l) { while (!ReferenceEquals(parent[l], l)) l = parent[l] = parent[parent[l]]; return l; }
        foreach (var i in graph.Instructions)
            if (i.Destination is LocalVariable d && candidates.Contains(d))
                foreach (var o in i.Operands.Skip(1))
                    if (o is LocalVariable c && candidates.Contains(c)) parent[Find(c)] = Find(d);
        var real = graph.Instructions.Where(i => i.Destination is LocalVariable d && candidates.Contains(d) && i.Operands.Skip(1).Any(IsSingle))
            .Select(i => Find((LocalVariable)i.Destination!)).ToHashSet();
        var retyped = candidates.Where(l => real.Contains(Find(l))).ToList();
        foreach (var l in retyped) l.Type = single;
        if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_FPRETYPE") == "1") System.Console.Error.WriteLine($"FPRETYPE retyped {string.Join(", ", retyped)} real {real.Count}");
        return retyped.Count;
    }
}
