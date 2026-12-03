using System.Collections.Concurrent;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (gap-calls r3) `fmov s0, w8` / `fmov d0, x8` copy the BITS of an integer register into a floating-point one (C#'s
// FloatBits.ToFloat, an unsafe *(float*)&i). Lifted as a Move flagged NativeBitCast; BitCastConstantRecovery folds a constant
// source, but a computed one stayed a Move, which the IL then emitted as a numeric CONVERSION (or simplification dropped,
// leaving the integer where a float was read: EvDataManager.GetArgInt converted the raw bits to int). The non-constant ones
// become the managed reinterpretation the dumped corlib offers: BitConverter.Int64BitsToDouble((long)x) for 8 bytes, and
// BitConverter.ToSingle(BitConverter.GetBytes((int)x), 0) for 4 (Mono 2019's BitConverter has no Int32BitsToSingle).
// Runs in SSA form after the constant fold, before typing.
public static class BitCastValueRecovery
{
    private static readonly ConcurrentDictionary<(ApplicationAnalysisContext, string, string), MethodAnalysisContext?> Methods = new();

    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var app = method.AppContext;
        var types = app.SystemTypes;
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        var count = 0;
        foreach (var block in graph.Blocks)
        foreach (var move in block.Instructions.ToArray())
        {
            if (move is not { OpCode: OpCode.Move, NativeBitCast: 4 or 8, Operands: [LocalVariable target, LocalVariable source] }) continue;
            // a source that already holds the floating value (ldr w8, [x0, #0x10] of a float field; fmov s0, w8): the bits ARE the value
            if (move.NativeBitCast == 4 && source.Type == types.SystemSingleType || move.NativeBitCast == 8 && source.Type == types.SystemDoubleType)
            {
                move.NativeBitCast = 0;
                continue;
            }
            // only an integer source is reinterpreted (an untyped one counts as the integer register it is natively)
            if (source.Type != null && !(source.Type.IsEnumType || source.Type.FullName is "System.Int32" or "System.UInt32" or "System.Int64"
                    or "System.UInt64" or "System.Int16" or "System.UInt16" or "System.Byte" or "System.SByte" or "System.IntPtr" or "System.UIntPtr"
                    or "System.Boolean" or "System.Char"))
                continue;
            var at = block.Instructions.IndexOf(move);
            LocalVariable Temp(string kind, TypeAnalysisContext type)
            {
                var name = "bitcast_" + kind + "_" + nextIndex;
                var local = new LocalVariable(name, new Register(null, name), type);
                method.Locals.Add(local);
                return local;
            }
            if (move.NativeBitCast == 8)
            {
                if (Find(app, "Int64BitsToDouble", "System.Int64") is not { } toDouble) continue;
                var bits = Temp("bits", types.SystemInt64Type);
                block.Instructions.Insert(at, new Instruction(nextIndex++, OpCode.NumericConvert, bits, types.SystemInt64Type, types.SystemInt64Type, source)
                    { NativeIntegerSourceView = true });
                move.OpCode = OpCode.Call;
                move.SetOperands(toDouble, target, bits);
            }
            else if (Find(app, "Int32BitsToSingle", "System.Int32") is { } toSingleBits)
            {
                // (gap-calls r4) BitConverter.Int32BitsToSingle: injected into the dumped corlib's BitConverter (InjectPlayerCorlibMembers),
                // bound by graft against the player's own corlib, where it exists - no allocation
                var bits = Temp("bits", types.SystemInt32Type);
                block.Instructions.Insert(at, new Instruction(nextIndex++, OpCode.NumericConvert, bits, types.SystemInt32Type, types.SystemInt64Type, source)
                    { NativeIntegerSourceView = true });
                move.OpCode = OpCode.Call;
                move.SetOperands(toSingleBits, target, bits);
            }
            else
            {
                if (Find(app, "GetBytes", "System.Int32") is not { } getBytes || Find(app, "ToSingle", "System.Byte[]") is not { } toSingle) continue;
                var bits = Temp("bits", types.SystemInt32Type);
                var bytes = Temp("bytes", getBytes.ReturnType);
                block.Instructions.Insert(at, new Instruction(nextIndex++, OpCode.NumericConvert, bits, types.SystemInt32Type, types.SystemInt64Type, source)
                    { NativeIntegerSourceView = true });
                block.Instructions.Insert(at + 1, new Instruction(nextIndex++, OpCode.Call, getBytes, bytes, bits));
                move.OpCode = OpCode.Call;
                move.SetOperands(toSingle, target, bytes, new Immediate(0));
            }
            move.NativeBitCast = 0;
            target.Type = move.Operands[0] is MethodAnalysisContext m ? m.ReturnType : target.Type;
            count++;
        }
        if (count > 0) RetypeFloatWebs(method);
        count += FloatBitsToInteger(method, ref nextIndex);
        if (count > 0)
            foreach (var block in graph.Blocks)
                block.CalculateBlockType();
        return count;
    }

    // (gap-rejects r10) the cast's target was typed as the integer register it was copied from before this pass (typing runs
    // first, and only fills unknown types): a phi or copy it flows into kept that integer type (EvDataManager.EvCmd_OBJ_SCALE:
    // fmov s9, w10 on one path, float values on the others, the join typed UInt64 and passed to SetScaleData(float)). A local of
    // an integer type whose every definition is a phi / plain copy of float values (float-typed locals, float literals, zero)
    // holds a float: retyped to it, to a fixpoint.
    private static void RetypeFloatWebs(MethodAnalysisContext method)
    {
        var graph = method.ControlFlowGraph!;
        var types = method.AppContext.SystemTypes;
        var defs = graph.Instructions.Where(i => i.OpCode == OpCode.Phi && i.Operands.Count > 1 || i.Destination is LocalVariable)
            .GroupBy(i => i.OpCode == OpCode.Phi ? i.Operands[0] as LocalVariable : i.Destination as LocalVariable)
            .Where(g => g.Key != null).ToDictionary(g => g.Key!, g => g.ToList());
        bool IsInteger(TypeAnalysisContext? type) => type?.FullName is "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64";
        bool changed;
        do
        {
            changed = false;
            foreach (var (local, list) in defs)
            {
                if (!IsInteger(local.Type)) continue;
                TypeAnalysisContext? floating = null;
                var ok = true;
                foreach (var def in list)
                {
                    if (!(def.OpCode == OpCode.Phi || def is { OpCode: OpCode.Move, NativeBitCast: 0, NativeReadSize: 0, NativeWriteSize: 0 } && def.Operands.Count == 2))
                    { ok = false; break; }
                    foreach (var source in def.Operands.Skip(1))
                    {
                        if (source is FloatLiteral) { floating ??= types.SystemSingleType; ok &= floating == types.SystemSingleType; continue; }
                        if (source is Immediate { Value: 0 } || ReferenceEquals(source, local)) continue;
                        if (source is LocalVariable { Type: { } t } && (t == types.SystemSingleType || t == types.SystemDoubleType))
                        { floating ??= t; ok &= floating == t; continue; }
                        ok = false;
                    }
                    if (!ok) break;
                }
                if (!ok || floating == null) continue;
                local.Type = floating;
                changed = true;
            }
        } while (changed);
    }

    // (gap-rejects r9) `fmov w20, s8` / `fmov x8, d0`: a float's BITS in an integer register (FlagWork.SetFloatWork stores
    // *(int*)&value through PlayerWork.SetInt). The Move kept the float, passed where an int is wanted. Where every read of the
    // integer is an integer call argument of the cast's width, the bits are BitConverter.SingleToInt32Bits / DoubleToInt64Bits
    // of the value; any other read (a store through memory, float arithmetic) keeps the plain copy as before.
    private static int FloatBitsToInteger(MethodAnalysisContext method, ref int nextIndex)
    {
        var graph = method.ControlFlowGraph!;
        var app = method.AppContext;
        var types = app.SystemTypes;
        var count = 0;
        foreach (var block in graph.Blocks)
        foreach (var move in block.Instructions.ToArray())
        {
            if (move is not { OpCode: OpCode.Move, NativeBitCast: -4 or -8 } || move.Operands is not [LocalVariable target, LocalVariable source])
            {
                if (move.NativeBitCast < 0) move.NativeBitCast = 0;
                continue;
            }
            var wide = move.NativeBitCast == -8;
            move.NativeBitCast = 0;
            var floating = wide ? types.SystemDoubleType : types.SystemSingleType;
            if (source.Type != null && source.Type != floating) continue;
            if (graph.Instructions.Count(i => ReferenceEquals(i.Destination, target)) != 1) continue;
            var integerNames = wide ? new[] { "System.Int64", "System.UInt64" } : new[] { "System.Int32", "System.UInt32" };
            bool IntegerParameter(TypeAnalysisContext type)
                => integerNames.Contains((type.IsEnumType ? type.EnumUnderlyingType : type)?.FullName);
            var reads = 0; var ok = true;
            foreach (var instruction in graph.Instructions)
            {
                if (ReferenceEquals(instruction, move)) continue;
                for (var n = 0; n < instruction.Operands.Count && ok; n++)
                {
                    var operand = instruction.Operands[n];
                    if (n == (instruction.OpCode == OpCode.Call ? 1 : 0) && ReferenceEquals(operand, instruction.Destination)
                        && !ReferenceEquals(operand, target)) continue;
                    if (!Mentions(operand, target)) continue;
                    if (instruction is { OpCode: OpCode.Call or OpCode.CallVoid, Operands: [MethodAnalysisContext callee, ..] } && operand is LocalVariable)
                    {
                        var first = (instruction.OpCode == OpCode.CallVoid ? 1 : 2) + (callee.IsStatic ? 0 : 1);
                        if (n >= first && n - first < callee.Parameters.Count && IntegerParameter(callee.Parameters[n - first].ParameterType))
                        { reads++; continue; }
                    }
                    ok = false;
                }
                if (!ok) break;
            }
            if (!ok || reads == 0) continue;
            if (Find(app, wide ? "DoubleToInt64Bits" : "SingleToInt32Bits", floating.FullName) is not { } toBits) continue;
            move.OpCode = OpCode.Call;
            move.SetOperands(toBits, target, source);
            target.Type = toBits.ReturnType;
            count++;
        }
        return count;
    }

    private static bool Mentions(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable v => ReferenceEquals(v, local),
        MemoryOperand m => m.Base != null && Mentions(m.Base, local) || m.Index != null && Mentions(m.Index, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Mentions(f.Parent, local),
        AddressOf a => Mentions(a.Target, local),
        ArrayAccess a => ReferenceEquals(a.Array, local) || Mentions(a.Index, local),
        ArrayLength a => ReferenceEquals(a.Array, local),
        _ => false
    };

    // (gap-calls r4) the bit-cast members the player's corlib (modern .NET / Unity 7's class libraries) has and the dumped Mono 2019
    // corlib lacks, injected into its System.BitConverter before the assemblies are built so the generated code can reference them;
    // graft binds them by name against the player's corlib. Called from AsmResolverDllOutputFormatIlRecovery.BuildAssemblies.
    public static void InjectPlayerCorlibMembers(ApplicationAnalysisContext app)
    {
        var type = app.Assemblies.Select(a => a.GetTypeByFullName("System.BitConverter")).FirstOrDefault(t => t != null);
        if (type == null) return;
        var types = app.SystemTypes;
        void Inject(string name, TypeAnalysisContext result, TypeAnalysisContext parameter)
        {
            if (type.Methods.Any(m => m.Name == name && m.Parameters.Count == 1)) return;
            type.Methods.Add(new InjectedMethodAnalysisContext(type, name, result,
                System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static | System.Reflection.MethodAttributes.HideBySig,
                [parameter], ["value"]));
        }
        Inject("Int32BitsToSingle", types.SystemSingleType, types.SystemInt32Type);
        Inject("SingleToInt32Bits", types.SystemInt32Type, types.SystemSingleType);
    }

    // (gap-classmeta) BitConverter.SingleToInt32Bits (injected), for packing a float into an integer register image
    internal static MethodAnalysisContext? SingleBits(ApplicationAnalysisContext app) => Find(app, "SingleToInt32Bits", "System.Single");
    internal static MethodAnalysisContext? Int32BitsSingle(ApplicationAnalysisContext app) => Find(app, "Int32BitsToSingle", "System.Int32");

    private static MethodAnalysisContext? Find(ApplicationAnalysisContext app, string name, string firstParameter)
        => Methods.GetOrAdd((app, name, firstParameter), _ =>
        {
            var type = app.Assemblies.Select(a => a.GetTypeByFullName("System.BitConverter")).FirstOrDefault(t => t != null);
            return type?.Methods.FirstOrDefault(m => m.IsStatic && m.Name == name && m.Parameters.Count >= 1
                && m.Parameters[0].ParameterType.FullName == firstParameter);
        });
}
