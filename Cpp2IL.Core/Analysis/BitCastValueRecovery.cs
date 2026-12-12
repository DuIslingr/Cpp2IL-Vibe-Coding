using System.Collections.Concurrent;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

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
    // (gen-mem) per application, weakly: a strong static keyed by the context kept the whole model alive after a run
    private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<ApplicationAnalysisContext, ConcurrentDictionary<(string, string), MethodAnalysisContext?>> Methods = new();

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
            // (gap-verify r8) a struct exactly as wide whose field at offset 0 is that float (FloatBits { [0] float fp; [0] int bits; ..}
            // .op_Implicit(FloatBits): `fmov s0, w0` of the struct passed in w0): the bits are that field
            if (source.Type is { IsValueType: true, IsEnumType: false } wrapper && !TypeSizes.IsScalarValueType(wrapper) && !wrapper.HasAnyGenericParameters()
                && TypeSizes.UnboxedSize(wrapper, 8) == move.NativeBitCast
                && wrapper.Fields.FirstOrDefault(f => !f.IsStatic && f.Offset == 0
                    && f.FieldType.FullName == (move.NativeBitCast == 4 ? "System.Single" : "System.Double")) is { } floatField)
            {
                move.SetOperands(target, new FieldReference(floatField, source, 0));
                move.NativeBitCast = 0;
                count++;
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
                    // (gap-verify F8) an integer conversion of the register (the unpacking of a struct passed in X1 whose float
                    // field is these bits: UnionWork.SetPenartyTime's `scvtf s0, w8; fmov w1, s0` into UnionSaveData) reads the
                    // BITS; the plain copy let copy propagation turn it into a numeric conversion of the float (2117f -> 2.967E-42f)
                    if (instruction is { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext, TypeAnalysisContext from, LocalVariable converted] }
                        && n == 3 && ReferenceEquals(converted, target)
                        && (from.IsEnumType ? from.EnumUnderlyingType : from)?.FullName is "System.Byte" or "System.SByte" or "System.Int16"
                            or "System.UInt16" or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64")
                    { reads++; continue; }
                    // (gap-misc r2, F14) an integer compare of the register - `cmp w8, w9` lifted as the flag computations of the cast's
                    // width (FloatBits.IsInRange: fmov w8, s2; fmov w9, s0; cmp w8, w9; cset ls compares the BITS unsigned)
                    var width = wide ? 8 : 4;
                    if (n >= 1 && operand is LocalVariable
                        && (instruction.OpCode is OpCode.CheckLess or OpCode.CheckEqual or OpCode.CheckNotEqual or OpCode.CheckGreater
                                or OpCode.CheckLessOrEqual or OpCode.CheckGreaterOrEqual && instruction.NativeComparisonSize == width
                            || instruction.OpCode is OpCode.Subtract or OpCode.Add && instruction.NativeArithmeticSize == width
                            || instruction.OpCode is OpCode.And or OpCode.Or or OpCode.Xor && instruction.NativeLogicalSize == width))
                    { reads++; continue; }
                    // (gap-verify r8) the method's integer result (FloatBits.ToInt / ToUInt: `fmov w0, s0; ret` returns the bits)
                    if (instruction is { OpCode: OpCode.Return } && operand is LocalVariable && method.ReturnType is { } returned && IntegerParameter(returned))
                    { reads++; continue; }
                    if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_BITCAST") == "1")
                        System.Console.Error.WriteLine($"bitcast-read {method.FullName}: {instruction} (n {n}, cmp {instruction.NativeComparisonSize}, arith {instruction.NativeArithmeticSize}, logic {instruction.NativeLogicalSize})");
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

    // (gap-dispatch r11) an int FIELD's bits moved into a float without any conversion instruction (`ldr w8, [x8, #0x2c]` of
    // EvData.Aregment.data, then `str w8, [x19, #0x3c]` into Vector3 _moveOffset.x, or `ldr s0` of it): the lift has a numeric
    // convert for scvtf / ucvtf, so a plain copy from a 4-byte integer field (directly, or through a local whose definitions are
    // all raw field loads) into a float local / float field is the bits - BitConverter.Int32BitsToSingle.
    // Runs late (typed, out of SSA). Multiple raw definitions can remain after SSA copies join; numeric conversions must not.
    public static int IntegerFieldBitsToFloat(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var app = method.AppContext;
        // Int32BitsToSingle when the corlib has it, else ToSingle(GetBytes(bits), 0) as the bit-cast recovery above
        var toSingleBits = Find(app, "Int32BitsToSingle", "System.Int32");
        var getBytes = toSingleBits == null ? Find(app, "GetBytes", "System.Int32") : null;
        var toSingleBytes = toSingleBits == null ? Find(app, "ToSingle", "System.Byte[]") : null;
        if (toSingleBits == null && (getBytes == null || toSingleBytes == null)) return 0;
        var types = method.AppContext.SystemTypes;
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        static bool IntField(IOperand o) => o is FieldReference { Field.FieldType.FullName: "System.Int32" or "System.UInt32" };
        static bool FloatTarget(IOperand o) => o is LocalVariable { Type.FullName: "System.Single" } || o is FieldReference { Field.FieldType.FullName: "System.Single" };
        var instructions = graph.Instructions;
        var definitions = instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.ToArray());
        var fieldCopies = new System.Collections.Generic.Dictionary<LocalVariable, bool>();
        var count = 0;
        bool FromIntField(IOperand source)
        {
            if (IntField(source)) return true;
            if (source is not LocalVariable { Type.FullName: "System.Int32" or "System.UInt32" } local) return false;
            if (fieldCopies.TryGetValue(local, out var known)) return known;
            // A join may have several definitions, but every one must be the same kind of unconverted 32-bit field load.
            // Incoming arguments and address-taken storage can also carry an unmodelled value; do not reinterpret those.
            var raw = local.ParameterIndex < 0 && !method.ParameterLocals.Contains(local)
                && definitions.TryGetValue(local, out var defs) && defs.Length > 0
                && defs.All(d => d is { OpCode: OpCode.Move, NativeBitCast: 0, NativeReadSize: 0 or 4,
                    NativeIntegerSourceView: false, Operands: [_, var fieldRead] } && IntField(fieldRead))
                && !instructions.Any(i => i.Operands.Any(o => AddressesLocal(o, local)));
            return fieldCopies[local] = raw;
        }
        static bool FloatValue(IOperand o) => o is LocalVariable { Type.FullName: "System.Single" } || o is FieldReference { Field.FieldType.FullName: "System.Single" } || o is FloatLiteral;
        foreach (var block in graph.Blocks)
        foreach (var instruction in block.Instructions.ToArray())
        {
            // the float reads of such bits: a plain copy into a float, or an operand of float arithmetic / a float comparison
            // (the other side a float, or the native op a floating one)
            var slots = new System.Collections.Generic.List<int>();
            if (instruction is { OpCode: OpCode.Move, NativeBitCast: 0, Operands: [var copyTarget, var copySource] } && FloatTarget(copyTarget) && FromIntField(copySource))
                slots.Add(1);
            else if (instruction.OpCode is OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide or OpCode.CheckEqual or OpCode.CheckNotEqual
                         or OpCode.CheckLess or OpCode.CheckGreater or OpCode.CheckLessOrEqual or OpCode.CheckGreaterOrEqual
                     && instruction.Operands.Count == 3)
            {
                var floating = instruction.NativeFloatingPointSize == 4 || instruction.Operands.Skip(1).Any(FloatValue);
                if (floating)
                    for (var k = 1; k <= 2; k++)
                        if (FromIntField(instruction.Operands[k])) slots.Add(k);
            }
            foreach (var slot in slots)
            {
                var source = instruction.Operands[slot];
                var at = block.Instructions.IndexOf(instruction);
                var bits = new LocalVariable("fieldbits_" + nextIndex, new Register(null, "fieldbits_" + nextIndex), types.SystemInt32Type);
                var value = new LocalVariable("fieldfloat_" + nextIndex, new Register(null, "fieldfloat_" + nextIndex), types.SystemSingleType);
                method.Locals.Add(bits); method.Locals.Add(value);
                block.Instructions.Insert(at, new Instruction(nextIndex++, OpCode.Move, bits, source));
                if (toSingleBits != null)
                    block.Instructions.Insert(at + 1, new Instruction(nextIndex++, OpCode.Call, toSingleBits, value, bits));
                else
                {
                    var bytes = new LocalVariable("fieldbytes_" + nextIndex, new Register(null, "fieldbytes_" + nextIndex), getBytes!.ReturnType);
                    method.Locals.Add(bytes);
                    block.Instructions.Insert(at + 1, new Instruction(nextIndex++, OpCode.Call, getBytes, bytes, bits));
                    block.Instructions.Insert(at + 2, new Instruction(nextIndex++, OpCode.Call, toSingleBytes!, value, bytes, new Immediate(0)));
                }
                instruction.SetOperand(slot, value);
                if (instruction.OpCode == OpCode.Move) instruction.NativeReadSize = 0;
                count++;
            }
        }
        return count;
    }

    private static bool AddressesLocal(IOperand operand, LocalVariable local) => operand switch
    {
        AddressOf a => Mentions(a.Target, local) || AddressesLocal(a.Target, local),
        MemoryOperand m => m.Base != null && AddressesLocal(m.Base, local) || m.Index != null && AddressesLocal(m.Index, local),
        FieldReference f => f.Parent != null && AddressesLocal(f.Parent, local),
        ArrayAccess a => AddressesLocal(a.Index, local),
        _ => false
    };

    // (gap-dispatch r11) a miss is not cached: a method may be looked up before InjectPlayerCorlibMembers adds Int32BitsToSingle
    // (a cached null made every later pair-float field rebuild throw "Int32BitsToSingle missing")
    private static MethodAnalysisContext? Find(ApplicationAnalysisContext app, string name, string firstParameter)
    {
        var methods = Methods.GetValue(app, _ => new());
        if (methods.TryGetValue((name, firstParameter), out var cached) && cached != null) return cached;
        var type = app.Assemblies.Select(a => a.GetTypeByFullName("System.BitConverter")).FirstOrDefault(t => t != null);
        var found = type?.Methods.FirstOrDefault(m => m.IsStatic && m.Name == name && m.Parameters.Count >= 1
            && m.Parameters[0].ParameterType.FullName == firstParameter);
        if (found != null) methods[(name, firstParameter)] = found;
        return found;
    }
}
