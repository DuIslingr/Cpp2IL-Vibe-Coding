using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

public static class LocalVariables
{
    public static int MaxTypePropagationLoopCount = 5000;


    public static void CreateAll(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var instructions = cfg.Instructions;

        // Get all registers
        var registers = new List<Register>();
        foreach (var instruction in instructions)
            registers.AddRange(GetRegisters(instruction));

        // Remove duplicates
        registers = registers.Distinct().ToList();

        // Map those to locals
        var locals = new Dictionary<Register, LocalVariable>();
        for (var i = 0; i < registers.Count; i++)
        {
            var register = registers[i];
            locals.Add(register, new LocalVariable($"v{i}", register));
        }

        // Replace registers with locals
        foreach (var instruction in instructions)
        {
            for (var i = 0; i < instruction.Operands.Count; i++)
            {
                var operand = instruction.Operands[i];

                if (operand is Register register)
                    instruction.SetOperand(i, locals[register]);

                if (operand is AddressOf { Target: Register addressed })
                    instruction.SetOperand(i, new AddressOf(locals[addressed]));

                if (operand is MemoryOperand memory)
                {
                    if (memory.Base != null)
                    {
                        var baseRegister = (Register)memory.Base;
                        memory.Base = locals[baseRegister];
                    }

                    if (memory.Index != null)
                    {
                        var index = (Register)memory.Index;
                        memory.Index = locals[index];
                    }

                    instruction.SetOperand(i, memory);
                }
            }
        }

        method.Locals = locals.Select(kv => kv.Value).ToList();

        // Return local names
        var retValIndex = 0;
        foreach (var instruction in instructions)
        {
            if (instruction.OpCode != OpCode.Return || instruction.Operands.Count != 1) continue;

            var returnLocal = (LocalVariable)instruction.Sources[0];

            returnLocal.Name = $"returnVal{retValIndex + 1}";
            returnLocal.IsReturn = true;
            retValIndex++;
        }

        // Add parameter names
        var paramLocals = new List<LocalVariable>();

        var operandOffset = method.IsStatic ? 0 : 1; // 'this'

        // 'this' param
        if (!method.IsStatic && method.Locals.Count > 0 && method.ParameterOperands.Count > 0)
        {
            var thisOperand = (Register)method.ParameterOperands[0];
            var thisLocal = method.Locals.FirstOrDefault(l => l.Register.Number == thisOperand.Number && l.Register.Version == -1);

            // (BDSP) no entry-version local means the method never reads `this`: nothing to warn about, and the warning marked
            // ~1,000 otherwise sound bodies as failed
            if (thisLocal != null)
            {
                thisLocal.Name = "this";
                thisLocal.IsThis = true;
                paramLocals.Add(thisLocal);
            }
        }

        // Check if method has MethodInfo*
        var hasMethodInfo = (method.ParameterOperands.Count - operandOffset) > method.Parameters.Count;
        var methodInfoIndex = method.ParameterOperands.Count - 1;

        // Add normal parameter names
        for (var i = 0; i < method.Parameters.Count; i++)
        {
            var operandIndex = i + operandOffset;
            if (hasMethodInfo && operandIndex == methodInfoIndex)
                break; // Skip MethodInfo*

            if (operandIndex >= method.ParameterOperands.Count)
                break;

            if (method.ParameterOperands[operandIndex] is not Register reg)
                continue;

            var local = method.Locals.FirstOrDefault(l => l.Register.Number == reg.Number && l.Register.Version == -1);
            if (local == null)
                continue;

            local.Name = method.Parameters[i].ParameterName;
            local.ParameterIndex = i;
            paramLocals.Add(local);
        }

        // Add MethodInfo*
        if (hasMethodInfo)
        {
            var methodInfoOperand = (Register)method.ParameterOperands[methodInfoIndex];
            var methodInfoLocal = method.Locals.FirstOrDefault(l => l.Register.Number == methodInfoOperand.Number && l.Register.Version == -1);

            if (methodInfoLocal != null)
            {
                methodInfoLocal.Name = "methodInfo";
                methodInfoLocal.IsMethodInfo = true;
                paramLocals.Add(methodInfoLocal);
            }
        }

        method.ParameterLocals = paramLocals;

        // the hidden return buffer takes the first argument register. we type it as the return
        // type so stores into it resolve to fields
        if (method.AppContext.Binary.PointerSizeBytes == 8
            && method.AppContext.InstructionSet.CallingConventionResolver?.HiddenReturnBufferRegister(method) is { } bufferRegister
            && method.Locals.FirstOrDefault(l => l.Register.Number == bufferRegister.Number && l.Register.Version == -1) is { } bufferLocal)
        {
            bufferLocal.Name = "returnBuffer";
            bufferLocal.Type = method.ReturnType;
            bufferLocal.IsReturnBuffer = true;
        }
    }

    public static void RemoveUnused(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        cfg.BuildUseDefLists();

        var usedLocals = new HashSet<LocalVariable>();

        foreach (var block in cfg.Blocks)
        {
            foreach (var usedVar in block.Use.OfType<LocalVariable>())
                usedLocals.Add(usedVar);

            foreach (var definedVar in block.Def.OfType<LocalVariable>())
                usedLocals.Add(definedVar);
        }

        foreach (var operand in cfg.Instructions.SelectMany(i => i.Operands))
            if (operand is AddressOf { Target: FieldReference fieldAddress } && fieldAddress.RequiresReceiver)
                usedLocals.Add(fieldAddress.Local);
        method.Locals.RemoveAll(x => !usedLocals.Contains(x));
    }

    private static List<Register> GetRegisters(Instruction instruction)
    {
        var registers = new List<Register>();

        foreach (var operand in instruction.Operands)
        {
            if (operand is AddressOf { Target: Register addressed })
            {
                if (!registers.Contains(addressed))
                    registers.Add(addressed);
            }

            if (operand is Register register)
            {
                if (!registers.Contains(register))
                    registers.Add(register);
            }

            if (operand is MemoryOperand memory)
            {
                if (memory.Base != null)
                {
                    var baseRegister = (Register)memory.Base;
                    if (!registers.Contains(baseRegister))
                        registers.Add(baseRegister);
                }

                if (memory.Index != null)
                {
                    var index = (Register)memory.Index;
                    if (!registers.Contains(index))
                        registers.Add(index);
                }
            }
        }

        return registers;
    }

    /// <summary>
    /// Resolves field accesses and propagates types together, to a fixpoint, while the method is
    /// still in SSA form (every local has a single, version-stable definition).
    ///
    /// The two are mutually enabling and so cannot be ordered as separate passes: a typed base lets
    /// <see cref="MetadataResolver.ResolveFieldOffsets"/> turn <c>[base + offset]</c> into a
    /// <see cref="FieldReference"/>, a resolved field load types its result with the field's type,
    /// and that result is in turn the base of the next access (directly, or after flowing through
    /// moves/phis). Ordinary inference only fills unknown types; an exact scalar field load can
    /// also widen a consumer-inferred storage hint. Those widths strictly increase, so the loop converges.
    /// </summary>
    public static void ResolveTypesAndFields(MethodAnalysisContext method)
    {
        foreach(var instruction in method.ControlFlowGraph!.Instructions)
            if(instruction is {OpCode:OpCode.Move,Operands:[LocalVariable destination,DefaultStructValue value]})
                destination.Type=value.Type;
        // Seed types from fixed ground truth - the method's own signature, and type-metadata global
        // loads. Applied once up front and, being applied first, they win over anything inferred later.
        ZeroEdgeReturnRecovery.Run(method); AnalysisProfiler.Here();
        PropagateFromReturn(method); AnalysisProfiler.Here();
        PropagateFromParameters(method); AnalysisProfiler.Here();
        SeedRuntimeClassTypes(method); AnalysisProfiler.Here();
        SeedNewobjResults(method); AnalysisProfiler.Here();
        SeedMethodInfoTypes(method); AnalysisProfiler.Here();
        SeedComparisonResults(method); AnalysisProfiler.Here();
        SeedFloatLiterals(method); AnalysisProfiler.Here();
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            if (instruction is { OpCode: OpCode.NumericConvert,
                Operands: [LocalVariable destination, TypeAnalysisContext targetType, TypeAnalysisContext sourceType, var source] })
            {
                destination.Type = targetType; // exact native conversion contract, not a copy's inferred type
                if (!instruction.NativeIntegerSourceView && source is LocalVariable sourceLocal) SetTypeIfUnknown(sourceLocal, sourceType);
            }
        foreach(var instruction in method.ControlFlowGraph.Instructions)
            if(instruction is {OpCode:OpCode.Absolute,NativeFloatingPointSize:4 or 8,
                Operands:[LocalVariable destination,var source]})
            {
                var scalar=instruction.NativeFloatingPointSize==4?method.AppContext.SystemTypes.SystemSingleType:
                    method.AppContext.SystemTypes.SystemDoubleType;
                destination.Type=scalar;
                if(source is LocalVariable local)SetTypeIfUnknown(local,scalar);
            }

        // Everywhere there's a CallVoid after a Newobj, we can resolve the constructor call.
        MetadataResolver.ResolveConstructorCalls(method); AnalysisProfiler.Here();

        // Everything else is mutually enabling and so runs to a fixpoint: a typed receiver lets an
        // ambiguous call resolve, a resolved call types its return value and arguments, a typed base
        // lets a field offset resolve, a field load types its result, and any of those can be the
        // receiver/base of the next step. Resolutions and ordinary inference are monotonic; the
        // producer-authoritative scalar correction only increases a proven storage width.
        var changed = true;
        var loopCount = 0;
        var savedPostponed = postponedHolder; var savedFinal = holderFinal;
        postponedHolder = false; holderFinal = false; holderDepth++;
        try
        {
        while (changed)
        {
            if (MaxTypePropagationLoopCount != -1 && ++loopCount > MaxTypePropagationLoopCount)
                throw new DecompilerException($"Type and field resolution not settling! (looped {MaxTypePropagationLoopCount} times)");

            changed = false;
            changed |= MetadataResolver.ResolveCallsViaMethodInfo(method); AnalysisProfiler.Here();
            changed |= MethodInfoTailRecovery.Run(method); AnalysisProfiler.Here();
            changed |= MetadataResolver.ResolveAmbiguousCalls(method); AnalysisProfiler.Here();
            changed |= MetadataResolver.ResolveVirtualCalls(method); AnalysisProfiler.Here();
            changed |= PropagateFromCallParameters(method); AnalysisProfiler.Here();
            changed |= ArrayRecovery.RecoverSplitAccesses(method); AnalysisProfiler.Here();
            changed |= ArrayRecovery.RecoverStructComponents(method); AnalysisProfiler.Here();
            changed |= TypeTailRecovery.DerefWrappedReferences(method); AnalysisProfiler.Here();
            changed |= CheckedUnboxRecovery.Run(method); AnalysisProfiler.Here();
            changed |= MetadataResolver.ResolveFieldOffsets(method); AnalysisProfiler.Here();
            changed |= ScalarFieldLoadTypeRefinement.Run(method) > 0; AnalysisProfiler.Here();
            changed |= StackFieldRecovery.Run(method); AnalysisProfiler.Here();
            changed |= StackFieldZeroRecovery.Run(method); AnalysisProfiler.Here();
            changed |= RgctxResolver.Run(method); AnalysisProfiler.Here();
            // (gap-dispatch r3) an isinst helper whose class came from the RGCTX: typed only now (KeyFunctionRecovery ran before)
            changed |= KeyFunctionRecovery.RewriteLateIsInsts(method); AnalysisProfiler.Here();
            changed |= PropagateStaticFieldStorage(method); AnalysisProfiler.Here();
            changed |= TypeAddressedLocals(method); AnalysisProfiler.Here();
            // (gap-typetail r5 / gap-rejects r10) a pointer choosing between frame structs of one type: ref T
            changed |= StructAddressLocalRecovery.RunEarly(method) > 0; AnalysisProfiler.Here();
            changed |= PropagateTypesOnce(method); AnalysisProfiler.Here();
            // Copies/phis can acquire their exact Il2CppClass type only during
            // this fixpoint. Preserve newly proven allocation metadata before
            // constructor passes; do not infer it from a widened result local.
            changed |= NormalizePendingAllocations(method); AnalysisProfiler.Here();
            changed |= MetadataResolver.ResolveConstructorCalls(method); AnalysisProfiler.Here();
            // Only after all ordinary metadata constraints settle, recover a
            // proven integral induction cycle used as a managed array index.
            if (!changed) changed = ArrayIndexInductionRecovery.Run(method); AnalysisProfiler.Here();
            if (!changed) changed = BooleanConstantPhiRecovery.Run(method) > 0; AnalysisProfiler.Here();
            if (!changed) changed = ArrayRecovery.RecoverStructComponents(method, soleFieldOfUntyped: true); AnalysisProfiler.Here();
            // (gap-verify r10) locals whose holder struct waited for the other side of a whole memcpy (see WholeStructCopied):
            // once nothing else changes, type them from their own uses
            if (!changed && postponedHolder && !holderFinal) { holderFinal = true; changed = true; }
        }
        }
        finally { postponedHolder = savedPostponed; holderFinal = savedFinal; holderDepth--; }
    }

    // A type-metadata global load (Move local, typeof(T)) puts the runtime class pointer for T into
    // the local - an Il2CppClass*, not an instance of T. That is known exactly from the instruction,
    // so it is seeded as ground truth (overriding any prior guess) before the inference fixpoint,
    // rather than letting a monotonic pass first mistype the local as T itself.
    private static void SeedRuntimeClassTypes(MethodAnalysisContext method)
    {
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode != OpCode.Move || instruction.Operands.Count < 2)
                continue;

            if (instruction.Operands[0] is LocalVariable destination
                && instruction.Operands[1] is TypeAnalysisContext type and not (RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext))
                destination.Type = new RuntimeClassTypeAnalysisContext(type, type.DeclaringAssembly);
        }
    }

    private static void SeedNewobjResults(MethodAnalysisContext method)
    {
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode != OpCode.Newobj || instruction.Operands.Count < 2)
                continue;

            if (instruction.Operands[0] is LocalVariable destination && InstantiatedType(instruction.Operands[1]) is { } type)
            {
                destination.Type = type;
                // Later constructor recovery/IL emission needs the same proven
                // allocation type, not a raw Il2CppClass* local or its IntPtr IL.
                instruction.SetOperand(1, type);
            }
        }
    }

    private static TypeAnalysisContext? InstantiatedType(IOperand classOperand) =>
        TrivialConstructorRecovery.AllocationType(classOperand);

    public static bool NormalizePendingAllocations(MethodAnalysisContext method)
    {
        var changed = false;
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction is not { OpCode: OpCode.Newobj, Operands: [LocalVariable destination, var operand] }
                || operand is TypeAnalysisContext and not RuntimeClassTypeAnalysisContext
                || InstantiatedType(operand) is not { } type) continue;
            instruction.SetOperand(1, type);
            destination.Type = type;
            changed = true;
        }
        return changed;
    }

    // A method/field-metadata global load (Move local, methodof(M) / fieldof(F)) puts a MethodInfo*
    // or FieldInfo* into the local. MetadataResolver already resolved the address to a context naming
    // the member; that same context is the local's type (a runtime handle, recoverable via its
    // RepresentedMethod/RepresentedField).
    private static void SeedMethodInfoTypes(MethodAnalysisContext method)
    {
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode != OpCode.Move || instruction.Operands.Count < 2)
                continue;

            if (instruction.Operands[0] is LocalVariable destination
                && instruction.Operands[1] is RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext)
                destination.Type = (TypeAnalysisContext)instruction.Operands[1];
        }
    }

    // A comparison (CheckEqual, CheckLess, ...) writes a 0/1 result into its destination, so that local
    // is a System.Boolean regardless of what the compared operands are.
    private static void SeedComparisonResults(MethodAnalysisContext method)
    {
        var booleanType = method.AppContext.SystemTypes.SystemBooleanType;

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode is < OpCode.CheckEqual or > OpCode.CheckLessOrEqual)
                continue;

            if (instruction.Destination is LocalVariable destination)
                destination.Type = booleanType;
        }
    }
    
    // (gap-dispatch r5) a local that ends up holding only string literals (a phi of two literal slot loads, split per path after
    // SSA: `x = cond ? "pea" : "dia"`) stayed untyped - its null test then compared an object with an int (TitlePlayer.
    // GetTitleMoviePath). An untyped local every definition of which is a string literal or a copy of a string is a string.
    public static int TypeStringLiteralLocals(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var stringType = method.AppContext.SystemTypes.SystemStringType;
        var definitions = graph.Instructions.Where(i => i.Destination is LocalVariable { Type: null })
            .GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.ToList());
        var typed = 0;
        for (var grew = true; grew;)
        {
            grew = false;
            foreach (var (local, defs) in definitions)
            {
                if (local.Type != null || method.ParameterLocals.Contains(local)) continue;
                if (!defs.All(d => d is { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, StringLiteral] }
                        || d is { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, LocalVariable { Type.FullName: "System.String" }] })) continue;
                local.Type = stringType;
                typed++; grew = true;
            }
        }
        return typed;
    }

    //Handles typing of locals for ref/out params. Returns whether anything new was typed
    public static bool TypeAddressedLocals(MethodAnalysisContext method)
    {
        var changed = false;

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            // A recovered value_box helper reads storage of its represented
            // managed type. Its address may be exposed only after the late
            // array/SSA passes, after the ordinary type fixpoint has ended.
            // Keep the fact monotonic; never retag an already typed local.
            if (instruction is { OpCode: OpCode.Box, Operands: [_, TypeAnalysisContext boxedType,
                    AddressOf { Target: LocalVariable boxedStorage }] }
                && boxedType is not (RuntimeClassTypeAnalysisContext or RuntimeMethodInfoAnalysisContext
                    or RuntimeFieldInfoAnalysisContext or ByRefTypeAnalysisContext)
                && boxedType.FullName != "System.Void")
                changed |= SetTypeIfUnknown(boxedStorage, boxedType);

            if (!instruction.IsCall || instruction.Operands[0] is not MethodAnalysisContext calledMethod)
                continue;

            var firstArg = instruction.OpCode == OpCode.CallVoid ? 1 : 2;

            // the receiver of a value type's instance method is a pointer to the value
            if (!calledMethod.IsStatic && firstArg < instruction.Operands.Count
                && instruction.Operands[firstArg] is AddressOf { Target: LocalVariable receiver }
                && calledMethod.DeclaringType is { IsValueType: true } declaringType)
                changed |= SetTypeIfUnknown(receiver, AddressedType(method, receiver, declaringType, null));

            var paramOffset = firstArg + (calledMethod.IsStatic ? 0 : 1);

            for (var i = paramOffset; i < instruction.Operands.Count; i++)
            {
                var parameterIndex = i - paramOffset;
                if (parameterIndex > calledMethod.Parameters.Count - 1) // Probably MethodInfo*
                    continue;

                if (instruction.Operands[i] is AddressOf { Target: LocalVariable referenced }
                    && calledMethod.Parameters[parameterIndex].ParameterType is ByRefTypeAnalysisContext { ElementType: { } referencedType })
                {
                    // (gap-calls r15) a local that also holds a whole struct (a pair parameter spilled whole into its frame slot) whose
                    // first field is the referent: the ref is to that field (IlGenerator's ldflda), the local is the struct
                    // (gap-verify r10) or copied into whole by a memcpy of the larger struct (see WholeStructCopied)
                    changed |= SetTypeIfUnknown(referenced, AddressedType(method, referenced, referencedType, null));
                }
            }
        }

        return changed;
    }

    // (gap-calls r15) the struct type a local is given whole by a width-less move from a typed struct local (null if none, or several)
    private static TypeAnalysisContext? WholeStructHeld(MethodAnalysisContext method, LocalVariable local)
    {
        TypeAnalysisContext? found = null;
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            if (instruction is { OpCode: OpCode.Move, NativeReadSize: 0, NativeWriteSize: 0, Operands: [LocalVariable to, LocalVariable { Type: { IsValueType: true, IsEnumType: false } held }] }
                && ReferenceEquals(to, local) && !TypeSizes.IsScalarValueType(held))
            {
                if (found != null && !ReferenceEquals(found, held)) return null;
                found = held;
            }
        return found;
    }

    [System.ThreadStatic] private static bool postponedHolder, holderFinal;
    [System.ThreadStatic] private static int holderDepth;

    // (gap-calls r15 / gap-verify r10) the type an address use of `local` as a `referent` (a ref argument, a struct method's receiver)
    // gives it: the whole struct it holds when that struct's offset-0 field is the referent, else the referent itself. null: not yet
    // (inside the type fixpoint, a whole copy whose other side is still untyped - see WholeStructCopied)
    private static TypeAnalysisContext? AddressedType(MethodAnalysisContext method, LocalVariable local, TypeAnalysisContext referent, System.Func<IOperand, LocalVariable?>? addressed)
    {
        if (local.Type != null) return referent;
        if (WholeStructHeld(method, local) is { } held && FirstFieldIs(held, referent)) return held;
        if (WholeStructCopied(method, local, referent, addressed, out var wait) is { } copied) return copied;
        if (wait && holderDepth > 0 && !holderFinal) { postponedHolder = true; return null; }
        return referent;
    }

    // (gap-verify r10) a local that a libc memcpy/memmove copies WHOLE from or to storage of a struct type U (n = sizeof(U) bytes,
    // more than the referent's) whose offset-0 field is the referent: the local is a U, its address that field's address
    // (SoftwareKeyboard.OpenInternal: memcpy(&arg, &_showKeyboardArg, 184), then Swkbd.MakePreset(&arg, ..) = ref arg.keyboardConfig;
    // typed as the 136-byte KeyboardConfig, the copy into ShowKeyboard's by-value ShowKeyboardArg lost the 48 bytes after it).
    // wait: such a copy whose other side is not typed yet. Copies naming two different U: none.
    private static TypeAnalysisContext? WholeStructCopied(MethodAnalysisContext method, LocalVariable local, TypeAnalysisContext referent, System.Func<IOperand, LocalVariable?>? addressed, out bool wait)
    {
        wait = false;
        var copies = NativeStructCopyRecovery.CopyAddresses();
        if (copies.Count == 0) return null;
        var referentSize = referent.IsValueType ? TypeSizes.UnboxedSize(referent, 8) : 8;
        if (referentSize <= 0) return null;
        bool Points(IOperand operand) => operand is AddressOf { Target: LocalVariable direct } ? ReferenceEquals(direct, local)
            : addressed?.Invoke(operand) is { } indirect && ReferenceEquals(indirect, local);
        TypeAnalysisContext? found = null;
        var waiting = false;
        foreach (var call in method.ControlFlowGraph!.Instructions)
        {
            if (call.OpCode is not (OpCode.Call or OpCode.CallVoid) || call.Operands.Count < 4
                || call.Operands[0] is not Immediate target || !copies.Contains(target.UnsignedValue)) continue;
            var first = call.OpCode == OpCode.Call ? 2 : 1;
            if (call.Operands.Count < first + 3) continue;
            IOperand other;
            if (Points(call.Operands[first])) other = call.Operands[first + 1];
            else if (Points(call.Operands[first + 1])) other = call.Operands[first];
            else continue;
            if (ConstantSize(method, call.Operands[first + 2]) is not { } size || size <= referentSize) continue;
            var otherLocal = other is AddressOf { Target: LocalVariable direct } ? direct : addressed?.Invoke(other);
            TypeAnalysisContext? type;
            if (otherLocal != null) type = otherLocal.Type;
            else if (other is LocalVariable { Type: null }) type = null;
            else if (other is LocalVariable { Type: ByRefTypeAnalysisContext { ElementType: var byRef } }) type = byRef;
            else if (other is LocalVariable { Type: PointerTypeAnalysisContext { ElementType: var pointee } }) type = pointee;
            else return null;
            if (type == null) { waiting = true; continue; }
            if (!type.IsValueType || type.IsEnumType || TypeSizes.UnboxedSize(type, 8) != size || !FirstFieldIs(type, referent)) return null;
            if (found != null && !TrivialConstructorRecovery.SameType(found, type)) return null;
            found = type;
        }
        if (waiting) { wait = true; return null; }
        return found;
    }

    // an immediate, or a local defined once as one
    private static long? ConstantSize(MethodAnalysisContext method, IOperand operand)
    {
        if (operand is Immediate immediate) return immediate.Value;
        if (operand is not LocalVariable local) return null;
        long? value = null;
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            if (instruction.Destination is LocalVariable defined && ReferenceEquals(defined, local))
            {
                if (value != null || instruction is not { OpCode: OpCode.Move, Operands: [_, Immediate constant] }) return null;
                value = constant.Value;
            }
        return value;
    }

    private static bool FirstFieldIs(TypeAnalysisContext holder, TypeAnalysisContext referent)
        => holder is not GenericInstanceTypeAnalysisContext && !holder.HasAnyGenericParameters() && !TrivialConstructorRecovery.SameType(holder, referent)
           && holder.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0).OrderBy(f => f.Offset).FirstOrDefault() is { Offset: 0 } head
           && TrivialConstructorRecovery.SameType(head.FieldType, referent);

    // Fills in a local's type only when it is currently unknown, keeping propagation monotonic (a
    // type, once set, is never changed) so the fixpoint terminates. Returns whether it set anything.
    private static bool SetTypeIfUnknown(LocalVariable local, TypeAnalysisContext? type)
    {
        if (type == null || local.Type != null)
            return false;

        // A bare generic definition (Foo`1) is not a managed value type
        // annotation. A later MethodInfo/virtual-call resolution can provide
        // Foo<T>; prematurely accepting the definition permanently poisons
        // this monotonic fixpoint. Explicit generic instances, including ones
        // containing the current method's T, remain valid evidence.
        if(type is not GenericInstanceTypeAnalysisContext && type.GenericParameters.Count>0)
            return false;

        local.Type = type;
        return true;
    }

    // the one class whose handle every definition of the local is (typeof(C), directly or through phis / copies), or null
    private static TypeAnalysisContext? ClassHandleOf(Graphs.ISILControlFlowGraph cfg, LocalVariable local, HashSet<LocalVariable> seen)
    {
        if (!seen.Add(local) || seen.Count > 16) return null;
        TypeAnalysisContext? found = null;
        var any = false;
        foreach (var definition in cfg.Instructions)
        {
            if (!ReferenceEquals(definition.Destination, local)) continue;
            any = true;
            TypeAnalysisContext? here = definition switch
            {
                { OpCode: OpCode.Move, Operands: [_, TypeAnalysisContext klass] } => klass,
                { OpCode: OpCode.Move, Operands: [_, LocalVariable { Type: RuntimeClassTypeAnalysisContext { RepresentedType: var represented } }] } => represented,
                { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] } => ClassHandleOf(cfg, copied, seen),
                { OpCode: OpCode.Phi } => definition.Operands.Skip(1).All(o => o is LocalVariable) ? PhiHandle(cfg, definition, seen) : null,
                _ => null
            };
            if (here == null || found != null && !ReferenceEquals(found, here) && found.FullName != here.FullName) return null;
            found = here;
        }
        return any ? found : null;
    }

    private static TypeAnalysisContext? PhiHandle(Graphs.ISILControlFlowGraph cfg, Instruction phi, HashSet<LocalVariable> seen)
    {
        TypeAnalysisContext? found = null;
        foreach (LocalVariable input in phi.Operands.Skip(1))
        {
            if (seen.Contains(input)) continue;   // a loop back to a value already being proven
            var here = input.Type is RuntimeClassTypeAnalysisContext { RepresentedType: var represented } ? represented : ClassHandleOf(cfg, input, seen);
            if (here == null || found != null && found.FullName != here.FullName) return null;
            found = here;
        }
        return found;
    }

    private static bool PropagateStaticFieldStorage(MethodAnalysisContext method)
    {
        var staticFieldsOffset = RuntimeMetadataLayout.For(method).StaticFields;
        var changed = false;

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode != OpCode.Move || instruction.Operands.Count < 2)
                continue;

            if (instruction.Operands[0] is not LocalVariable destination || destination.Type is StaticFieldStorageTypeAnalysisContext)
                continue;

            if (instruction.Operands[1] is not MemoryOperand { Index: null, Scale: 0 } memory || memory.Addend != staticFieldsOffset)
                continue;

            TypeAnalysisContext? owner = memory.Base is LocalVariable { Type: RuntimeClassTypeAnalysisContext { RepresentedType: var typed } } ? typed : null;
            // (gap-classmeta) a class pointer the class-init check left in a register shared with other values: a local (or a phi of
            // locals) every definition of which is the handle of one class C, typed by its other lives (this, a stale argument) -
            // still C's class, so [it + static_fields] is C's static storage (SecretBaseController.OnUpdate: GameController)
            if (owner == null && memory.Base is LocalVariable untyped)
                owner = ClassHandleOf(method.ControlFlowGraph!, untyped, new HashSet<LocalVariable>());
            if (owner == null)
                continue;

            destination.Type = new StaticFieldStorageTypeAnalysisContext(owner, owner.DeclaringAssembly);
            changed = true;
        }

        return changed;
    }

    // A single propagation sweep over every move and phi. Returns whether it filled in any type.
    private static bool PropagateTypesOnce(MethodAnalysisContext method)
    {
        var changed = false;
        Dictionary<LocalVariable, LocalVariable>? copySources = null;
        HashSet<LocalVariable>? livePhis = null;

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            switch (instruction.OpCode)
            {
                case OpCode.Move:
                    changed |= PropagateMove(instruction, method.AppContext.Binary.PointerSizeBytes);
                    break;
                case OpCode.Phi:
                    // (gap-memory r18) a phi whose value nothing but other such phis reads (a register reused for unrelated values
                    // across a loop: SceneBrowser.Open's X21 holds a bool flag in one loop and a SceneEntity / String in an inner
                    // one) carries no value: its type is not pushed BACK into its inputs (that made the inner loop's SceneEntity an
                    // Int32); forward typing and handle webs stay as they were
                    livePhis ??= LivePhis(method);
                    copySources ??= CopySources(method);
                    changed |= PropagatePhi(instruction, copySources,
                            backward: instruction.Operands[0] is not LocalVariable phiResult || livePhis.Contains(phiResult))
                        || PropagateHandlePhiWeb(instruction, method);
                    break;
                case OpCode.Add or OpCode.Subtract or OpCode.Multiply:
                    changed |= PropagateArithmetic(instruction, method) || PropagateScalarIntegerArithmetic(instruction,method);
                    break;
                case OpCode.Divide or OpCode.Modulo:
                    changed |= PropagateArithmetic(instruction, method) || PropagateIntegerResult(instruction, method);
                    break;
                case OpCode.And or OpCode.Or or OpCode.Xor or OpCode.Not or OpCode.Negate
                    or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned:
                    changed |= PropagateBooleanResult(instruction, method) || PropagateFloatNegate(instruction, method)
                        || PropagateIntegerResult(instruction, method);
                    break;
            }
        }

        return changed;
    }

    // ARM flag temporaries are real 0/1 values. Excluding bool from integer
    // inference is necessary, but leaving !flag / flag & flag untyped makes
    // their CIL locals default to object and produces invalid CIL at branches.
    private static bool PropagateBooleanResult(Instruction instruction, MethodAnalysisContext method)
    {
        if (instruction.Operands[0] is not LocalVariable { Type: null } destination)
            return false;

        static bool Boolean(IOperand operand) => operand is LocalVariable { Type.FullName: "System.Boolean" };
        static bool BooleanConstant(IOperand operand) => operand is Immediate { Value: 0 or 1 };

        // (gap-verify F3) ~flag is -1 / -2: an integer of the native width, not a bool
        if (instruction is { OpCode: OpCode.Not, NativeBitwiseNot: true })
            return Boolean(instruction.Operands[1]) && SetTypeIfUnknown(destination, instruction.NativeLogicalSize == 8
                ? method.AppContext.SystemTypes.SystemInt64Type : method.AppContext.SystemTypes.SystemInt32Type);
        var isBoolean = instruction.OpCode == OpCode.Not && Boolean(instruction.Operands[1]);
        if (instruction.OpCode is OpCode.And or OpCode.Or or OpCode.Xor && instruction.Operands.Count == 3)
            isBoolean = Boolean(instruction.Operands[1]) && (Boolean(instruction.Operands[2]) || BooleanConstant(instruction.Operands[2]))
                || Boolean(instruction.Operands[2]) && BooleanConstant(instruction.Operands[1]);
        return isBoolean && SetTypeIfUnknown(destination, method.AppContext.SystemTypes.SystemBooleanType);
    }

    // (BDSP fork) -x of a float is that float (fneg s0, s0): an untyped negation became an object local (stores F into O)
    private static bool PropagateFloatNegate(Instruction instruction, MethodAnalysisContext method)
        => instruction is { OpCode: OpCode.Negate, Operands: [LocalVariable { Type: null } destination, var value] }
           && FloatOperandType(value, method) is { } floatType && SetTypeIfUnknown(destination, floatType);

    // A local assigned a float/double literal (a lifted rodata constant load) is that float type
    private static void SeedFloatLiterals(MethodAnalysisContext method)
    {
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode != OpCode.Move || instruction.Operands[0] is not LocalVariable destination)
                continue;

            destination.Type = instruction.Operands[1] switch
            {
                FloatLiteral => method.AppContext.SystemTypes.SystemSingleType,
                DoubleLiteral => method.AppContext.SystemTypes.SystemDoubleType,
                _ => destination.Type,
            };
        }
    }

    // Arithmetic on a float operand is float arithmetic, so the result is that float type.
    private static bool PropagateArithmetic(Instruction instruction, MethodAnalysisContext method)
    {
        if (instruction.Operands is not [LocalVariable { Type: null } destination, var left, var right])
            return false;

        if ((FloatOperandType(left, method) ?? FloatOperandType(right, method)) is not { } floatType)
            return false;

        return SetTypeIfUnknown(destination, floatType);
    }

    // An integer operand makes the result an integer. A bool operand counts as the 0/1 int32 it is on the stack (IntegerResultType,
    // 7e0a107). Bitwise flag logic over bools and 0/1 constants is PropagateBooleanResult's.
    private static bool PropagateScalarIntegerArithmetic(Instruction instruction,MethodAnalysisContext method)
    {
        if(instruction.Operands is not [LocalVariable {Type:null} destination,var left,var right]) return false;
        var leftType=IntegerResultType(left,method);
        var rightType=IntegerResultType(right,method);
        var type=leftType ?? rightType;
        if(type==null) return false;
        var nativeWidth=instruction.NativeArithmeticSize;
        if(nativeWidth is 4 or 8)
        {
            // A native ADD X is an I8 computation even when both source
            // metadata values happen to be I4. Do not truncate before a Phi.
            if((leftType==null && left is not Immediate) || (rightType==null && right is not Immediate))return false;
            // Native bits do not declare managed unsignedness. Keep canonical
            // signed index temporaries for affine array analysis; the CIL
            // emitter separately preserves W-result zero extension.
            return SetTypeIfUnknown(destination,nativeWidth==8?method.AppContext.SystemTypes.SystemInt64Type
                :method.AppContext.SystemTypes.SystemInt32Type);
        }
        bool Compatible(IOperand operand,TypeAnalysisContext? known)
            => known?.FullName==type.FullName || known==null && operand is Immediate immediate
                && (type.FullName=="System.Int64" || immediate.Value is >=int.MinValue and <=int.MaxValue);
        // Unlike bitwise flag inference, integer + unknown/reference is NOT
        // evidence of integer arithmetic: it may be a native pointer address.
        if(!Compatible(left,leftType) || !Compatible(right,rightType)) return false;
        return SetTypeIfUnknown(destination,type);
    }

    private static bool PropagateIntegerResult(Instruction instruction, MethodAnalysisContext method)
    {
        if (instruction.Operands[0] is not LocalVariable { Type: null } destination)
            return false;

        for (var i = 1; i < instruction.Operands.Count; i++)
            if (IntegerResultType(instruction.Operands[i], method) is { } integerType)
                return SetTypeIfUnknown(destination, integerType);

        return false;
    }

    private static TypeAnalysisContext? IntegerResultType(IOperand operand, MethodAnalysisContext method)
    {
        var type = operand switch
        {
            LocalVariable { Type: { } localType } => localType,
            FieldReference field => field.Field.FieldType,
            _ => null,
        };

        // Enum values occupy the evaluation stack using their metadata-backed
        // integral representation. Arithmetic temporaries are integers, not
        // boxed objects or new enum declarations. Missing metadata stays unknown.
        if (type is { IsEnumType: true })
            type = type.EnumUnderlyingType;

        return type?.FullName switch
        {
            "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16"
                or "System.Int32" or "System.UInt32" or "System.Char" => method.AppContext.SystemTypes.SystemInt32Type,
            "System.Int64" or "System.UInt64" => method.AppContext.SystemTypes.SystemInt64Type,
            // (BDSP 2026-11-30) a bool in arithmetic is the 0/1 int32 it is on the stack and in the register: inlined
            // `(flag ? 1 : 0) + (flag2 ? 1 : 0)` (FlagWork.BadgeCount) left its sums untyped -> object locals (graft verify)
            "System.Boolean" => method.AppContext.SystemTypes.SystemInt32Type,
            _ => null,
        };
    }

    private static TypeAnalysisContext? FloatOperandType(IOperand operand, MethodAnalysisContext method) =>
        operand switch
        {
            FloatLiteral => method.AppContext.SystemTypes.SystemSingleType,
            DoubleLiteral => method.AppContext.SystemTypes.SystemDoubleType,
            LocalVariable { Type: { FullName: "System.Single" } single } => single,
            LocalVariable { Type: { FullName: "System.Double" } @double } => @double,
            _ => null,
        };

    private static bool PropagateMove(Instruction move, int pointerSize)
    {
        var destination = move.Operands[0];
        var source = move.Operands[1];
        if(destination is LocalVariable defaultLocal && source is DefaultStructValue defaultValue)
            return SetTypeIfUnknown(defaultLocal,defaultValue.Type);

        // Move local, local: copy a known type in whichever direction is missing it.
        if (destination is LocalVariable destLocal && source is LocalVariable sourceLocal)
        {
            // A 16-byte vector chunk of a 40-byte returned struct is not the
            // entire struct. Only an explicitly logical copy (width zero) or
            // an exact-width native move may transmit that aggregate type.
            bool Fits(TypeAnalysisContext? type)
            {
                if (type?.IsValueType != true || TypeSizes.IsScalarValueType(type)) return true;
                var size = TypeSizes.UnboxedSize(type, pointerSize);
                return (move.NativeReadSize == 0 || move.NativeReadSize == size)
                    && (move.NativeWriteSize == 0 || move.NativeWriteSize == size);
            }
            if (!Fits(destLocal.Type) || !Fits(sourceLocal.Type)) return false;
            return SetTypeIfUnknown(destLocal, sourceLocal.Type) || SetTypeIfUnknown(sourceLocal, destLocal.Type);
        }

        // Move local, field: a field load types its result with the field's type. This is the edge
        // that lets the loaded value go on to be the base of a further field access.
        if (destination is LocalVariable loadDest && source is FieldReference loadField)
            return SetTypeIfUnknown(loadDest, loadField.Field.FieldType);

        if (destination is LocalVariable arrayDest && source is ArrayAccess { Array.Type: SzArrayTypeAnalysisContext arrayType })
            return SetTypeIfUnknown(arrayDest,arrayType.ElementType);

        if (destination is LocalVariable lengthDest && source is ArrayLength length)
            return SetTypeIfUnknown(lengthDest,length.Array.Type!.AppContext.SystemTypes.SystemInt32Type);

        // Move field, local: a field store types the stored value with the field's type.
        if (destination is FieldReference storeField && source is LocalVariable storeSource)
            return SetTypeIfUnknown(storeSource, storeField.Field.FieldType);

        // An element of T[] is a T, whether we loaded it (reference arrays) or only computed its address
        if (destination is LocalVariable { Type: null } elementDest
            && source is MemoryOperand { Base: LocalVariable { Type: SzArrayTypeAnalysisContext { ElementType: { } elementType } } } elementAccess
            && (elementAccess.Index != null || elementAccess.Addend >= 4L * pointerSize))
        {
            // A scalar component of an inline struct is not the whole struct.
            // Keep its type unresolved until exact field/width proof is found.
            var size = elementType.IsValueType ? TypeSizes.UnboxedSize(elementType, pointerSize) : pointerSize;
            if (move.NativeReadSize > 0 && move.NativeReadSize != size) return false;
            return SetTypeIfUnknown(elementDest, elementType);
        }

        // Move local, [byref]: dereferencing a managed pointer to a reference type yields that referent
        if (destination is LocalVariable { Type: null } scalarDest
            && source is MemoryOperand { Index: null, Scale: 0, Addend: 0,
                Base: LocalVariable { Type: ByRefTypeAnalysisContext { ElementType: { } scalarType } } }
            && TypeSizes.IsScalarValueType(scalarType) && move.NativeReadSize > 0
            && move.NativeReadSize == TypeSizes.UnboxedSize(scalarType, pointerSize))
            return SetTypeIfUnknown(scalarDest, scalarType);

        // (gap-verify r3) Move local, [byref S] reading all of a struct larger than 16 bytes at once: the whole S (a by-value argument
        // copy assembled from the referent, ArgumentAggregateAssembly's `copy = [ref]` - NexPlugin's AsyncResultInt callbacks handed
        // GetAsyncResult(*asyncResult) an untyped object local). No single field read is that wide; a field of the same size
        // as the struct (a one-field wrapper) is excluded by the size floor
        if (destination is LocalVariable { Type: null } wholeDest
            && source is MemoryOperand { Index: null, Scale: 0, Addend: 0,
                Base: LocalVariable { Type: ByRefTypeAnalysisContext { ElementType: { IsValueType: true, IsEnumType: false } wholeType } } }
            && !TypeSizes.IsScalarValueType(wholeType) && wholeType is not GenericInstanceTypeAnalysisContext && !wholeType.HasAnyGenericParameters()
            && TypeSizes.UnboxedSize(wholeType, pointerSize) is > 16 and var wholeSize && move.NativeReadSize == wholeSize)
            return SetTypeIfUnknown(wholeDest, wholeType);

        // Move local, [byref]: dereferencing a managed pointer to a reference type yields that referent
        // (a struct byref accesses fields directly with no deref, so this only fires for class referents).
        if (destination is LocalVariable { Type: null } derefDest
            && source is MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable { Type: ByRefTypeAnalysisContext { ElementType: { IsValueType: false } referent } } })
            return SetTypeIfUnknown(derefDest, referent);

        // Move local, [obj]: offset 0 of a reference-typed value is its klass pointer.
        if (destination is LocalVariable { Type: null } klassDest
            && source is MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable { Type: { } baseType } }
            && baseType is not (RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext or ByRefTypeAnalysisContext
                // (BDSP fork) an unmanaged pointer points at data, not an object header: *(byte*)p is no klass
                or PointerTypeAnalysisContext)
            && !baseType.IsValueType)
            return SetTypeIfUnknown(klassDest, new RuntimeClassTypeAnalysisContext(baseType, baseType.DeclaringAssembly));

        return false;
    }

    // A phi is a copy from each predecessor's value, so types flow both ways across it - mirroring
    // the bidirectional Move copies it decays into once SSA is destroyed.
    // (BDSP 2026-12-01) A runtime handle (typeof(T) / static fields) hoisted before a loop reaches its uses through a phi
    // CYCLE (v144 = phi(klass, v112); v112 = phi(v144, v144)): no phi ever has all inputs typed. Type the whole web when
    // every input from outside it is the same handle; an unknown or different outside input still blocks it.
    private static bool PropagateHandlePhiWeb(Instruction phi, MethodAnalysisContext method)
    {
        if (phi.Operands[0] is not LocalVariable { Type: null } start
            || !phi.Operands.Skip(1).Any(o => o is LocalVariable { Type: RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext })) return false;
        var phis = method.ControlFlowGraph!.Instructions.Where(i => i.OpCode == OpCode.Phi && i.Operands[0] is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Operands[0]).Where(g => g.Count() == 1).ToDictionary(g => g.Key, g => g.Single());
        var web = new HashSet<LocalVariable> { start }; var work = new Stack<LocalVariable>(); work.Push(start);
        var outside = new List<IOperand>();
        while (work.Count > 0)
        {
            if (!phis.TryGetValue(work.Pop(), out var definition)) return false;
            foreach (var input in definition.Operands.Skip(1))
            {
                if (input is LocalVariable local && phis.ContainsKey(local) && local.Type == null)
                { if (web.Add(local)) work.Push(local); }
                else outside.Add(input);
                if (web.Count > 32) return false;
            }
        }
        if (outside.Count == 0 || outside.Any(o => o is not LocalVariable { Type: RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext })) return false;
        var known = ((LocalVariable)outside[0]).Type!;
        bool Same(TypeAnalysisContext? other) => (known, other) switch
        {
            (RuntimeClassTypeAnalysisContext a, RuntimeClassTypeAnalysisContext b) => TrivialConstructorRecovery.SameType(a.RepresentedType, b.RepresentedType),
            (StaticFieldStorageTypeAnalysisContext a, StaticFieldStorageTypeAnalysisContext b) => TrivialConstructorRecovery.SameType(a.OwnerType, b.OwnerType),
            _ => false
        };
        if (!outside.All(o => Same(((LocalVariable)o).Type))) return false;
        foreach (var member in web) member.Type = known;
        return true;
    }

    // phi results something other than a dead phi reads (a phi read by a live phi is live); a phi web read only by itself is dead
    private static HashSet<LocalVariable> LivePhis(MethodAnalysisContext method)
    {
        var phis = method.ControlFlowGraph!.Instructions.Where(i => i.OpCode == OpCode.Phi && i.Operands.Count > 0 && i.Operands[0] is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Operands[0]).ToDictionary(g => g.Key, g => g.ToList());
        static void Locals(IOperand? operand, List<LocalVariable> into)
        {
            switch (operand)
            {
                case LocalVariable l: into.Add(l); break;
                case MemoryOperand m: Locals(m.Base, into); Locals(m.Index, into); break;
                case FieldReference f: into.Add(f.Local); Locals(f.Parent, into); break;
                case AddressOf a: Locals(a.Target, into); break;
                case ArrayAccess a: into.Add(a.Array); Locals(a.Index, into); break;
                case ArrayLength a: into.Add(a.Array); break;
            }
        }
        var live = new HashSet<LocalVariable>();
        var work = new Stack<LocalVariable>();
        var read = new List<LocalVariable>();
        // read by a real instruction (any operand but a plain destination)
        foreach (var instruction in method.ControlFlowGraph.Instructions)
        {
            if (instruction.OpCode == OpCode.Phi) continue;
            read.Clear();
            for (var k = 0; k < instruction.Operands.Count; k++)
            {
                // (2026-12-04 gap-boot r2) an unresolved indirect call lists every argument register (X0-X7, V0-V7): only its
                // target is known to be read. A register reused across a loop (BattleViewUISystem.Apply: X2 the BtlvPos counter
                // for one virtual call, a BTL_POKEPARAM for the next) otherwise kept its loop-head phi live, which typed the
                // counter BTL_POKEPARAM before the virtual call was resolved
                if (instruction.OpCode == OpCode.IndirectCall && k > 0) continue;
                var operand = instruction.Operands[k];
                if (k == 0 && instruction.Destination != null && ReferenceEquals(operand, instruction.Destination)) continue;
                Locals(operand, read);
            }
            foreach (var local in read)
                if (phis.ContainsKey(local) && live.Add(local)) work.Push(local);
        }
        // a live phi's phi inputs are live
        while (work.Count > 0)
            foreach (var definition in phis[work.Pop()])
                foreach (var input in definition.Operands.Skip(1).OfType<LocalVariable>())
                    if (phis.ContainsKey(input) && live.Add(input)) work.Push(input);
        // non-phi locals are not this function's business: everything that is not a phi counts as live
        return new HashSet<LocalVariable>(method.ControlFlowGraph.Instructions.Where(i => i.Destination is LocalVariable)
            .Select(i => (LocalVariable)i.Destination!).Where(l => !phis.ContainsKey(l)).Concat(live));
    }

    // (gap-calls r8) locals defined by a plain copy of another local (Move a, b), by their only definition
    private static Dictionary<LocalVariable, LocalVariable> CopySources(MethodAnalysisContext method)
    {
        var sources = new Dictionary<LocalVariable, LocalVariable>();
        var defined = new HashSet<LocalVariable>();
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.Destination is not LocalVariable written) continue;
            if (!defined.Add(written)) { sources.Remove(written); continue; }
            if (instruction is { OpCode: OpCode.Move, Operands: [_, LocalVariable source] } && instruction.NativeReadSize == 0 && instruction.NativeWriteSize == 0)
                sources[written] = source;
        }
        foreach (var twice in sources.Keys.Where(k => !defined.Contains(k)).ToList()) sources.Remove(twice);
        return sources;
    }

    internal static bool PropagatePhi(Instruction phi, Dictionary<LocalVariable, LocalVariable>? copySources = null, bool backward = true)
    {
        if (phi.Operands[0] is not LocalVariable destination)
            return false;

        // Runtime handles describe pointer PROVENANCE, not managed value
        // compatibility. One known input must not turn an unrelated array
        // element address on another edge into String.static_fields, then
        // erase that edge when ResolveFieldOffsets replaces the dereference.
        static bool Handle(TypeAnalysisContext? type) => type is RuntimeClassTypeAnalysisContext
            or StaticFieldStorageTypeAnalysisContext or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext;
        var inputs = phi.Operands.Skip(1).OfType<LocalVariable>().ToArray();
        if (Handle(destination.Type) || inputs.Any(v => Handle(v.Type)))
        {
            if (inputs.Length != phi.Operands.Count - 1 || inputs.Length == 0) return false;
            var known = inputs[0].Type;
            bool Same(TypeAnalysisContext? other) => (known, other) switch
            {
                // (BDSP 2026-11-30) structurally: each RGCTX resolution instantiates its own Foo<T> context for the same type
                (RuntimeClassTypeAnalysisContext a, RuntimeClassTypeAnalysisContext b) => TrivialConstructorRecovery.SameType(a.RepresentedType, b.RepresentedType),
                (StaticFieldStorageTypeAnalysisContext a, StaticFieldStorageTypeAnalysisContext b) => TrivialConstructorRecovery.SameType(a.OwnerType, b.OwnerType),
                (RuntimeMethodInfoAnalysisContext a, RuntimeMethodInfoAnalysisContext b) => ReferenceEquals(a.RepresentedMethod, b.RepresentedMethod),
                (RuntimeFieldInfoAnalysisContext a, RuntimeFieldInfoAnalysisContext b) => ReferenceEquals(a.RepresentedField, b.RepresentedField),
                _ => false
            };
            if (!Handle(known) || !inputs.All(v => Same(v.Type))
                || destination.Type != null && !Same(destination.Type)) return false;
            // Never push a provenance annotation backward into an unknown edge.
            return SetTypeIfUnknown(destination, known);
        }

        var changed = false;

        // Forward: an untyped phi result takes the type of any typed input.
        if (destination.Type == null)
        {
            for (var i = 1; i < phi.Operands.Count; i++)
            {
                if (phi.Operands[i] is LocalVariable { Type: { } inputType })
                {
                    changed = SetTypeIfUnknown(destination, inputType);
                    break;
                }
            }
        }

        // Backward: a typed phi result types each of its still-untyped inputs - (gap-calls r8) except an input that is a plain
        // copy of an already typed local: the copy gives it that type (an allocation of one class merged with allocations of
        // others: TitlePlayer.OnUpdate's iterators, Sequencer.Start(x) after the join - the phi's first type made every input that
        // class, and the object's own field stores resolved against the wrong class)
        if (destination.Type != null && backward)
        {
            for (var i = 1; i < phi.Operands.Count; i++)
            {
                if (phi.Operands[i] is LocalVariable input
                    && !(copySources != null && copySources.TryGetValue(input, out var copied) && copied.Type != null))
                    changed |= SetTypeIfUnknown(input, destination.Type);
            }
        }

        return changed;
    }

    private static bool PropagateFromCallParameters(MethodAnalysisContext method)
    {
        var changed = false;

        // A lea and the call it's passed to are still separate here. The address only gets folded into the
        // call later, so an argument's address-of has to be found through the local carrying it.
        var addressesOf = new Dictionary<LocalVariable, LocalVariable>();
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode == OpCode.Move
                && instruction.Operands[0] is LocalVariable pointer
                && instruction.Operands[1] is AddressOf { Target: LocalVariable pointee })
                addressesOf[pointer] = pointee;
        }
        // (gap-verify r10) the address plus 0 is the address (a frame region read as memory: `x0 = &region + 0` for a ref argument)
        for (var grewAdd = addressesOf.Count > 0; grewAdd;)
        {
            grewAdd = false;
            foreach (var instruction in method.ControlFlowGraph.Instructions)
                if (instruction is { OpCode: OpCode.Add, Operands: [LocalVariable sum, LocalVariable based, Immediate { Value: 0 }] }
                    && !addressesOf.ContainsKey(sum) && addressesOf.TryGetValue(based, out var basePointee))
                { addressesOf[sum] = basePointee; grewAdd = true; }
        }
        // (gap-verify r3) a phi whose every input is the address of one and the same local carries that address too: several
        // paths each build the same stack temporary and join at one constructor call (get_currentPeriodOfDayEx: five arms zero
        // the ValueTuple`3 slot, set X0 = &slot and jump to the shared .ctor(X0, ..) - the slot stayed untyped, so object)
        for (var grew = addressesOf.Count > 0; grew;)
        {
            grew = false;
            foreach (var instruction in method.ControlFlowGraph.Instructions)
            {
                if (instruction is not { OpCode: OpCode.Phi, Operands: [LocalVariable joined, _, ..] } || addressesOf.ContainsKey(joined))
                    continue;
                LocalVariable? common = null;
                for (var i = 1; i < instruction.Operands.Count; i++)
                {
                    if (instruction.Operands[i] is not LocalVariable input || !addressesOf.TryGetValue(input, out var pointee)
                        || common != null && !ReferenceEquals(common, pointee))
                    {
                        common = null;
                        break;
                    }
                    common = pointee;
                }
                if (common != null)
                {
                    addressesOf[joined] = common;
                    grew = true;
                }
            }
        }

        // (gap-verify r3) a phi of the addresses of DIFFERENT locals (one `out bool` argument register filled with &a on one path
        // and &b on another before the shared call: FieldPlayerEntity.ProcessSequence's JumpCalculator.Process(dt, out finished)):
        // each of those locals is what the parameter refers to
        var addressSets = new Dictionary<LocalVariable, List<LocalVariable>>();
        foreach (var instruction in method.ControlFlowGraph.Instructions)
        {
            if (instruction is not { OpCode: OpCode.Phi, Operands: [LocalVariable joined, _, ..] } || addressesOf.ContainsKey(joined)) continue;
            var pointees = new List<LocalVariable>();
            for (var i = 1; i < instruction.Operands.Count && pointees != null; i++)
                if (instruction.Operands[i] is LocalVariable input && addressesOf.TryGetValue(input, out var pointee)) pointees.Add(pointee);
                else pointees = null;
            if (pointees is { Count: > 1 }) addressSets[joined] = pointees.Distinct().ToList();
        }

        LocalVariable? Addressed(IOperand operand) => operand switch
        {
            AddressOf { Target: LocalVariable direct } => direct,
            LocalVariable local when addressesOf.TryGetValue(local, out var indirect) => indirect,
            _ => null
        };

        foreach (var instruction in method.ControlFlowGraph.Instructions)
        {
            if (!instruction.IsCall)
                continue;

            if (instruction.Operands[0] is not MethodAnalysisContext calledMethod)
                continue;

            // Return value: a constructor yields its declaring type, otherwise the declared return type.
            if (instruction.Destination is LocalVariable returnValue)
            {
                var producedType = calledMethod.Name is ".ctor" or ".cctor" ? calledMethod.DeclaringType : calledMethod.ReturnType;

                if (producedType != method.AppContext.SystemTypes.SystemVoidType)
                    changed |= SetTypeIfUnknown(returnValue, producedType);
            }


            // Call operands
            // 0. Target
            // 1. ReturnValue
            // 2. thisParam
            // ... parameters

            // CallVoid operands
            // 0. Target
            // 1. thisParam
            // ... parameters
            var thisParamIndex = instruction.OpCode == OpCode.CallVoid ? 1 : 2;

            // 'this' param
            if (!calledMethod.IsStatic
                && instruction.Operands[thisParamIndex] is LocalVariable thisParam)
            {
                changed |= SetTypeIfUnknown(thisParam, calledMethod.DeclaringType);
            }

            // Value type instance method, first arg is address of value, but we need to type the value
            if (!calledMethod.IsStatic
                && Addressed(instruction.Operands[thisParamIndex]) is { } addressedReceiver
                && calledMethod.DeclaringType is { IsValueType: true } valueType)
            {
                // (gap-calls r15) a local holding a whole struct whose first field is the receiver: the struct (see TypeAddressedLocals)
                changed |= SetTypeIfUnknown(addressedReceiver, AddressedType(method, addressedReceiver, valueType, Addressed));
            }

            // Remaining arguments map positionally onto the callee's declared parameters.
            var paramOffset = calledMethod.IsStatic ? 1 : 2;
            if (instruction.OpCode == OpCode.Call) // Skip the return value operand
                paramOffset += 1;

            for (var i = paramOffset; i < instruction.Operands.Count; i++)
            {
                var parameterIndex = i - paramOffset;
                if (parameterIndex > calledMethod.Parameters.Count - 1) // Probably MethodInfo*
                    continue;

                var parameterType = calledMethod.Parameters[parameterIndex].ParameterType;

                if (parameterType is ByRefTypeAnalysisContext { ElementType: { } referencedType }
                    && Addressed(instruction.Operands[i]) is { } referenced)
                {
                    // (gap-calls r15) the whole struct the local holds, when the ref is to its first field (see TypeAddressedLocals)
                    changed |= SetTypeIfUnknown(referenced, AddressedType(method, referenced, referencedType, Addressed));
                    continue;
                }
                if (parameterType is ByRefTypeAnalysisContext { ElementType: { } setReferent }
                    && instruction.Operands[i] is LocalVariable joinedAddress && addressSets.TryGetValue(joinedAddress, out var referencedSet))
                {
                    foreach (var each in referencedSet) changed |= SetTypeIfUnknown(each, setReferent);
                    // (the joined address itself is still typed as the parameter below)
                }

                // (gap-calls r15) the address of a local handed to a T** / T* parameter (Adapter.GetRecvData(void** ppRecv) given
                // &recvData): the local is a T* / T - it was typed from an unrelated use instead (BTL_CLIENT.SubProc_AI_SelectPokemon:
                // BtlRule, and the pointer it receives read as the enum's value__)
                if (parameterType is PointerTypeAnalysisContext { ElementType: { } pointee } && Addressed(instruction.Operands[i]) is { } pointed)
                {
                    changed |= SetTypeIfUnknown(pointed, pointee);
                    continue;
                }

                if (instruction.Operands[i] is LocalVariable local)
                    changed |= SetTypeIfUnknown(local, parameterType);
            }
        }

        return changed;
    }

    private static void PropagateFromParameters(MethodAnalysisContext method)
    {
        // 'this'
        if (!method.IsStatic)
        {
            var thisLocal = method.ParameterLocals.FirstOrDefault(p => p.IsThis);
            if (thisLocal != null)
                thisLocal.Type = method.DeclaringType is { GenericParameters.Count: > 0 } generic
                    ? new GenericInstanceTypeAnalysisContext(generic, generic.GenericParameters)
                    : method.DeclaringType;
        }

        if (method.ParameterLocals.FirstOrDefault(p => p.IsMethodInfo) is { } methodInfoLocal && method.DeclaringType is { } owner)
            methodInfoLocal.Type = new RuntimeMethodInfoAnalysisContext(method, owner.DeclaringAssembly);

        if (method.Parameters.Count == 0)
            return;

        // Normal params
        var parameters = method.ParameterLocals.Where(p => !p.IsThis && !p.IsMethodInfo).ToArray();
        // CreateAll records metadata ordinals even when earlier incoming
        // registers are unused and have no SSA local. Never compact that
        // sparse list back onto parameter zero. Legacy injected contexts may
        // supply a complete, ordered, unindexed list; only that unambiguous
        // full-list contract retains positional typing.
        var completeUnindexed = parameters.Length == method.Parameters.Count
            && parameters.Distinct().Count() == parameters.Length
            && parameters.All(p => p.ParameterIndex == -1);
        for (var i = 0; i < parameters.Length; i++)
        {
            var local = parameters[i];
            var ordinal = completeUnindexed ? i : local.ParameterIndex;
            if (ordinal < 0 || ordinal >= method.Parameters.Count) continue;
            local.Type = method.Parameters[ordinal].ParameterType;
        }
    }

    private static void PropagateFromReturn(MethodAnalysisContext method)
    {
        var returns = method.ControlFlowGraph!.Instructions.Where(i => i.OpCode == OpCode.Return);

        foreach (var instruction in returns)
        {
            if (instruction.Operands.Count == 1 && instruction.Operands[0] is LocalVariable local)
                local.Type = method.ReturnType;
        }
    }
}
