using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using ElementType = AsmResolver.PE.DotNet.Metadata.Tables.ElementType;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils.AsmResolver;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core;

public static class IlGenerator
{
    private const string HelpersNamespace = "Cpp2ILInjected";
    private const string HelpersTypeName = "Cpp2ILHelpers";
    private const string NoteIssueMethodName = "NoteDecompilerIssue";

    // Primitive array opcodes give the evaluation stack its CLI normalized
    // type (for example Char/UInt16 -> int32), with the declared load/store
    // width and signedness. Do not substitute enum/struct/generic/reference
    // element tokens: their exact type contract must stay explicit.
    internal static void EmitArrayElement(CilInstructionCollection instructions, TypeSignature type, bool store)
    {
        CilOpCode? primitive = type is CorLibTypeSignature core ? (store ? core.ElementType switch
        {
            ElementType.Boolean or ElementType.I1 or ElementType.U1 => CilOpCodes.Stelem_I1,
            ElementType.Char or ElementType.I2 or ElementType.U2 => CilOpCodes.Stelem_I2,
            ElementType.I4 or ElementType.U4 => CilOpCodes.Stelem_I4,
            ElementType.I8 or ElementType.U8 => CilOpCodes.Stelem_I8,
            ElementType.I or ElementType.U => CilOpCodes.Stelem_I,
            ElementType.R4 => CilOpCodes.Stelem_R4,
            ElementType.R8 => CilOpCodes.Stelem_R8,
            _ => (CilOpCode?)null
        } : core.ElementType switch
        {
            ElementType.I1 => CilOpCodes.Ldelem_I1,
            ElementType.Boolean or ElementType.U1 => CilOpCodes.Ldelem_U1,
            ElementType.I2 => CilOpCodes.Ldelem_I2,
            ElementType.Char or ElementType.U2 => CilOpCodes.Ldelem_U2,
            ElementType.I4 => CilOpCodes.Ldelem_I4,
            ElementType.U4 => CilOpCodes.Ldelem_U4,
            ElementType.I8 or ElementType.U8 => CilOpCodes.Ldelem_I8,
            ElementType.I or ElementType.U => CilOpCodes.Ldelem_I,
            ElementType.R4 => CilOpCodes.Ldelem_R4,
            ElementType.R8 => CilOpCodes.Ldelem_R8,
            _ => (CilOpCode?)null
        }) : null;
        if (primitive.HasValue) instructions.Add(primitive.Value);
        else instructions.Add(store ? CilOpCodes.Stelem : CilOpCodes.Ldelem, type.ToTypeDefOrRef());
    }

    public static void InjectHelpersType(ApplicationAnalysisContext appContext)
    {
        var helpersType = appContext.InjectTypeIntoAllAssemblies(
            HelpersNamespace,
            HelpersTypeName,
            // (BDSP 2026-12-02) System.Object as the parent: with none, CoreCLR throws TypeLoadException in every method that calls the
            // marker (2,248 in the game assembly) - the editor and a whole-assembly player load them, not only spliced bodies
            appContext.SystemTypes.SystemObjectType,
            TypeAttributes.Public | TypeAttributes.Class | TypeAttributes.Abstract | TypeAttributes.Sealed);

        helpersType.InjectMethodToAllAssemblies(
            NoteIssueMethodName,
            appContext.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static,
            [appContext.SystemTypes.SystemStringType]);
    }

    public static void GenerateIl(MethodAnalysisContext context, MethodDefinition definition)
    {
        try { GenerateIlCore(context, definition); }
        finally { _homes = null; _deferredConstructors = null; _caughtValues = null; _typeLocals = null; _signExtendSite = null; }   // never keep a (possibly huge) graph alive past its method (gen-mem: nor the method itself - a pool thread outlives the run)
    }

    // (BDSP fixpass-C 2026-12-02) locals that may hold an exception caught by a native-EH handler (TryRegionLayout's catch
    // markers), through copies, phis and casts. IL2CPP's raise helper keeps an exception's existing stack trace, so a raise of
    // a caught exception (a finally's IL2CPP_RETHROW_IF_UNHANDLED, `throw;`, a typed catch's mismatch) is a rethrow - an IL
    // `throw` of it reset the trace to the catching method (AssetManager.Update's foreach finally hid SequenceFile.Cast's NRE
    // for five rounds).
    [System.ThreadStatic] private static HashSet<LocalVariable>? _caughtValues;

    private static HashSet<LocalVariable> CaughtValues(MethodAnalysisContext context, TryRegionLayout layout)
    {
        var caught = new HashSet<LocalVariable>(ReferenceEqualityComparer.Instance);
        foreach (var item in layout.Items)
            if (item.CaughtCall.Operands.ElementAtOrDefault(1) is LocalVariable value) caught.Add(value);
        if (caught.Count == 0) return caught;
        var instructions = context.ControlFlowGraph!.Instructions;
        for (var grown = true; grown;)
        {
            grown = false;
            foreach (var instruction in instructions)
            {
                if (instruction.Destination is not LocalVariable destination || caught.Contains(destination)) continue;
                var from = instruction.OpCode switch
                {
                    OpCode.Move => instruction.Operands.Skip(1).Take(1),
                    OpCode.Phi => instruction.Operands.Skip(1),
                    OpCode.IsInst or OpCode.CastClass => instruction.Operands.Skip(2).Take(1),
                    _ => [],
                };
                if (from.Any(o => o is LocalVariable l && caught.Contains(l))) { caught.Add(destination); grown = true; }
            }
        }
        // a caught exception kept in memory (a field, a frame slot the analysis left as memory) and a raise of a value read from
        // memory: possibly the same exception raised again, not provably - refused rather than emitted as a trace-resetting throw
        static bool Memory(IOperand? o) => o is FieldReference or MemoryOperand or StackOffset or PointerAccess or ArrayAccess;
        if (instructions.Any(i => i.OpCode == OpCode.Move && Memory(i.Destination) && i.Operands.Count > 1
                                  && i.Operands[1] is LocalVariable stored && caught.Contains(stored)))
        {
            var loaded = new HashSet<LocalVariable>(ReferenceEqualityComparer.Instance);
            foreach (var instruction in instructions)
                if (instruction.OpCode == OpCode.Move && instruction.Destination is LocalVariable target && instruction.Operands.Count > 1
                    && Memory(instruction.Operands[1]))
                    loaded.Add(target);
            if (instructions.Any(i => i.OpCode == OpCode.Throw && i.Operands is [var thrown]
                                      && (thrown is FieldReference || thrown is LocalVariable l && loaded.Contains(l) && !caught.Contains(l))))
                throw new DecompilerException("Native exception handlers: a caught exception kept in memory and a raise of a value read from memory (a rethrow not provable)");
        }
        return caught;
    }

    // a raise of a possibly caught exception (CaughtValues): non-null exceptions go through ExceptionDispatchInfo.Capture(e).Throw(),
    // which keeps the trace they were first thrown with (the handlers are `stloc; leave`, so the raise is never inside an IL
    // catch where `rethrow` would do); anything else (null, a non-Exception) keeps the plain `throw`, as before
    private static void EmitPreservingRethrow(LocalVariable thrown, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        var instructions = method.CilMethodBody!.Instructions;
        var factory = method.DeclaringModule!.CorLibTypeFactory;
        var exceptionType = factory.CorLibScope.CreateTypeReference("System", "Exception");
        var dispatchType = factory.CorLibScope.CreateTypeReference("System.Runtime.ExceptionServices", "ExceptionDispatchInfo");
        var capture = dispatchType.CreateMemberReference("Capture",
            MethodSignature.CreateStatic(dispatchType.ToTypeSignature(false), [exceptionType.ToTypeSignature(false)]));
        var dispatch = dispatchType.CreateMemberReference("Throw", MethodSignature.CreateInstance(factory.Void));
        var plain = new CilInstructionLabel();
        LoadOperand(thrown, method, locals, writeLine);
        instructions.Add(CilOpCodes.Isinst, exceptionType);
        instructions.Add(CilOpCodes.Brfalse, plain);
        LoadOperand(thrown, method, locals, writeLine);
        instructions.Add(CilOpCodes.Castclass, exceptionType);
        instructions.Add(CilOpCodes.Call, capture);
        instructions.Add(CilOpCodes.Callvirt, dispatch);
        var before = instructions.Count;
        LoadOperand(thrown, method, locals, writeLine);
        plain.Instruction = instructions[before];
    }

    // (gap-calls r7) constructor calls that are their allocation's newobj (and that allocation itself, mapped to itself)
    [System.ThreadStatic] private static Dictionary<Instruction, Instruction>? _deferredConstructors;
    // (gap-verify) klass-pointer locals that only take part in exact type tests: CIL System.Type locals (see ExactTypeLocals)
    [System.ThreadStatic] private static HashSet<LocalVariable>? _typeLocals;

    private static void GenerateIlCore(MethodAnalysisContext context, MethodDefinition definition)
    {
        var assembly = context.DeclaringType!.DeclaringAssembly;
        var module = definition.DeclaringModule!;
        var factory = module.CorLibTypeFactory;

        var noteIssueContext = assembly
            .GetTypeByFullName($"{HelpersNamespace}.{HelpersTypeName}")?.Methods.FirstOrDefault(m => m.Name == NoteIssueMethodName);

        var writeLine = noteIssueContext != null
            ? noteIssueContext.ToMethodDescriptor()
            : factory.CorLibScope
                .CreateTypeReference("System", "Console")
                .CreateMemberReference("WriteLine", MethodSignature.CreateStatic(factory.Void, [factory.String]));

        // (BDSP fork) copies into locals nothing reads (a coalesced register that only receives) are not emitted
        UnreadCopyRemoval.Run(context);
        // (gap-verify r3) dead copies of a value of another kind into a coalesced local (see DeadMismatchedStoreRemoval)
        Cpp2IL.Core.Analysis.DeadMismatchedStoreRemoval.Run(context);

        // Change branch targets to instructions
        foreach (var instruction in context.ControlFlowGraph!.Blocks.SelectMany(block => block.Instructions))
        {
            if (instruction.Operands.Count > 0 && instruction.Operands[0] is Block target)
            {
                if (target.Instructions.Count > 0)
                    instruction.SetOperand(0, target.Instructions[0]);
            }
        }

        var body = new CilMethodBody()
        {
            InitializeLocals = true, // Without this ILSpy does: CompilerServices.Unsafe.SkipInit(out object obj);
            ComputeMaxStackOnBuild = false // Checked after all branch fixups; incomplete bodies remain explicit diagnostics.
        };

        definition.CilMethodBody = body;

        // Make sure context.Locals actually has all locals (idk why it doesn't sometimes)
        // (BDSP 2026-12-02) membership from a set beside the list (same order of additions): List.Contains per operand was
        // quadratic on huge methods
        var knownLocals = new HashSet<LocalVariable>(context.Locals, ReferenceEqualityComparer.Instance);
        foreach (var operand in context.ControlFlowGraph.Instructions.SelectMany(i => i.Operands))
        {
            LocalVariable? local = null;

            if (operand is FieldReference field)
                local = field.Local;

            if (operand is LocalVariable local2)
                local = local2;

            if (operand is MemoryOperand memory && memory.Base is LocalVariable local3)
                local = local3;

            var elementOperand = operand is AddressOf { Target: ArrayAccess elementAddress } ? elementAddress : operand;

            if (elementOperand is ArrayAccess arrayAccess)
            {
                local = arrayAccess.Array;

                if (arrayAccess.Index is LocalVariable index && knownLocals.Add(index))
                    context.Locals.Add(index);
            }

            if (operand is ArrayLength arrayLength)
                local = arrayLength.Array;

            if (operand is AddressOf { Target: LocalVariable addressed })
                local = addressed;

            if (operand is AddressOf { Target: FieldReference addressedField } && addressedField.RequiresReceiver)
                local = addressedField.Local;

            if (local != null && knownLocals.Add(local))
                context.Locals.Add(local);
        }

        // Map ISIL locals to IL
        Dictionary<LocalVariable, CilLocalVariable> locals = [];
        AnalysisProfiler.Here();
        _typeLocals = ExactTypeLocals(context);
        foreach (var local in context.Locals)
        {
            TypeSignature ilType;

            if (_typeLocals.Contains(local))
                ilType = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "Type").ToTypeSignature(false);
            // Use object if type couldn't be determined, or if it's void, which no locals sig can hold
            else if (local.Type != null && local.Type != context.AppContext.SystemTypes.SystemVoidType)
                ilType = local.Type.ToTypeSignature();
            else
                ilType = module.CorLibTypeFactory.Object;

            var ilLocal = new CilLocalVariable(ilType);
            body.LocalVariables.Add(ilLocal);
            locals.Add(local, ilLocal);
        }

        /* foreach (var instruction in context.ControlFlowGraph!.Instructions)
        {
            body.Instructions.Add(CilOpCodes.Ldstr, instruction.ToString());
            body.Instructions.Add(CilOpCodes.Call, _importer!.ImportMethod(_writeLine!));
        }
        body.Instructions.Add(CilOpCodes.Ldstr, "-------------------------------------------------------------------------");
        body.Instructions.Add(CilOpCodes.Call, _importer!.ImportMethod(_writeLine!)); */

        // Generate IL
        Dictionary<Instruction, List<CilInstruction>> instructionMap = [];
        Dictionary<Block, CilInstruction> blockEntryMap = [];
        List<(CilInstruction BranchInstruction, Block TargetBlock)> pendingBlockBranchFixups = [];

        // CFG/BFS execution order is not necessarily the block emission order.
        // Identify calls absorbed by native allocation->CIL newobj BEFORE any
        // block is emitted, otherwise a ctor emitted earlier survives twice.
        var absorbedConstructors = new HashSet<Instruction>();
        _homes = (context.ControlFlowGraph, Homes(context.ControlFlowGraph));
        foreach(var allocation in context.ControlFlowGraph.Instructions.Where(i=>i.OpCode==OpCode.Newobj))
        {
            if(allocation.Operands is not [_,TypeAnalysisContext allocatedType]
                || FindConstructorCall(context,allocation) is not {Operands:[MethodAnalysisContext ctor,_,..]} call
                || Cpp2IL.Core.Analysis.TrivialConstructorRecovery.BindConstructorOwner(ctor,allocatedType)==null) continue;
            if(!absorbedConstructors.Add(call))
                throw new DecompilerException("ambiguous constructor allocation binding");
        }
        // (gap-calls r7) one allocation, its constructor call duplicated onto several exclusive paths (a shared native tail the
        // analysis split per predecessor: `new Action(this, cond ? A : B)` with the csel of two method pointers became two
        // Action..ctor calls). Nothing reads the object before its constructor on any path, so each call site is the allocation:
        // `newobj` there with that call's own arguments, nothing at the native allocation. Unproven shapes stay refused.
        _deferredConstructors=new Dictionary<Instruction,Instruction>();
        foreach(var allocation in context.ControlFlowGraph.Instructions.Where(i=>i.OpCode==OpCode.Newobj))
        {
            if(allocation.Operands is not [LocalVariable allocatedLocal,TypeAnalysisContext allocatedType]
                || FindConstructorCall(context,allocation)!=null) continue;
            var (calls,viaAlias,usedBefore)=FindConstructorCalls(context,allocation);
            if(calls.Count<2 || viaAlias || usedBefore
                || calls.Any(c=>c.OpCode!=OpCode.CallVoid || absorbedConstructors.Contains(c) || _deferredConstructors.ContainsKey(c)
                    || c.Operands is not [MethodAnalysisContext ctor,..] || !ReferenceEquals(c.Operands[1],allocatedLocal)
                    || Cpp2IL.Core.Analysis.TrivialConstructorRecovery.BindConstructorOwner(ctor,allocatedType)==null))
                continue;
            foreach(var call in calls)_deferredConstructors[call]=allocation;
            _deferredConstructors[allocation]=allocation;
        }
        // (gap-dispatch) a fused newobj loads its arguments at the allocation: right only when every argument already holds its
        // value there. One (re)defined between the allocation and its constructor call (an HFA argument assembled right before
        // the call: new TaskVectorControl(vecFrom, vecTo, ..) in SeqComFunc_MoveSpecialPos read unassigned Vector3 temps; or a
        // value computed after the allocation) is not: then the call site is the allocation (as above), when nothing reads the
        // object before its constructor
        foreach(var allocation in context.ControlFlowGraph.Instructions.Where(i=>i.OpCode==OpCode.Newobj).ToList())
        {
            if(allocation.Operands is not [LocalVariable allocatedLocal,TypeAnalysisContext allocatedType]
                || _deferredConstructors.ContainsKey(allocation)
                || FindConstructorCall(context,allocation) is not {OpCode:OpCode.CallVoid,Operands:[MethodAnalysisContext ctor,..]} call
                || !ReferenceEquals(call.Operands[1],allocatedLocal) || _deferredConstructors.ContainsKey(call)
                || Cpp2IL.Core.Analysis.TrivialConstructorRecovery.BindConstructorOwner(ctor,allocatedType) is not { } bound) continue;
            var (calls,viaAlias,usedBefore)=FindConstructorCalls(context,allocation);
            if(calls.Count!=1 || viaAlias || usedBefore) continue;
            // (gap-verify r3) an argument passed by address counts too: the struct behind `ref param` filled between the allocation
            // and the call (createServerCommandExecutor: the SetupParam copy assembled right before .ctor(ref param) - fused at the
            // allocation, the ctor got a param with only its first field set, and every battle NRE'd in UpdateIllusion)
            var arguments=call.Operands.Skip(2).Take(bound.Parameters.Count)
                .Select(a=>a is AddressOf{Target:LocalVariable addressed}?addressed:a as LocalVariable).OfType<LocalVariable>().ToHashSet();
            if(arguments.Count==0 || !DefinedBetween(context.ControlFlowGraph,allocation,call,arguments)) continue;
            absorbedConstructors.Remove(call);
            _deferredConstructors[call]=allocation;
            _deferredConstructors[allocation]=allocation;
        }

        // (BDSP 2026-11-30) native try regions: each try's blocks contiguous (span entry first), handlers after everything
        _homes = null;   // the layout may move blocks and instructions
        var tryLayout = TryRegionLayout.Prepare(context);
        _caughtValues = CaughtValues(context, tryLayout);
        // (2026-12-02) nested regions: TryRegionLayout.Order gives the blocks with try open/close and handler-start steps
        var order = tryLayout.Order(context.ControlFlowGraph!);
        _homes = (context.ControlFlowGraph!, Homes(context.ControlFlowGraph!));
        AnalysisProfiler.Here();
        var tryStartIndex = new Dictionary<TryRegionLayout.Item, int>();
        var handlerStartIndex = new Dictionary<TryRegionLayout.Item, int>();

        // (BDSP 2026-12-01) The entry block emits nothing; IL starts at the first emitted block. When that is not the entry's
        // successor (a loop header laid out after the return: PlayerWork.GenerateUniqueId's do { Random.Range } while (r == 0)
        // became "return default"), jump to it. Dropped below when it targets the very next instruction.
        CilInstruction? entryBridge = null;
        if (context.ControlFlowGraph.EntryBlock.Successors.Where(s => s != context.ControlFlowGraph.ExitBlock).ToList() is [var entrySuccessor])
        {
            entryBridge = definition.CilMethodBody!.Instructions.Add(CilOpCodes.Br, new CilInstructionLabel());
            pendingBlockBranchFixups.Add((entryBridge, entrySuccessor));
        }

        var tryEndAtHandler = new HashSet<TryRegionLayout.Item>();
        for (var step = 0; step < order.Count; step++)
        {
            var (kind, stepBlock, stepItem) = order[step];
            switch (kind)
            {
                case TryRegionLayout.StepKind.Open:
                    tryStartIndex[stepItem!] = definition.CilMethodBody!.Instructions.Count;
                    continue;
                case TryRegionLayout.StepKind.Close:
                    // a nested try ends where its handler starts; an outermost one at a marker before the next block
                    if (step + 1 < order.Count && order[step + 1] is (TryRegionLayout.StepKind.Handler, _, var next) && ReferenceEquals(next, stepItem))
                        tryEndAtHandler.Add(stepItem!);
                    else stepItem!.TryEndMarker = definition.CilMethodBody!.Instructions.Add(CilOpCodes.Nop);
                    continue;
                case TryRegionLayout.StepKind.Handler:
                    handlerStartIndex[stepItem!] = definition.CilMethodBody!.Instructions.Count;
                    continue;
            }
            var block = stepBlock!;

            if (block == context.ControlFlowGraph.EntryBlock || block == context.ControlFlowGraph.ExitBlock)
                continue;

            if (block.Instructions.Count == 0)
                continue;

            foreach (var instruction in block.Instructions)
            {
                var generated = absorbedConstructors.Contains(instruction) || tryLayout.IsMarker(instruction)
                    ? new List<CilInstruction> { definition.CilMethodBody!.Instructions.Add(CilOpCodes.Nop) }
                    : tryLayout.CaughtBy(instruction) != null ? StoreCaughtException(instruction, definition, locals, writeLine)
                    : GenerateInstructions(instruction, context, definition, locals, writeLine);
                if (AnalysisProfiler.Active) AnalysisProfiler.HereAs("emit " + instruction.OpCode);
                instructionMap.Add(instruction, generated);

                if (!blockEntryMap.ContainsKey(block) && generated.Count > 0)
                    blockEntryMap[block] = generated[0];
            }

            var lastInstruction = block.Instructions.Last();
            
            if (lastInstruction.OpCode == OpCode.ConditionalJump)
            {
                var trueTarget = TryResolveJumpTargetBlock(lastInstruction, context.ControlFlowGraph);
                var falseSuccessor = block.Successors.FirstOrDefault(s => s != trueTarget && s != context.ControlFlowGraph.ExitBlock);
                if (falseSuccessor == null) continue;
                var bridge = new CilInstruction(CilOpCodes.Br, new CilInstructionLabel());
                definition.CilMethodBody!.Instructions.Add(bridge);
                pendingBlockBranchFixups.Add((bridge, falseSuccessor));
            }

            else if (lastInstruction.OpCode != OpCode.Jump && lastInstruction.OpCode != OpCode.Return && lastInstruction.OpCode != OpCode.IndirectJump)
            {
                var successor = block.Successors.FirstOrDefault(s => s != context.ControlFlowGraph.ExitBlock);
                if (successor == null) continue;
                var bridge = new CilInstruction(CilOpCodes.Br, new CilInstructionLabel());
                definition.CilMethodBody!.Instructions.Add(bridge);
                pendingBlockBranchFixups.Add((bridge, successor));
            }
        }
        foreach (var (item, index) in tryStartIndex) item.TryStart = definition.CilMethodBody!.Instructions[index];
        foreach (var (item, index) in handlerStartIndex) item.HandlerStart = definition.CilMethodBody!.Instructions[index];
        foreach (var item in tryEndAtHandler) item.TryEndMarker = item.HandlerStart;
        AnalysisProfiler.Here();

        // Set IL branch targets
        foreach (var kvp in instructionMap)
        {
            var instruction = kvp.Key;
            var il = kvp.Value;
            if (tryLayout.IsMarker(instruction)) continue;

            if (instruction.OpCode == OpCode.Jump || instruction.OpCode == OpCode.ConditionalJump)
            {
                var ilBranch = il.First(i => i.OpCode == CilOpCodes.Br || i.OpCode == CilOpCodes.Brtrue);

                if (instruction.Operands[0] is Block targetBlock)
                {
                    context.AddWarning($"Branch target block not in cfg: {instruction} ({targetBlock})");
                    ilBranch.OpCode = CilOpCodes.Nop;
                    ilBranch.Operand = null;
                    continue;
                }

                var target = (Instruction)instruction.Operands[0];

                if (!instructionMap.ContainsKey(target))
                {
                    context.AddWarning($"Branch target not in ISIL to IL map: {instruction} --- {target}");
                    ilBranch.OpCode = CilOpCodes.Nop;
                    ilBranch.Operand = null;
                    continue;
                }

                ilBranch.Operand = new CilInstructionLabel(instructionMap[target][0]);
            }
        }
        
        foreach (var (branchInstruction, targetBlock) in pendingBlockBranchFixups)
        {
            var target = ResolveBlockEntryInstruction(targetBlock, blockEntryMap);
            if (target == null)
            {
                context.AddWarning($"Unable to resolve branch target block: {targetBlock}");
                branchInstruction.OpCode = CilOpCodes.Nop;
                branchInstruction.Operand = null;
                continue;
            }

            branchInstruction.Operand = new CilInstructionLabel(target);
        }
        if (entryBridge != null && definition.CilMethodBody!.Instructions is var emitted && emitted.Count > 1
            && ReferenceEquals(emitted[0], entryBridge)
            && (entryBridge.Operand is not CilInstructionLabel { Instruction: { } first } || ReferenceEquals(first, emitted[1])))
            emitted.RemoveAt(0);

        tryLayout.Finish(context, definition, module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "Exception"));
        AnalysisProfiler.Here();

        // Add analysis warnings
        var instructions = body.Instructions;
        foreach (var warning in context.AnalysisWarnings)
        {
            instructions.Add(CilOpCodes.Ldstr, Diagnostic("Warning: " + warning));
            instructions.Add(CilOpCodes.Call, writeLine);
        }

        // DLL_IL_RECOVERY must emit a valid header for balanced recovered CIL.
        // Keep incomplete bodies diagnostic rather than suppressing their error
        // or preventing unrelated methods from being recovered.
        AnalysisProfiler.Here();
        if (!TryFinalizeMaxStack(body))
        {
            const string warning = "CIL evaluation stack is unbalanced; body is not compile-verified.";
            context.AddWarning(warning);
            instructions.Add(CilOpCodes.Ldstr, Diagnostic("Warning: " + warning));
            instructions.Add(CilOpCodes.Call, writeLine);
        }

        // (BDSP fork 2026-12-02) A body with a decompiler issue is not recovered: its placeholders (`ldc.i4.0; conv.i` for an
        // unmanaged load stored into a struct field, a dropped store's `pop`, a nop'd branch) are ill-typed or wrong, and a
        // runtime that loads the whole assembly (the editor, a whole-assembly player) JITs it: CoreCLR's JIT crashed on such
        // bodies (genCodeForCpBlkUnroll) and ran the rest. The body now starts by noting every issue (the harness reads them as
        // the reason) and throwing; the partial IL stays after the throw, unreachable - the JIT imports only reachable code, and
        // the harness still matches compiler-generated members by it. CPP2IL_KEEP_MARKER_BODIES=1 leaves the body as it was.
        if (System.Environment.GetEnvironmentVariable("CPP2IL_KEEP_MARKER_BODIES") != "1"
            && instructions.Any(i => i.OpCode.Code == CilCode.Call && ReferenceEquals(i.Operand, writeLine)))
        {
            var notes = instructions.Select((i, n) => (i, n))
                .Where(p => p.i.OpCode.Code == CilCode.Ldstr && p.i.Operand is string && p.n + 1 < instructions.Count
                    && instructions[p.n + 1].OpCode.Code == CilCode.Call && ReferenceEquals(instructions[p.n + 1].Operand, writeLine))
                .Select(p => (string)p.i.Operand!).Distinct().ToList();
            var notSupported = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "NotSupportedException")
                .CreateMemberReference(".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.String]));
            var prefix = new List<CilInstruction>();
            foreach (var note in notes)
            {
                prefix.Add(new CilInstruction(CilOpCodes.Ldstr, note));
                prefix.Add(new CilInstruction(CilOpCodes.Call, writeLine));
            }
            prefix.Add(new CilInstruction(CilOpCodes.Ldstr, "Cpp2IL: body not recovered (decompiler issues noted above)"));
            prefix.Add(new CilInstruction(CilOpCodes.Newobj, notSupported));
            prefix.Add(new CilInstruction(CilOpCodes.Throw));
            for (var n = prefix.Count - 1; n >= 0; n--) instructions.Insert(0, prefix[n]);
            body.MaxStack = (ushort)System.Math.Max((int)body.MaxStack, 2);
        }
    }

    internal static bool TryFinalizeMaxStack(CilMethodBody body)
    {
        try
        {
            var maximum = body.ComputeMaxStack();
            body.MaxStack = maximum;
            return true;
        }
        catch (StackImbalanceException)
        {
            return false;
        }
    }

    // Limit so we don't run into the 16mb limit (see AsmResolver issue #775)
    private static string Diagnostic(string message) 
        => message.Length <= 250 ? message : message[..250] + "窶ｦ";
    
    private static Block? TryResolveJumpTargetBlock(Instruction jumpInstruction, ISILControlFlowGraph cfg)
    {
        if (jumpInstruction.Operands.Count == 0)
            return null;

        if (jumpInstruction.Operands[0] is Block targetBlock)
            return targetBlock;

        if (jumpInstruction.Operands[0] is Instruction targetInstruction)
        {
            // (BDSP 2026-12-02) the first block holding it, from the homes map (FindBlockByInstruction's answer, not its scan)
            if (_homes is var (homesGraph, homes) && ReferenceEquals(homesGraph, cfg))
                return homes.TryGetValue(targetInstruction, out var home) ? home.Block : null;
            return cfg.FindBlockByInstruction(targetInstruction);
        }

        return null;
    }

    private static CilInstruction? ResolveBlockEntryInstruction(Block block,
        Dictionary<Block, CilInstruction> blockEntryMap, HashSet<Block>? visited = null)
    {
        if (blockEntryMap.TryGetValue(block, out var target))
            return target;

        visited ??= [];
        if (!visited.Add(block))
            return null;

        foreach (var successor in block.Successors)
        {
            var resolved = ResolveBlockEntryInstruction(successor, blockEntryMap, visited);
            if (resolved != null)
                return resolved;
        }
        return null;
    }

    // the native catch's `xN = wrapper->ex`: the handler starts with the exception on the stack
    private static List<CilInstruction> StoreCaughtException(Instruction caught, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        var all = method.CilMethodBody!.Instructions;
        var before = all.Count;
        StoreToOperand(caught.Operands[1], method, locals, writeLine);
        return all.Skip(before).ToList();
    }

    // (gap-verify r6) report-only CPP2IL_SIGNEXT_REPORT=<file>: every sign-extending widening (conv.i8 / conv.i) of a SIGNED
    // narrower integer the generator emits, with the native address of the instruction and of each definition of the widened
    // local - natively a W-register write zero-extends, so a widened value whose definitions are all 32-bit writes (no ldrsw /
    // sxtw / sbfx) is (long)(uint)x, and conv.i8 is wrong once it reaches 2^31 (analysis script gapwork/verify/r6/signext.py)
    [System.ThreadStatic] private static (MethodAnalysisContext Context, Instruction Instruction)? _signExtendSite;
    private static readonly string? SignExtendReport = System.Environment.GetEnvironmentVariable("CPP2IL_SIGNEXT_REPORT");
    private static readonly object SignExtendLock = new();
    private static void ReportSignExtension(IOperand operand, string via)
    {
        if (SignExtendReport == null || _signExtendSite is not { } site) return;
        var definitions = operand is LocalVariable local && site.Context.ControlFlowGraph is { } graph
            ? string.Join(",", graph.Instructions.Where(i => i.Destination is LocalVariable d && ReferenceEquals(d, local)).Select(i => i.NativeAddress.ToString("X") + "=" + i.ToString().Replace("\t", " ").Replace(",", ";")))
            : operand is Immediate immediate ? "imm:" + immediate.Value : "?";
        lock (SignExtendLock)
            System.IO.File.AppendAllText(SignExtendReport, $"{site.Context.UnderlyingPointer:X}\t{site.Context.FullName}\t{site.Instruction.NativeAddress:X}\t{via}\t{operand}\t{definitions}\n");
    }

    // (gap-verify r6) an Int32-typed local whose every definition is a 32-bit native add / sub / mul / logic op with an unsigned
    // 32-bit operand (`subs w20, w0, w8` of two uints; native W results zero-extend), read where a 64-bit integer is expected
    // with no conversion of its own (an explicit sxtw is a NumericConvert and keeps conv.i8): (long)(uint)x, conv.u8 - conv.i8
    // turned a difference >= 2^31 negative (LevelUpPokemonPanel.LevelUp's addExp into the Int64 coroutine field)
    private static bool UnsignedWordValue(IOperand operand)
    {
        if (operand is not LocalVariable { Type.FullName: "System.Int32" } local || _signExtendSite is not { Context.ControlFlowGraph: { } graph }) return false;
        var any = false;
        foreach (var definition in graph.Instructions)
        {
            if (definition.Destination is not LocalVariable d || !ReferenceEquals(d, local)) continue;
            if (!(definition.OpCode is OpCode.Add or OpCode.Subtract or OpCode.Multiply && definition.NativeArithmeticSize == 4
                    || definition.OpCode is OpCode.And or OpCode.Or or OpCode.Xor && definition.NativeLogicalSize == 4)
                || !definition.Operands.Skip(1).Any(o => o is LocalVariable { Type: { } t }
                    && (t.IsEnumType ? t.EnumUnderlyingType?.FullName : t.FullName) == "System.UInt32")) return false;
            any = true;
        }
        return any;
    }

    private static List<CilInstruction> GenerateInstructions(Instruction instruction, MethodAnalysisContext context,
        MethodDefinition method, Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        _signExtendSite = (context, instruction);
        var body = method.CilMethodBody!;
        BindParameterIdentities(context);
        var instructions = body.Instructions;
        var currentCount = instructions.Count;
        var startIndex = instructions.Count;

        var module = method.DeclaringModule!;

        switch (instruction.OpCode)
        {
            case OpCode.Invalid:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic($"Invalid instruction: {instruction}"));
                instructions.Add(CilOpCodes.Call, writeLine);
                break;

            case OpCode.NotImplemented:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic($"Not implemented instruction: {instruction.Operands[0]}"));
                instructions.Add(CilOpCodes.Call, writeLine);
                break;

            case OpCode.Interrupt:
            case OpCode.Nop:
                instructions.Add(CilOpCodes.Nop);
                break;

            case OpCode.NumericConvert:
                if (instruction.Operands is not [_, TypeAnalysisContext numericTarget, TypeAnalysisContext numericSource, var numericValue])
                    throw new DecompilerException("Malformed numeric conversion contract");
                LoadOperand(numericValue, method, locals, writeLine, numericSource);
                if (numericSource.FullName is "System.UInt32" or "System.UInt64"
                    && numericTarget.FullName is "System.Single" or "System.Double")
                    instructions.Add(CilOpCodes.Conv_R_Un);
                // (gap-calls) an enum target converts as its underlying integer
                var numericTargetName = numericTarget.IsEnumType && numericTarget.EnumUnderlyingType is { } underlyingTarget
                    ? underlyingTarget.FullName : numericTarget.FullName;
                // (gap-memory r13, F1) a widening to 64 bits / native int extends by the SOURCE's signedness: CIL's conv.i8 /
                // conv.i sign-extend the int32 on the stack, so an unsigned 32-bit source (a `& 0xFFFFFFFF` low half, a
                // `mov wN, wM` zero-extension: (long)(uint)x) needs conv.u8 / conv.u - with conv.i8 a half >= 2^31 filled the
                // high word with ones (DailyEventWork.UpdateSafari's UMULH halves, SICKCONT.Unite32bit)
                var numericSourceName = numericSource.IsEnumType && numericSource.EnumUnderlyingType is { } underlyingSource
                    ? underlyingSource.FullName : numericSource.FullName;
                if (numericSourceName is "System.UInt32" or "System.UInt16" or "System.Byte" or "System.Char" or "System.Boolean")
                    numericTargetName = numericTargetName switch { "System.Int64" => "System.UInt64", "System.IntPtr" => "System.UIntPtr", var same => same };
                else if (SignExtendReport != null && numericSourceName is "System.Int32" or "System.Int16" or "System.SByte"
                         && numericTargetName is "System.Int64" or "System.IntPtr")
                    ReportSignExtension(numericValue, "convert");
                instructions.Add(numericTargetName switch
                {
                    "System.SByte" => CilOpCodes.Conv_I1,
                    // (gap-calls) char is an unsigned 16-bit integer
                    "System.Char" => CilOpCodes.Conv_U2,
                    "System.Byte" => CilOpCodes.Conv_U1,
                    "System.Int16" => CilOpCodes.Conv_I2,
                    "System.UInt16" => CilOpCodes.Conv_U2,
                    "System.Int32" => CilOpCodes.Conv_I4,
                    "System.UInt32" => CilOpCodes.Conv_U4,
                    "System.Int64" => CilOpCodes.Conv_I8,
                    "System.UInt64" => CilOpCodes.Conv_U8,
                    "System.Single" => CilOpCodes.Conv_R4,
                    "System.Double" => CilOpCodes.Conv_R8,
                    // (BDSP fork) to native int: pointer arithmetic over a 64-bit integer
                    "System.IntPtr" => CilOpCodes.Conv_I,
                    "System.UIntPtr" => CilOpCodes.Conv_U,
                    _ => throw new DecompilerException("Unsupported numeric conversion target")
                });
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.LoadVirtualFunction:
                if (instruction.Operands is not [LocalVariable { Type.FullName: "System.IntPtr" },
                    MethodAnalysisContext { IsVirtual: true, IsStatic: false } virtualTarget, LocalVariable receiver])
                    throw new DecompilerException("Invalid proven virtual function load");
                LoadLocal(receiver, method, locals);
                instructions.Add(CilOpCodes.Ldvirtftn, virtualTarget.ToMethodDescriptor());
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.Move:
                // (gap-verify r8) a struct method's `this` (a managed pointer) copied into a local of its own struct type that is only
                // read afterwards (PacketAnalysisData.Print: `Marshal.SizeOf(this)` / StructureToPtr(this, ..) - x0 kept in a callee-
                // saved register): the local holds the value, ldobj (never when the local is written through or its address taken)
                if (instruction.Operands is [LocalVariable { Type: { IsValueType: true, IsEnumType: false } thisCopyType } thisCopy, LocalVariable { IsThis: true } thisSource]
                    && !thisCopy.IsThis && ParameterFor(thisCopy, method) == null && locals.ContainsKey(thisCopy)
                    && context.DeclaringType is { IsValueType: true } owningStruct && TrivialConstructorRecovery.SameType(owningStruct, thisCopyType)
                    && !TypeSizes.IsScalarValueType(thisCopyType) && OnlyReadAsValue(context, thisCopy))
                {
                    instructions.Add(CilOpCodes.Ldarg_0);
                    instructions.Add(CilOpCodes.Ldobj, thisCopyType.ToTypeSignature().ToTypeDefOrRef());
                    StoreToOperand(thisCopy, method, locals, writeLine);
                    break;
                }
                // (gap-verify) a klass-pointer load into an exact-type-test local: obj.GetType()
                if (instruction.Operands is [LocalVariable typeLocal, var klassSource] && _typeLocals?.Contains(typeLocal) == true
                    && IsKlassPointerLoad(klassSource, out var klassOwner))
                {
                    var module0 = method.DeclaringModule!;
                    LoadLocal(klassOwner, method, locals);
                    instructions.Add(CilOpCodes.Callvirt, module0.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "Object")
                        .CreateMemberReference("GetType", MethodSignature.CreateInstance(
                            module0.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "Type").ToTypeSignature(false))));
                    StoreToOperand(typeLocal, method, locals, writeLine);
                    break;
                }
                // Initialize the actual local, not a scratch struct followed
                // by a copy. Both are CLI initobj at this exact program point;
                // keep .locals init and all nonlocal destination handling.
                if (instruction.Operands is [LocalVariable initializedLocal, DefaultStructValue defaultValue]
                    && ReferenceEquals(initializedLocal.Type, defaultValue.Type) && defaultValue.Type.IsValueType
                    && !initializedLocal.IsThis && ParameterFor(initializedLocal, method) == null
                    && locals.TryGetValue(initializedLocal, out var initializedStorage))
                {
                    instructions.Add(CilOpCodes.Ldloca, initializedStorage);
                    instructions.Add(CilOpCodes.Initobj, defaultValue.Type.ToTypeSignature().ToTypeDefOrRef());
                    break;
                }
                // (BDSP 2026-11-30) a zero store into a struct local (IL2CPP's memset of a foreach enumerator before its try, lifted
                // as a scalar zero): the whole value, as initobj - an integer stloc into a struct local is invalid CIL
                if (instruction.Operands is [LocalVariable zeroedLocal, Immediate { Value: 0 }]
                    && zeroedLocal.Type is { IsValueType: true, IsEnumType: false } zeroedType
                    && zeroedType.FullName is not ("System.Boolean" or "System.Char" or "System.SByte" or "System.Byte" or "System.Int16"
                        or "System.UInt16" or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.Single"
                        or "System.Double" or "System.IntPtr" or "System.UIntPtr")
                    && !zeroedLocal.IsThis && ParameterFor(zeroedLocal, method) == null
                    && locals.TryGetValue(zeroedLocal, out var zeroedStorage))
                {
                    instructions.Add(CilOpCodes.Ldloca, zeroedStorage);
                    instructions.Add(CilOpCodes.Initobj, zeroedType.ToTypeSignature().ToTypeDefOrRef());
                    break;
                }
                if (instruction.Operands[1] is MemoryOperand { Base: LocalVariable { Type: ByRefTypeAnalysisContext { ElementType: { } referent } }, Index: null, Scale: 0, Addend: 0 }
                    && instruction.NativeReadSize > 0
                    && instruction.NativeReadSize != (referent.IsValueType ? TypeSizes.UnboxedSize(referent, context.AppContext.Binary.PointerSizeBytes) : context.AppContext.Binary.PointerSizeBytes)
                    // (gap-battleui r4) T of an open body read whole: its size in every closed instantiation at the address
                    // (Mathe.Swap<T> is Swap<BtlvPos> code: `ldr w8, [x0]` is the whole T)
                    && !(referent is GenericParameterTypeAnalysisContext && context is { } openBody
                         && Cpp2IL.Core.Utils.ClosedGenericArgumentSize.Of(openBody, referent) == instruction.NativeReadSize))
                    throw new DecompilerException("Unresolved partial managed-byref load"
                        + (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_BYREF_LOAD") == "1" ? $" ({instruction.NativeReadSize} of {referent.FullName})" : ""));
                if (instruction.Operands[0] is FieldReference field) // stfld takes instance before value so LoadOperand StoreToOperand doesn't work
                {
                    // (BDSP fork 2026-12-02) an integer constant stored whole into a struct field whose instance fields are all
                    // integers within the constant's bytes (NpDateTime's year/month/.../isNotNever packed into one `str x8` of
                    // 0x13B3...): store each field its own little-endian slice - a constant is never the struct itself
                    if (instruction.Operands[1] is Immediate packed && field.Field.FieldType is { IsValueType: true, IsEnumType: false } holder
                        && !TypeSizes.IsScalarValueType(holder) && !holder.HasAnyGenericParameters()
                        && holder.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0).ToList() is { Count: > 0 } parts
                        && TypeSizes.UnboxedSize(holder, 8) is var holderSize and > 0 and <= 8
                        && parts.All(f => (f.FieldType.IsEnumType ? f.FieldType.EnumUnderlyingType : f.FieldType) is { } storage
                            && TypeSizes.IsScalarValueType(storage) && storage.FullName is not ("System.Single" or "System.Double")
                            && f.Offset - parts.Min(p => p.Offset) + TypeSizes.UnboxedSize(storage, 8) <= holderSize))
                    {
                        var first = parts.Min(p => p.Offset);
                        foreach (var part in parts)
                        {
                            if (field.Field.IsStatic) instructions.Add(CilOpCodes.Ldsflda, field.Field.ToFieldDescriptor());
                            else
                            {
                                LoadFieldReceiver(field, method, locals);
                                instructions.Add(CilOpCodes.Ldflda, field.Field.ToFieldDescriptor());
                            }
                            var storage = part.FieldType.IsEnumType ? part.FieldType.EnumUnderlyingType! : part.FieldType;
                            var width = TypeSizes.UnboxedSize(storage, 8);
                            var slice = (long)(((ulong)packed.Value >> (int)(8 * (part.Offset - first))) & (width == 8 ? ulong.MaxValue : (1UL << (8 * (int)width)) - 1));
                            LoadOperand(new Immediate(slice), method, locals, writeLine, storage);
                            instructions.Add(CilOpCodes.Stfld, part.ToFieldDescriptor());
                        }
                        break;
                    }
                    if (!field.Field.IsStatic)
                        LoadFieldReceiver(field, method, locals);

                    LoadOperand(instruction.Operands[1], method, locals, writeLine, field.Field.FieldType);
                    instructions.Add(field.Field.IsStatic ? CilOpCodes.Stsfld : CilOpCodes.Stfld, field.Field.ToFieldDescriptor());
                    break;
                }

                // stelem needs array and index before the value, so like stfld it can't go through LoadOperand/StoreToOperand.
                // This also lets ILSpy handle it as a proper array initializer
                if (instruction.Operands[0] is ArrayAccess { Array.Type: SzArrayTypeAnalysisContext { ElementType: { } stored } } target)
                {
                    LoadLocal(target.Array, method, locals);
                    LoadArrayIndex(target.Index, method, locals, writeLine);
                    LoadOperand(instruction.Operands[1], method, locals, writeLine, stored);
                    EmitArrayElement(instructions, stored.ToTypeSignature(), true);
                    break;
                }

                // (gap-verify r3) a value that is not the struct, stored into a struct local / struct field at its start: the native
                // store wrote the struct's head bytes, its offset-0 field (the stack slot of a struct's first field IS the struct's
                // root slot, so `str x0, [sp, #s]` came out as `S = x0`: CheckGridEventMoveEntity's display class `V = entity`,
                // createServerCommandExecutor's `SetupParam = m_pMainModule`). Only when the field takes exactly the stored value:
                // the same reference type (or a base), or an integer / float field as wide as the native store.
                if (instruction.Operands[0] is LocalVariable or FieldReference
                    && DestinationType(instruction.Operands[0]) is { IsValueType: true, IsEnumType: false } headHolder
                    && HeadFieldStored(headHolder, instruction.Operands[1], instruction.NativeWriteSize, context.AppContext.Binary.PointerSizeBytes) is { } storedHead
                    && (instruction.Operands[0] is not LocalVariable headLocal
                        || !headLocal.IsThis && ParameterFor(headLocal, method) == null && locals.ContainsKey(headLocal)))
                {
                    if (instruction.Operands[0] is FieldReference outer)
                    {
                        if (outer.Field.IsStatic) instructions.Add(CilOpCodes.Ldsflda, outer.Field.ToFieldDescriptor());
                        else
                        {
                            LoadFieldReceiver(outer, method, locals);
                            instructions.Add(CilOpCodes.Ldflda, outer.Field.ToFieldDescriptor());
                        }
                    }
                    else instructions.Add(CilOpCodes.Ldloca, locals[(LocalVariable)instruction.Operands[0]]);
                    LoadOperand(instruction.Operands[1], method, locals, writeLine, storedHead.FieldType);
                    instructions.Add(CilOpCodes.Stfld, storedHead.ToFieldDescriptor());
                    break;
                }

                ReportPartialWholeCopy(context, instruction);
                LoadOperand(instruction.Operands[1], method, locals, writeLine, DestinationType(instruction.Operands[0]));
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.NewArr:
                if (instruction.Operands is [_, SzArrayTypeAnalysisContext { ElementType: { } newArrayElement }, { } length])
                {
                    LoadOperand(length, method, locals, writeLine);
                    // (gap-verify r6) a 64-bit length (the X register il2cpp_array_new takes as an il2cpp_array_size_t: a long count,
                    // "newarr of length I8") is a native-int length, as C#'s new T[longCount] passes it
                    var lengthType = DestinationType(length);
                    if ((lengthType?.IsEnumType == true ? lengthType.EnumUnderlyingType : lengthType)?.FullName is { } lengthName)
                    {
                        if (lengthName == "System.Int64") instructions.Add(CilOpCodes.Conv_I);
                        else if (lengthName == "System.UInt64") instructions.Add(CilOpCodes.Conv_U);
                    }
                    instructions.Add(CilOpCodes.Newarr, newArrayElement.ToTypeSignature().ToTypeDefOrRef());
                }
                // (gap-calls r3) new T[a, b, ...]: newobj instance void T[,]::.ctor(int32, int32, ...)
                else if (instruction.Operands.Count >= 4 && instruction.Operands[1] is ArrayTypeAnalysisContext { Rank: var rank } mdArray
                         && instruction.Operands.Count == 2 + rank)
                {
                    for (var dimension = 0; dimension < rank; dimension++)
                        LoadOperand(instruction.Operands[2 + dimension], method, locals, writeLine, context.AppContext.SystemTypes.SystemInt32Type);
                    var arraySignature = mdArray.ToTypeSignature();
                    var constructor = new MemberReference(arraySignature.ToTypeDefOrRef(), ".ctor",
                        MethodSignature.CreateInstance(module.CorLibTypeFactory.Void,
                            Enumerable.Repeat<TypeSignature>(module.CorLibTypeFactory.Int32, rank)));
                    instructions.Add(CilOpCodes.Newobj, constructor);
                }
                else
                    instructions.Add(CilOpCodes.Ldnull);

                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.NewVirtualDelegate:
                if (instruction.Operands is not [LocalVariable { Type.IsDelegate: true },
                    MethodAnalysisContext { Name: ".ctor", IsStatic: false, DeclaringType.IsDelegate: true } delegateConstructor,
                    MethodAnalysisContext { IsVirtual: true, IsStatic: false } delegateTarget, LocalVariable delegateReceiver]
                    || delegateConstructor.Parameters.Count != 2
                    || delegateConstructor.Parameters[0].ParameterType.FullName != "System.Object"
                    || delegateConstructor.Parameters[1].ParameterType.FullName != "System.IntPtr")
                    throw new DecompilerException("Invalid proven virtual delegate creation");
                // A future pointer local must NEVER feed the early Newobj fusion.
                // This standard contiguous CIL pattern also round-trips through ILSpy.
                LoadLocal(delegateReceiver, method, locals);
                instructions.Add(CilOpCodes.Dup);
                instructions.Add(CilOpCodes.Ldvirtftn, delegateTarget.ToMethodDescriptor());
                instructions.Add(CilOpCodes.Newobj, delegateConstructor.ToMethodDescriptor());
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.Newobj:
                // (gap-calls r7) allocated at each of its constructor calls instead
                if (_deferredConstructors?.TryGetValue(instruction, out var self) == true && ReferenceEquals(self, instruction))
                {
                    instructions.Add(CilOpCodes.Nop);
                    break;
                }
                // Try and fuse our Newobj + the follow up constructor CallVoid into one IL newobj.
                // If we can't, refuse (below).
                if (FindConstructorCall(context, instruction) is { Operands: [MethodAnalysisContext inlinedBase, _, ..] }
                    && instruction.Operands is [_, TypeAnalysisContext inlinedType]
                    && Cpp2IL.Core.Analysis.TrivialConstructorRecovery.BindConstructorOwner(inlinedBase, inlinedType) == null
                    && StrictAncestor(inlinedBase.DeclaringType, inlinedType))
                {
                    // (BDSP 2026-11-30) the allocated class's own constructor was INLINED: what follows the allocation is its body
                    // (field initialisers, `new List<>()` into a field ...) and then only the BASE constructor's call (new
                    // RequestItemPacket() -> stores + Object..ctor). Natively that is a zeroed allocation, the inlined body, the base
                    // call - exactly GetUninitializedObject(typeof(T)), the same stores, and a plain `call Base::.ctor` (left as it is).
                    var corLib = method.DeclaringModule!.CorLibTypeFactory.CorLibScope;
                    var typeType = corLib.CreateTypeReference("System", "Type");
                    var typeFromHandle = typeType.CreateMemberReference("GetTypeFromHandle", MethodSignature.CreateStatic(
                        typeType.ToTypeSignature(false), [corLib.CreateTypeReference("System", "RuntimeTypeHandle").ToTypeSignature(true)]));
                    var uninitialized = corLib.CreateTypeReference("System.Runtime.CompilerServices", "RuntimeHelpers")
                        .CreateMemberReference("GetUninitializedObject", MethodSignature.CreateStatic(
                            method.DeclaringModule!.CorLibTypeFactory.Object, [typeType.ToTypeSignature(false)]));
                    instructions.Add(CilOpCodes.Ldtoken, inlinedType.ToTypeSignature().ToTypeDefOrRef());
                    instructions.Add(CilOpCodes.Call, typeFromHandle);
                    instructions.Add(CilOpCodes.Call, uninitialized);
                    instructions.Add(CilOpCodes.Castclass, inlinedType.ToTypeSignature().ToTypeDefOrRef());
                    StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                }
                else if (FindConstructorCall(context, instruction) is { Operands: [MethodAnalysisContext constructor, _, ..] } constructorCall)
                {
                    if (instruction.Operands is not [_, TypeAnalysisContext allocationType]
                        || Cpp2IL.Core.Analysis.TrivialConstructorRecovery.BindConstructorOwner(constructor, allocationType) is not { } boundConstructor)
                        throw new DecompilerException("Constructor owner does not match the native allocation type");
                    constructor = boundConstructor;
                    constructorCall.SetOperand(0, constructor);
                    // Operands run [ctor, newObject, arguments..., methodInfo], so take only as many as
                    // the constructor declares (i.e. drop methodInfo)
                    var constructorArgs = constructorCall.Operands.Skip(ConstructorReceiverIndex(constructorCall) + 1).Take(constructor.Parameters.Count).ToList();
                    for (var i = 0; i < constructorArgs.Count; i++)
                        LoadOperand(constructorArgs[i], method, locals, writeLine, constructor.Parameters[i].ParameterType);

                    instructions.Add(CilOpCodes.Newobj, constructor.ToMethodDescriptor());
                    StoreToOperand(instruction.Operands[0], method, locals, writeLine);

                    constructorCall.OpCode = OpCode.Nop;
                    constructorCall.SetOperands();
                }
                else if (instruction.Operands is [_, TypeAnalysisContext allocatedType] && allocatedType.Methods.FirstOrDefault(m => m is { Name: ".ctor", Parameters.Count: 0 }) is { } parameterlessCtor)
                {
                    // Nothing to fuse with, so the allocation was self-contained. The type is still right, so construct it bare.
                    instructions.Add(CilOpCodes.Newobj, parameterlessCtor.ToMethodDescriptor());
                    StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                }
                else
                {
                    // (BDSP gap-triage 2026-12-02) never a null object: an allocation with no constructor call to fuse and no
                    // inlined-constructor proof was emitted as ldnull, and the code after it (the inlined constructor body) ran on
                    // null. SequenceFile.Cast(Macro) (spliced from bd102, the 256 KB cap): two switch cases share one native
                    // constructor tail, the second case's `new SpecialDynamicResolution` became ldnull -> NRE at every battle
                    // sequence load (rethrown by the native-EH emulation in AssetManager.Update). Refuse.
                    throw new DecompilerException("Allocation without a constructor call to fuse (would be a null object)");
                }
                break;

            case OpCode.Box:
                if (instruction.Operands is [_, TypeAnalysisContext boxedType, var boxedValue])
                {
                    // il2cpp_value_box takes the value by address, but IL boxes it by value
                    // (gap-verify r4) a T& local (a phi of addresses, see LocalVariables): the value through it
                    if (boxedValue is LocalVariable { Type: ByRefTypeAnalysisContext { ElementType: { } boxedReferent } } boxedRef
                        && TrivialConstructorRecovery.SameType(boxedReferent, boxedType))
                    {
                        LoadOperand(boxedRef, method, locals, writeLine, boxedRef.Type);
                        instructions.Add(CilOpCodes.Ldobj, boxedType.ToTypeSignature().ToTypeDefOrRef());
                    }
                    else
                    LoadOperand(boxedValue is AddressOf { Target: LocalVariable byRef } ? byRef : boxedValue, method, locals, writeLine, boxedType);
                    instructions.Add(CilOpCodes.Box, boxedType.ToTypeSignature().ToTypeDefOrRef());
                }
                else
                    instructions.Add(CilOpCodes.Ldnull);

                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.IsInst:
                if (instruction.Operands is not [_, TypeAnalysisContext testedType, var testedValue])
                    throw new DecompilerException("Unresolved IsInst operands");
                // (BDSP fork) isinst !!0 yields an object reference (a box when T is a struct): kept in a T-typed local it was
                // compared with default(T) by ceq and stored by stobj !!0 - CoreCLR's JIT crashed compiling such bodies
                // (DOTweenAnimationExtensions.IsSameOrSubclassOf<T>, UnmanagedMemoryManager.ReadObject<T>). Refuse.
                if (testedType is GenericParameterTypeAnalysisContext possiblyValue
                    && (possiblyValue.Attributes & System.Reflection.GenericParameterAttributes.ReferenceTypeConstraint) == 0
                    // `where T : SomeClass` makes T a reference type too
                    && !possiblyValue.ConstraintTypes.Any(c => c is { IsValueType: false, IsInterface: false }
                        && c.FullName is not ("System.ValueType" or "System.Enum" or "System.Object"))
                    && instruction.Operands[0] is LocalVariable { Type: { } isInstResult }
                    && TrivialConstructorRecovery.SameType(isInstResult, testedType))
                    throw new DecompilerException("isinst of a generic parameter that may be a struct, kept as that parameter");
                LoadOperand(testedValue, method, locals, writeLine, context.AppContext.SystemTypes.SystemObjectType);
                instructions.Add(CilOpCodes.Isinst, testedType.ToTypeSignature().ToTypeDefOrRef());
                // (BDSP 2026-12-02) into a local of a generic parameter T that may be a value type: isinst leaves an object
                // (a boxed T), not a T - unbox.any T, which for the reference-type instance IL2CPP's shared code is (__Canon)
                // keeps the reference, null included (ReadObject<T>'s `isinst !!0; stloc T` crashed CoreCLR's JIT)
                if (DestinationType(instruction.Operands[0]) is GenericParameterTypeAnalysisContext isinstTarget && !IsReferenceTypeParameter(isinstTarget))
                    instructions.Add(CilOpCodes.Unbox_Any, isinstTarget.ToTypeSignature().ToTypeDefOrRef());
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.CastClass:
                if (instruction.Operands is not [_, TypeAnalysisContext castType, var castValue]
                    || castType is RuntimeClassTypeAnalysisContext or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext
                    || castType.IsValueType)
                    throw new DecompilerException("Unresolved or non-reference CastClass operands");
                LoadOperand(castValue, method, locals, writeLine, context.AppContext.SystemTypes.SystemObjectType);
                instructions.Add(CilOpCodes.Castclass, castType.ToTypeSignature().ToTypeDefOrRef());
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.UnboxAny:
                if (instruction.Operands is not [_, TypeAnalysisContext valueType, var boxedSource]
                    || valueType is RuntimeClassTypeAnalysisContext or RuntimeMethodInfoAnalysisContext
                        or RuntimeFieldInfoAnalysisContext or ByRefTypeAnalysisContext)
                    throw new DecompilerException("Unresolved UnboxAny operands");
                LoadOperand(boxedSource,method,locals,writeLine,context.AppContext.SystemTypes.SystemObjectType);
                instructions.Add(CilOpCodes.Unbox_Any,valueType.ToTypeSignature().ToTypeDefOrRef());
                StoreToOperand(instruction.Operands[0],method,locals,writeLine);
                break;

            case OpCode.ArrayNullCheck:
                if(instruction.Operands is not [LocalVariable {Type:SzArrayTypeAnalysisContext} checkedArray])
                    throw new DecompilerException("Managed array null-check type is unproven");
                LoadOperand(checkedArray,method,locals,writeLine);
                instructions.Add(CilOpCodes.Ldlen);
                instructions.Add(CilOpCodes.Pop);
                break;

            // (gap-memory r27) x.GetType() through callvirt: NullReferenceException when x is null, nothing otherwise
            case OpCode.ObjectNullCheck:
                if(instruction.Operands is not [LocalVariable {Type:{IsValueType:false}} checkedObject])
                    throw new DecompilerException("Managed object null-check type is unproven");
                LoadOperand(checkedObject,method,locals,writeLine,context.AppContext.SystemTypes.SystemObjectType);
                {
                    var corLib=method.DeclaringModule!.CorLibTypeFactory;
                    var getType=corLib.Object.Type.CreateMemberReference("GetType",
                        MethodSignature.CreateInstance(corLib.CorLibScope.CreateTypeReference("System","Type").ToTypeSignature(false)));
                    instructions.Add(CilOpCodes.Callvirt,getType);
                }
                instructions.Add(CilOpCodes.Pop);
                break;

            case OpCode.Unbox:
                if (instruction.Operands is not [_, TypeAnalysisContext unboxedType, var boxedObject]
                    || !unboxedType.IsValueType || unboxedType.HasAnyGenericParameters()
                    || unboxedType is not GenericInstanceTypeAnalysisContext && unboxedType.GenericParameters.Count > 0)
                    throw new DecompilerException("Unresolved checked Unbox operands");
                LoadOperand(boxedObject, method, locals, writeLine, context.AppContext.SystemTypes.SystemObjectType);
                var unboxSignature = unboxedType.FullName switch
                {
                    "System.Boolean" => method.DeclaringModule!.CorLibTypeFactory.Boolean,
                    "System.Byte" => method.DeclaringModule!.CorLibTypeFactory.Byte,
                    "System.SByte" => method.DeclaringModule!.CorLibTypeFactory.SByte,
                    "System.Char" => method.DeclaringModule!.CorLibTypeFactory.Char,
                    "System.Int16" => method.DeclaringModule!.CorLibTypeFactory.Int16,
                    "System.UInt16" => method.DeclaringModule!.CorLibTypeFactory.UInt16,
                    "System.Int32" => method.DeclaringModule!.CorLibTypeFactory.Int32,
                    "System.UInt32" => method.DeclaringModule!.CorLibTypeFactory.UInt32,
                    "System.Int64" => method.DeclaringModule!.CorLibTypeFactory.Int64,
                    "System.UInt64" => method.DeclaringModule!.CorLibTypeFactory.UInt64,
                    "System.Single" => method.DeclaringModule!.CorLibTypeFactory.Single,
                    "System.Double" => method.DeclaringModule!.CorLibTypeFactory.Double,
                    "System.IntPtr" => method.DeclaringModule!.CorLibTypeFactory.IntPtr,
                    "System.UIntPtr" => method.DeclaringModule!.CorLibTypeFactory.UIntPtr,
                    _ => unboxedType.ToTypeSignature()
                };
                instructions.Add(CilOpCodes.Unbox, unboxSignature.ToTypeDefOrRef());
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.Throw:
                // (fixpass-C) a raise of a local nothing assigns throws null (a NullReferenceException): its value was lost on the
                // way (IlcaNetSidePort.Update: the typed catch's rethrow of the caught exception, a phi whose copies out of SSA
                // dropped). Refused
                if (instruction.Operands is [LocalVariable { IsThis: false, ParameterIndex: < 0 } raised]
                    && !context.ControlFlowGraph!.Instructions.Any(i => ReferenceEquals(i.Destination, raised)
                                                                         || i.Operands.Any(o => o is AddressOf { Target: var t } && ReferenceEquals(t, raised))))
                    throw new DecompilerException("Raise of a value nothing assigns (would throw null)");
                if (instruction.Operands is [TypeAnalysisContext exceptionType]
                    && exceptionType.Methods.FirstOrDefault(m => m.Name == ".ctor" && m.Parameters.Count == 0) is { } exceptionCtor)
                    instructions.Add(CilOpCodes.Newobj, exceptionCtor.ToMethodDescriptor());
                else if (instruction.Operands is [LocalVariable rethrown] && _caughtValues?.Contains(rethrown) == true)
                    EmitPreservingRethrow(rethrown, method, locals, writeLine); // a caught exception raised again: keep its trace
                else if (instruction.Operands is [LocalVariable or FieldReference])
                    LoadOperand(instruction.Operands[0], method, locals, writeLine); // an already-constructed exception
                else
                    instructions.Add(CilOpCodes.Ldnull);

                instructions.Add(CilOpCodes.Throw);
                break;

            case OpCode.Phi:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic($"Phi opcodes should not exist at this point in decompilation ({instruction})"));
                instructions.Add(CilOpCodes.Call, writeLine);
                break;

            case OpCode.Call:
            case OpCode.CallVoid:
                if (_deferredConstructors?.TryGetValue(instruction, out var deferredAllocation) == true
                    && !ReferenceEquals(deferredAllocation, instruction)
                    && deferredAllocation.Operands is [_, TypeAnalysisContext deferredType]
                    && instruction.Operands[0] is MethodAnalysisContext deferredCtor
                    && Cpp2IL.Core.Analysis.TrivialConstructorRecovery.BindConstructorOwner(deferredCtor, deferredType) is { } deferredBound)
                {
                    var deferredArgs = instruction.Operands.Skip(2).Take(deferredBound.Parameters.Count).ToList();
                    if (deferredArgs.Count != deferredBound.Parameters.Count)
                        throw new DecompilerException("Deferred constructor call lacks arguments");
                    for (var i = 0; i < deferredArgs.Count; i++)
                        LoadOperand(deferredArgs[i], method, locals, writeLine, deferredBound.Parameters[i].ParameterType);
                    instructions.Add(CilOpCodes.Newobj, deferredBound.ToMethodDescriptor());
                    StoreToOperand(instruction.Operands[1], method, locals, writeLine);
                    break;
                }
                // (gap-memory r20) a multi-dimensional array's runtime accessor: call instance E A::Get(int32, ..) / Set(int32, .., E)
                if (instruction.Operands[0] is MultiDimArrayMethod arrayMethod)
                {
                    var arrayFirst = instruction.OpCode == OpCode.Call ? 2 : 1;
                    var rank = arrayMethod.ArrayType.Rank;
                    var elementType = arrayMethod.ArrayType.ElementType;
                    var isSet = arrayMethod.Name == "Set";
                    if (instruction.Operands.Count != arrayFirst + 1 + rank + (isSet ? 1 : 0))
                        throw new DecompilerException($"Malformed {arrayMethod} call");
                    LoadOperand(instruction.Operands[arrayFirst], method, locals, writeLine, arrayMethod.ArrayType);
                    for (var dimension = 0; dimension < rank; dimension++)
                        LoadOperand(instruction.Operands[arrayFirst + 1 + dimension], method, locals, writeLine, context.AppContext.SystemTypes.SystemInt32Type);
                    if (isSet) LoadOperand(instruction.Operands[^1], method, locals, writeLine, elementType);
                    var elementSignature = elementType.ToTypeSignature();
                    var parameters = Enumerable.Repeat<TypeSignature>(module.CorLibTypeFactory.Int32, rank).ToList();
                    if (isSet) parameters.Add(elementSignature);
                    TypeSignature returns = arrayMethod.Name switch
                    {
                        "Get" => elementSignature,
                        "Address" => elementSignature.MakeByReferenceType(),
                        _ => module.CorLibTypeFactory.Void,
                    };
                    var arrayMember = new MemberReference(arrayMethod.ArrayType.ToTypeSignature().ToTypeDefOrRef(), arrayMethod.Name,
                        MethodSignature.CreateInstance(returns, parameters));
                    instructions.Add(CilOpCodes.Call, arrayMember);
                    if (instruction.OpCode == OpCode.Call) StoreToOperand(instruction.Operands[1], method, locals, writeLine);
                    break;
                }
                if (instruction.Operands[0] is not MethodAnalysisContext targetMethod)
                {
                    if (instruction.Operands[0] is Immediate targetAddress)
                        instructions.Add(CilOpCodes.Ldstr, $"Method not found @{targetAddress.UnsignedValue:X}");
                    else // Probably key function. Just the target, the full operand dump is huge and blows the 16MB #US heap limit
                        instructions.Add(CilOpCodes.Ldstr, Diagnostic($"Unknown call target operand: {instruction.Operands[0]}"));

                    instructions.Add(CilOpCodes.Call, writeLine);
                    break;
                }

                var importedMethod = targetMethod.ToMethodDescriptor();

                var thisParamIndex = instruction.OpCode == OpCode.Call ? 2 : 1;

                if (instruction.ConstrainedType != null)
                {
                    // (gap-rejects r9) constrained. T callvirt I::M on the T-typed receiver's address
                    if (targetMethod.IsStatic || instruction.Operands.Count <= thisParamIndex
                        || instruction.Operands[thisParamIndex] is not LocalVariable constrainedReceiver)
                        throw new DecompilerException("Malformed constrained call");
                    LoadLocalAddress(constrainedReceiver, method, locals);
                }
                else if (!targetMethod.IsStatic) // Load 'this' param
                {
                    // (BDSP fork 2026-12-02) a struct method takes `ref this`: a receiver held as the struct VALUE (a large struct
                    // parameter the native code got by address - AnimatorStateInfo.shortNameHash of OnStateEnter's stateInfo) is
                    // that storage's address, not a copy on the stack (`call` on a value: verify "struct method called on V")
                    if ((instruction.Operands.Count - 1) >= thisParamIndex
                        && targetMethod.DeclaringType is { IsValueType: true } receiverStruct && !receiverStruct.IsEnumType
                        && !TypeSizes.IsScalarValueType(receiverStruct) && !receiverStruct.HasAnyGenericParameters()
                        && instruction.Operands[thisParamIndex] is LocalVariable { Type: { } heldType } heldStruct
                        && TrivialConstructorRecovery.SameType(heldType, receiverStruct))
                        LoadLocalAddress(heldStruct, method, locals);
                    // the same through an outer struct whose first field is the receiver's struct (giftData.commonData.IsReceiveOnce:
                    // the address of giftData is that of its first field)
                    else if ((instruction.Operands.Count - 1) >= thisParamIndex
                        && targetMethod.DeclaringType is { IsValueType: true } innerStruct && !innerStruct.IsEnumType
                        && !TypeSizes.IsScalarValueType(innerStruct) && !innerStruct.HasAnyGenericParameters()
                        && instruction.Operands[thisParamIndex] is LocalVariable { Type: { IsValueType: true, IsEnumType: false } outerType } outerStruct
                        && !outerType.HasAnyGenericParameters()
                        && outerType.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0)
                            .OrderBy(f => f.Offset).FirstOrDefault() is { } firstField
                        && TrivialConstructorRecovery.SameType(firstField.FieldType, innerStruct))
                    {
                        LoadLocalAddress(outerStruct, method, locals);
                        instructions.Add(CilOpCodes.Ldflda, firstField.ToFieldDescriptor());
                    }
                    // (gap-calls r15) the address of a struct local as the receiver of a method of its offset-0 field's type (a
                    // scalar included): that field's address (UIPofinCase.LoadPoffin3DModel: data.MstID.ToString("00") through &data,
                    // the PoffinData spilled whole)
                    else if ((instruction.Operands.Count - 1) >= thisParamIndex
                        && targetMethod.DeclaringType is { IsValueType: true } fieldReceiver && !fieldReceiver.HasAnyGenericParameters()
                        && instruction.Operands[thisParamIndex] is AddressOf { Target: LocalVariable { Type: { IsValueType: true, IsEnumType: false } spilledType } spilled }
                        && !TypeSizes.IsScalarValueType(spilledType) && spilledType is not GenericInstanceTypeAnalysisContext && !spilledType.HasAnyGenericParameters()
                        && !TrivialConstructorRecovery.SameType(spilledType, fieldReceiver)
                        && spilledType.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0).OrderBy(f => f.Offset).FirstOrDefault() is { Offset: 0 } receiverField
                        && TrivialConstructorRecovery.SameType(receiverField.FieldType, fieldReceiver))
                    {
                        LoadLocalAddress(spilled, method, locals);
                        instructions.Add(CilOpCodes.Ldflda, receiverField.ToFieldDescriptor());
                    }
                    else if ((instruction.Operands.Count - 1) >= thisParamIndex)
                    {
                        // (a T receiver of a class-constraint method is boxed there: box !T)
                        LoadOperand(instruction.Operands[thisParamIndex], method, locals, writeLine, targetMethod.DeclaringType);
                    }
                    else
                    {
                        instructions.Add(CilOpCodes.Ldstr, Diagnostic($"Non static method called without 'this' param ({instruction})"));
                        instructions.Add(CilOpCodes.Call, writeLine);
                        instructions.Add(CilOpCodes.Ldnull);
                    }
                }

                // Load normal params
                var callParamIndex = instruction.OpCode == OpCode.Call ? (targetMethod.IsStatic ? 2 : 3) : (targetMethod.IsStatic ? 1 : 2);
                // A call whose target was only identified after lifting still carries the operands the
                // unknown-callee convention gave it, which may be fewer than the method actually takes.
                // The stack still has to match the signature, so anything missing gets a placeholder.
                var availableArgs = instruction.Operands.Count - callParamIndex;
                for (var i = 0; i < targetMethod.Parameters.Count; i++)
                {
                    var parameterType = targetMethod.Parameters[i].ParameterType;

                    // (BDSP fork 2026-12-02) a by-value argument the native code passed as the address of a caller-made copy,
                    // whose copy was recovered as some other local (only its first field: `ldloca V_string` for OpenTalk's
                    // MsgOpenParam, `ldloca V_transform` for List<ShadowCastObject>.Add): the address of a local of another
                    // type, or of a reference, is never that value - CoreCLR's JIT crashed on it. Refuse the body.
                    if (i < availableArgs && instruction.Operands[callParamIndex + i] is AddressOf { Target: LocalVariable { Type: { } copiedType } }
                        && parameterType is not (ByRefTypeAnalysisContext or PointerTypeAnalysisContext)
                        && parameterType.FullName is not ("System.IntPtr" or "System.UIntPtr")
                        && (!copiedType.IsValueType || parameterType.IsValueType && !TrivialConstructorRecovery.SameType(copiedType, parameterType)))
                        throw new ByValueCopyException($"By-value argument {i} of {targetMethod.Name} is the address of a {copiedType.Name} copy, not a {parameterType.Name} (call at 0x{instruction.NativeAddress:X})",
                            instruction.NativeAddress, targetMethod);
                    // (2026-12-04 gap-boot r2) the same for a copy whose local got no type at all (its pieces were dropped as dead
                    // frame stores, the head slot's value left untyped: an `object` local handed by address where a TrainerSimpleParam
                    // is wanted) - a struct of more than 16 bytes the callee receives by address: refused here, which sends the method
                    // through the by-value retry with this call's target known, so the argument copy is assembled byte by byte
                    // Only on the first attempt: when the retry cannot assemble the copy either, the body stays as it was (the verify
                    // gate refuses the object local), so nothing that planned before turns into a marker
                    if (i < availableArgs && instruction.Operands[callParamIndex + i] is AddressOf { Target: LocalVariable { Type: null } }
                        && NativeIndirectValueArgumentRecovery.IsIndirectAggregate(parameterType) && instruction.NativeAddress != 0
                        && context.ByValueCallHints?.ContainsKey(instruction.NativeAddress) != true)
                        throw new ByValueCopyException($"By-value argument {i} of {targetMethod.Name} is the address of an untyped copy, not a {parameterType.Name} (call at 0x{instruction.NativeAddress:X})",
                            instruction.NativeAddress, targetMethod);

                    // (gap-calls r15) a `ref F` argument that is the address of a struct local whose first field (offset 0) is an F:
                    // the same address is that field's (UgNetworkManager.SetPlayerNameData: CheckNGTrainerName(ref name.nickName, ..)
                    // handed &name, the NetPlayerName spilled whole) - ldloca + ldflda, not a NetPlayerName& where a String& is wanted
                    if (i < availableArgs && parameterType is ByRefTypeAnalysisContext { ElementType: { } referentType }
                        && instruction.Operands[callParamIndex + i] is AddressOf { Target: LocalVariable { Type: { IsValueType: true, IsEnumType: false } holderType } holder }
                        && !TypeSizes.IsScalarValueType(holderType) && !holderType.HasAnyGenericParameters() && holderType is not GenericInstanceTypeAnalysisContext
                        && !TrivialConstructorRecovery.SameType(holderType, referentType)
                        && holderType.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0).OrderBy(f => f.Offset).FirstOrDefault() is { Offset: 0 } headField
                        && TrivialConstructorRecovery.SameType(headField.FieldType, referentType))
                    {
                        LoadLocalAddress(holder, method, locals);
                        instructions.Add(CilOpCodes.Ldflda, headField.ToFieldDescriptor());
                        continue;
                    }

                    // (2026-12-04 gap-boot r2) an HFA argument (its lanes loaded from the start of a frame struct) that is a local of a
                    // LARGER struct whose first field (offset 0) has the argument's type: that field (OpLoadPokemonModel b__1: Item1 of
                    // the ValueTuple<Vector3, Vector3, float, Vector3, Vector2> GetModelViewParameters returned into the frame; the
                    // whole tuple was passed for a Vector3)
                    if (i < availableArgs && Arm64HfaLayout.Fields(parameterType) != null
                        && instruction.Operands[callParamIndex + i] is LocalVariable { Type: { IsValueType: true, IsEnumType: false } wholeType } wholeHolder
                        && !TrivialConstructorRecovery.SameType(wholeType, parameterType) && TypeSizes.UnboxedSize(parameterType, 8) is var hfaSize and > 0
                        && TypeSizes.UnboxedSize(wholeType, 8) > hfaSize
                        && NestedFieldAccess.Find(wholeType, wholeHolder, 0, (int)hfaSize, context) is { Offset: 0, Parent: null, Field.FieldType: { } wholeHead } headAccess
                        && TrivialConstructorRecovery.SameType(wholeHead, parameterType))
                    {
                        LoadOperand(headAccess, method, locals, writeLine, parameterType);
                        continue;
                    }

                    if (i < availableArgs)
                        LoadOperand(instruction.Operands[callParamIndex + i], method, locals, writeLine, parameterType);
                    else
                        PushDefaultOf(parameterType, instructions);
                }

                if(instruction.NativeNullCheckedCall && (targetMethod.IsStatic || targetMethod.IsVirtual
                    || targetMethod.Name.StartsWith(".",System.StringComparison.Ordinal) || targetMethod.DeclaringType?.IsValueType!=false))
                    throw new DecompilerException("Proven null-checked direct call contract changed");
                if (instruction.ConstrainedType != null)
                {
                    instructions.Add(CilOpCodes.Constrained, instruction.ConstrainedType.ToTypeSignature().ToTypeDefOrRef());
                    instructions.Add(CilOpCodes.Callvirt, importedMethod);
                }
                else
                instructions.Add(instruction.NativeVirtualDispatch || instruction.NativeNullCheckedCall ? CilOpCodes.Callvirt : CilOpCodes.Call, importedMethod);

                // the lifter's guess at whether the callee returns anything can disagree with the
                // signature we later resolved, so go by the signature and balance the stack
                if (!targetMethod.IsVoid)
                {
                    if (instruction.OpCode == OpCode.Call)
                        StoreToOperand(instruction.Operands[1], method, locals, writeLine);
                    else
                        instructions.Add(CilOpCodes.Pop);
                }

                break;

            case OpCode.IndirectCall:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic($"Indirect call: {instruction.Operands[0]} (should have been resolved before IL gen)"));
                instructions.Add(CilOpCodes.Call, writeLine);
                break;

            case OpCode.Return:
                // (BDSP 2026-12-02) a small struct returned in X0/X1 that the native code built from integers (Factory():
                // `mov w0, #0xff`): rebuild the struct from its packed bits, leaf by leaf (Arm64SmallStructReturn)
                // (gap-dispatch r11) a float returned as a union struct (FloatBits op_Implicit(float): `fmov w0, s0`): the union's float
                // member of exactly the struct's size takes it as it is - never a numeric conversion of the float to the integer leaf
                if (!context.IsVoid && instruction.Operands is [var floatReturned]
                    && DestinationType(floatReturned)?.FullName is "System.Single" or "System.Double"
                    && Arm64SmallStructReturn.FloatUnionField(context, DestinationType(floatReturned)!.FullName == "System.Single" ? 4 : 8) is { } floatMember)
                {
                    var floatStructType = context.ReturnType.ToTypeSignature();
                    var floatBuilt = new CilLocalVariable(floatStructType);
                    method.CilMethodBody!.LocalVariables.Add(floatBuilt);
                    instructions.Add(CilOpCodes.Ldloca, floatBuilt);
                    instructions.Add(CilOpCodes.Initobj, floatStructType.ToTypeDefOrRef());
                    instructions.Add(CilOpCodes.Ldloca, floatBuilt);
                    LoadOperand(floatReturned, method, locals, writeLine, floatMember.FieldType);
                    instructions.Add(CilOpCodes.Stfld, floatMember.ToFieldDescriptor());
                    instructions.Add(CilOpCodes.Ldloc, floatBuilt);
                    instructions.Add(CilOpCodes.Ret);
                    break;
                }
                // (gap-verify r3) a register that is all of one reference field (offset 0 / 8) carries that reference itself
                bool ReferenceRegister(List<Arm64SmallStructReturn.Leaf> all, int register)
                    => all.Where(l => l.Offset / 8 == register).ToList() is [{ Type.IsValueType: false }];
                if (!context.IsVoid && instruction.Operands.Count is 1 or 2 && Arm64SmallStructReturn.Leaves(context, true) is { } leaves
                    && instruction.Operands.Select((o, r) => ReferenceRegister(leaves, r)
                            ? IsZeroConstant(o) || DestinationType(o) is { IsValueType: false } and not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext)
                            : o is Immediate || DestinationType(o) is { IsValueType: true } t && TypeSizes.IsScalarValueType(t) && !t.IsEnumType
                              && !BaseCallingConventionResolver.IsFloatingPoint(t))
                        .All(x => x)
                    && (Arm64SmallStructReturn.Size(context) <= 8 || instruction.Operands.Count == 2)
                    && (leaves.All(l => l.Type.IsValueType) || leaves.Where(l => !l.Type.IsValueType).All(l => l.Offset / 8 < instruction.Operands.Count)))
                {
                    var structType = context.ReturnType.ToTypeSignature();
                    var built = new CilLocalVariable(structType);
                    method.CilMethodBody!.LocalVariables.Add(built);
                    instructions.Add(CilOpCodes.Ldloca, built);
                    instructions.Add(CilOpCodes.Initobj, structType.ToTypeDefOrRef());
                    var u64 = context.AppContext.SystemTypes.SystemUInt64Type;
                    // all zero: the default value (initobj alone)
                    foreach (var leaf in instruction.Operands.All(IsZeroConstant) ? [] : leaves)
                    {
                        instructions.Add(CilOpCodes.Ldloca, built);
                        foreach (var outer in leaf.Path.Take(leaf.Path.Length - 1))
                            instructions.Add(CilOpCodes.Ldflda, outer.ToFieldDescriptor());
                        var packed = instruction.Operands[(int)(leaf.Offset / 8)];
                        if (!leaf.Type.IsValueType)
                        {
                            LoadOperand(packed, method, locals, writeLine, leaf.Type);
                            instructions.Add(CilOpCodes.Stfld, leaf.Path[^1].ToFieldDescriptor());
                            continue;
                        }
                        if (packed is Immediate { Value: var bits })
                            instructions.Add(CilOpCodes.Ldc_I8, (long)((ulong)bits >> (int)(leaf.Offset % 8 * 8)));
                        else
                        {
                            LoadOperandCore(packed, method, locals, writeLine, u64, coerceIntegral: true);
                            instructions.Add(CilOpCodes.Conv_U8);
                            if (leaf.Offset % 8 != 0)
                            {
                                instructions.Add(CilOpCodes.Ldc_I4, (int)(leaf.Offset % 8 * 8));
                                instructions.Add(CilOpCodes.Shr_Un);
                            }
                        }
                        var leafType = leaf.Type.IsEnumType ? leaf.Type.EnumUnderlyingType ?? leaf.Type : leaf.Type;
                        var signed = leafType.FullName is "System.SByte" or "System.Int16" or "System.Int32" or "System.Int64";
                        instructions.Add(leafType.FullName is "System.IntPtr" ? CilOpCodes.Conv_I : leafType.FullName is "System.UIntPtr" ? CilOpCodes.Conv_U : leaf.Size switch
                        {
                            1 => signed ? CilOpCodes.Conv_I1 : CilOpCodes.Conv_U1,
                            2 => signed ? CilOpCodes.Conv_I2 : CilOpCodes.Conv_U2,
                            4 => signed ? CilOpCodes.Conv_I4 : CilOpCodes.Conv_U4,
                            _ => CilOpCodes.Conv_I8,
                        });
                        instructions.Add(CilOpCodes.Stfld, leaf.Path[^1].ToFieldDescriptor());
                    }
                    instructions.Add(CilOpCodes.Ldloc, built);
                    instructions.Add(CilOpCodes.Ret);
                    break;
                }
                if (!context.IsVoid)
                {
                    // (a second operand is a small struct's X1, used only by the rebuild above)
                    if (instruction.Operands.Count is 1 or 2)
                    {
                        LoadOperand(instruction.Operands[0], method, locals, writeLine, context.ReturnType);
                        // A shared generic value may have a boxed home because another consumer needs an interface.
                        // Returning that reference as T corrupts value-type results; restore the declared stack type.
                        // unbox.any also casts reference instantiations. Typed T, pointer/byref homes and explicit
                        // zero/default handling retain their existing paths.
                        if (context.ReturnType is GenericParameterTypeAnalysisContext returnedParameter
                            && !IsZeroConstant(instruction.Operands[0])
                            && DestinationType(instruction.Operands[0]) is { IsValueType: false }
                                and not (GenericParameterTypeAnalysisContext or PointerTypeAnalysisContext or ByRefTypeAnalysisContext))
                            instructions.Add(CilOpCodes.Unbox_Any, returnedParameter.ToTypeSignature().ToTypeDefOrRef());
                    }
                    else
                        instructions.Add(CilOpCodes.Ldnull); // ret still pops a value even if we lost track of it
                }
                instructions.Add(CilOpCodes.Ret);
                break;

            case OpCode.Jump:
                instructions.Add(CilOpCodes.Br, new CilInstructionLabel());
                break;

            case OpCode.ConditionalJump:
                LoadOperand(instruction.Operands[1], method, locals, writeLine);
                instructions.Add(CilOpCodes.Brtrue, new CilInstructionLabel());
                break;

            case OpCode.IndirectJump:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic($"Indirect jump: {instruction.Operands[0]} (should have been resolved before IL gen)"));
                instructions.Add(CilOpCodes.Call, writeLine);
                // An unresolved tail transfer is terminal in the native CFG.
                // Falling through here creates malformed CIL (especially after
                // guard removal). Keep it explicitly diagnostic, never invent
                // a successful return or execution of the next native block.
                var unsupportedTransfer = method.DeclaringModule!.CorLibTypeFactory.CorLibScope
                    .CreateTypeReference("System", "NotSupportedException")
                    .CreateMemberReference(".ctor", MethodSignature.CreateInstance(
                        method.DeclaringModule.CorLibTypeFactory.Void,
                        [method.DeclaringModule.CorLibTypeFactory.String]));
                instructions.Add(CilOpCodes.Ldstr, Diagnostic("Unresolved native indirect tail transfer"));
                instructions.Add(CilOpCodes.Newobj, unsupportedTransfer);
                instructions.Add(CilOpCodes.Throw);
                break;

            case OpCode.ShiftStack:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic($"Stack shift: {instruction} (stack analysis should have removed these)"));
                instructions.Add(CilOpCodes.Call, writeLine);
                break;

            case OpCode.CheckEqual:
            case OpCode.CheckGreater:
            case OpCode.CheckLess:
            case OpCode.CheckNotEqual:
            case OpCode.CheckGreaterOrEqual:
            case OpCode.CheckLessOrEqual:

            case OpCode.Add:
            case OpCode.Subtract:
            case OpCode.Multiply:
            case OpCode.Divide:
            case OpCode.Modulo:

            case OpCode.ShiftLeft:
            case OpCode.ShiftRight:
            case OpCode.ShiftRightUnsigned:

            case OpCode.And:
            case OpCode.Or:
            case OpCode.Xor:
                // klass pointer read => GetType
                if (instruction.OpCode is OpCode.CheckEqual or OpCode.CheckNotEqual
                    && TryEmitExactTypeComparison(instruction, method, locals, writeLine))
                    break;

                if (instruction.OpCode is OpCode.CheckEqual or OpCode.CheckNotEqual
                    && TryEmitScalarStructComparison(instruction, method, locals, writeLine))
                    break;

                if (instruction.OpCode is OpCode.CheckEqual or OpCode.CheckNotEqual or OpCode.CheckLess
                    or OpCode.CheckGreater or OpCode.CheckLessOrEqual or OpCode.CheckGreaterOrEqual
                    && instruction.Operands.Skip(1).Any(o => DestinationType(o) is { IsValueType: true } t
                        && !TypeSizes.IsScalarValueType(t) && !t.HasAnyGenericParameters()))
                    throw new DecompilerException("Unresolved native aggregate comparison; scalar payload/getter proof required");

                // (BDSP 2026-12-02) equality on a value of a generic parameter T that may be a value type: IL2CPP's shared body is
                // the reference-type (__Canon) instance, so the native test compares object pointers (`obj is T` result == null,
                // two T references). ceq on two T values is invalid CIL for a struct T (UnmanagedMemoryManager.ReadObject<T>
                // crashed CoreCLR's JIT): compare them boxed - the same pointer test for a reference T, and for a struct T a box
                // is never null, as `is T` never yields null there.
                if (instruction.OpCode is OpCode.CheckEqual or OpCode.CheckNotEqual && instruction.Operands.Count == 3
                    && (instruction.Operands.Skip(1).Any(o => DestinationType(o) is GenericParameterTypeAnalysisContext g && !IsReferenceTypeParameter(g))
                        || ComparisonStackType(instruction) is GenericParameterTypeAnalysisContext c && !IsReferenceTypeParameter(c)))
                {
                    foreach (var compared in instruction.Operands.Skip(1))
                    {
                        if (IsZeroConstant(compared)) { instructions.Add(CilOpCodes.Ldnull); continue; }
                        var comparedType = DestinationType(compared);
                        if (comparedType is { IsValueType: true } and not GenericParameterTypeAnalysisContext)
                            throw new DecompilerException("Equality of a generic-parameter value with a value-type operand");
                        LoadOperandCore(compared, method, locals, writeLine, comparedType, coerceIntegral: false);
                        if (comparedType is GenericParameterTypeAnalysisContext boxed)
                            instructions.Add(CilOpCodes.Box, boxed.ToTypeSignature().ToTypeDefOrRef());
                    }
                    instructions.Add(CilOpCodes.Ceq);
                    if (instruction.OpCode == OpCode.CheckNotEqual)
                    {
                        instructions.Add(CilOpCodes.Ldc_I4_0);
                        instructions.Add(CilOpCodes.Ceq);
                    }
                    StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                    break;
                }

                // (BDSP fork) a native integer division (SDIV/UDIV, marked by the lift): ARM never traps - x / 0 is 0 and, signed,
                // MIN / -1 is MIN - and IL2CPP adds no divide-by-zero checks by default, so the game never throws here; CIL div does.
                // Emit exactly the native result: b == 0 -> 0; signed b == -1 -> 0 - a (wraps for MIN); else div / div.un, all at
                // the native width (W: 32-bit, X: 64-bit) and signedness. (a % b is MSUB over this quotient: a for b == 0, as native)
                if (instruction is { OpCode: OpCode.Divide, NativeArithmeticSize: 4 or 8, Operands.Count: 3 }
                    && IntegralStackWidth(DestinationType(instruction.Operands[0])?.FullName) != 0)
                {
                    var types = context.AppContext.SystemTypes;
                    var wide = instruction.NativeArithmeticSize == 8;
                    var unsigned = instruction.UnsignedComparison;
                    var nativeType = wide ? unsigned ? types.SystemUInt64Type : types.SystemInt64Type
                        : unsigned ? types.SystemUInt32Type : types.SystemInt32Type;
                    var divisor = instruction.Operands[2];
                    var constant = divisor is Immediate immediateDivisor ? (long?)immediateDivisor.Value : null;
                    void Zero() { if (wide) instructions.Add(CilOpCodes.Ldc_I8, 0L); else instructions.Add(CilOpCodes.Ldc_I4_0); }
                    void Finish()
                    {
                        if (IntegralLoadConversion(new LocalVariable("nativeResult", new Register(null, "NATIVE_RESULT"), nativeType),
                                DestinationType(instruction.Operands[0])) is { } divisionConversion)
                            instructions.Add(divisionConversion);
                        StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                    }
                    var end = new CilInstructionLabel();
                    var divide = new CilInstructionLabel();
                    if (constant is null or 0)
                    {
                        var nonzero = new CilInstructionLabel();
                        LoadOperandCore(divisor, method, locals, writeLine, nativeType, coerceIntegral: true);
                        instructions.Add(CilOpCodes.Brtrue, nonzero);
                        Zero(); Finish();
                        instructions.Add(CilOpCodes.Br, end);
                        nonzero.Instruction = instructions.Add(CilOpCodes.Nop);
                    }
                    if (!unsigned && constant is null or -1)
                    {
                        LoadOperandCore(divisor, method, locals, writeLine, nativeType, coerceIntegral: true);
                        if (wide) instructions.Add(CilOpCodes.Ldc_I8, -1L); else instructions.Add(CilOpCodes.Ldc_I4_M1);
                        instructions.Add(CilOpCodes.Bne_Un, divide);
                        Zero();
                        LoadOperandCore(instruction.Operands[1], method, locals, writeLine, nativeType, coerceIntegral: true);
                        instructions.Add(CilOpCodes.Sub);
                        Finish();
                        instructions.Add(CilOpCodes.Br, end);
                    }
                    divide.Instruction = instructions.Add(CilOpCodes.Nop);
                    LoadOperandCore(instruction.Operands[1], method, locals, writeLine, nativeType, coerceIntegral: true);
                    LoadOperandCore(divisor, method, locals, writeLine, nativeType, coerceIntegral: true);
                    instructions.Add(unsigned ? CilOpCodes.Div_Un : CilOpCodes.Div);
                    Finish();
                    end.Instruction = instructions.Add(CilOpCodes.Nop);
                    break;
                }

                // Float arithmetic on a promoted integer operand needs an explicit conversion, so both
                // operands are coerced to the (float) result type. A no-op when they already match.
                var floatConversion = FloatArithmeticConversion(instruction);
                var bitwiseType = instruction.OpCode is OpCode.And or OpCode.Or or OpCode.Xor
                    && DestinationType(instruction.Operands[0]) is { FullName: "System.Int32" or "System.UInt32"
                        // (BDSP fork) a 64-bit result (UXTW as `x & 0xFFFFFFFF`) widens an I4 operand too
                        or "System.Int64" or "System.UInt64" } resultType
                    ? resultType : null;
                var wideBitwise = bitwiseType?.FullName is "System.Int64" or "System.UInt64";
                // (gap-dispatch r4) a bitwise op on a 64-bit and a 32-bit stack value (verify: "arithmetic on I8 and I4"): a W
                // instruction reads the low 32 bits of each - both at UInt32; an X instruction with a 32-bit constant - that
                // constant at 64 bits (the immediate is the 64-bit mask). Other mixes stay as they are (refused by verify)
                // (gap-verify r8) or a 32-bit value with a constant that does not fit 32 bits - an X instruction's immediate whatever
                // width was recorded (BtlTowerWork.Start: `and x11, x27, #0xffffffff00000000` of challenge_cnt's register beside its
                // padding): the value zero-extended, as a W write leaves its register
                if (instruction.OpCode is OpCode.And or OpCode.Or or OpCode.Xor && instruction.Operands.Count == 3
                    && MixedIntegralWidths(instruction) is null
                    && instruction.Operands.Skip(1).OfType<Immediate>().Any(c => c.Value is < int.MinValue or > uint.MaxValue)
                    && instruction.Operands.Skip(1).OfType<LocalVariable>().ToList() is [var zeroExtended]
                    && IntegralStackWidth((DestinationType(zeroExtended) is { IsEnumType: true } ze ? ze.EnumUnderlyingType : DestinationType(zeroExtended))?.FullName) == 4
                    && IntegralStackWidth(DestinationType(instruction.Operands[0])?.FullName) is 4 or 8)
                {
                    foreach (var side in instruction.Operands.Skip(1))
                    {
                        if (side is Immediate wideConstant) { instructions.Add(CilOpCodes.Ldc_I8, wideConstant.Value); continue; }
                        LoadOperandCore(side, method, locals, writeLine, DestinationType(side), coerceIntegral: false);
                        instructions.Add(CilOpCodes.Conv_U8);
                    }
                    instructions.Add(instruction.OpCode switch { OpCode.And => CilOpCodes.And, OpCode.Or => CilOpCodes.Or, _ => CilOpCodes.Xor });
                    if (IntegralStackWidth(DestinationType(instruction.Operands[0])?.FullName) == 4) instructions.Add(CilOpCodes.Conv_U4);
                    StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                    break;
                }
                if (instruction.OpCode is OpCode.And or OpCode.Or or OpCode.Xor && instruction.Operands.Count == 3
                    && MixedIntegralWidths(instruction) is var (wideSide, narrowSide))
                {
                    var logicalWidth = instruction.NativeLogicalSize != 0 ? instruction.NativeLogicalSize : instruction.NativeArithmeticSize;
                    // AND with a non-negative 31-bit mask: the same result at either width (the upper bits come out zero)
                    if (logicalWidth == 0 && instruction.OpCode == OpCode.And && narrowSide is Immediate { Value: >= 0 and <= int.MaxValue })
                        logicalWidth = 8;

                    // an X instruction on a 32-bit value: that value's register is zero-extended (a W write clears the upper half)
                    if (logicalWidth == 8 && narrowSide is LocalVariable && IntegralStackWidth(DestinationType(instruction.Operands[0])?.FullName) is 4 or 8)
                    {
                        foreach (var side in instruction.Operands.Skip(1))
                        {
                            LoadOperandCore(side, method, locals, writeLine, DestinationType(side), coerceIntegral: false);
                            if (ReferenceEquals(side, narrowSide)) instructions.Add(CilOpCodes.Conv_U8);
                        }
                        instructions.Add(instruction.OpCode switch { OpCode.And => CilOpCodes.And, OpCode.Or => CilOpCodes.Or, _ => CilOpCodes.Xor });
                        if (IntegralStackWidth(DestinationType(instruction.Operands[0])?.FullName) == 4) instructions.Add(CilOpCodes.Conv_U4);
                        StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                        break;
                    }
                    if (logicalWidth == 4) { bitwiseType = context.AppContext.SystemTypes.SystemUInt32Type; wideBitwise = true; }
                    else if (logicalWidth == 8 && narrowSide is Immediate)
                    { bitwiseType = DestinationType(wideSide) is { FullName: "System.Int64" } ? context.AppContext.SystemTypes.SystemInt64Type
                          : context.AppContext.SystemTypes.SystemUInt64Type; wideBitwise = true; }
                }
                var integralArithmeticType = instruction.OpCode is OpCode.Add or OpCode.Subtract
                    or OpCode.Multiply or OpCode.Divide or OpCode.Modulo
                    && DestinationType(instruction.Operands[0]) is { FullName: "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" } integralResult
                    ? integralResult : null;
                // (gap-dispatch r4) add/sub/mul of a 64-bit value and a 32-bit constant with no native width recorded: the constant
                // at 64 bits (verify "arithmetic on I8 and I4"; a W instruction would have recorded its width)
                if (integralArithmeticType == null && instruction.OpCode is OpCode.Add or OpCode.Subtract or OpCode.Multiply
                    && instruction.NativeArithmeticSize == 0 && instruction.Operands.Count == 3
                    && MixedIntegralWidths(instruction) is var (wideValue, Immediate)
                    && DestinationType(wideValue) is { } wideValueType)
                    integralArithmeticType = wideValueType.IsEnumType ? wideValueType.EnumUnderlyingType : wideValueType;
                var comparison = instruction.OpCode is OpCode.CheckEqual or OpCode.CheckNotEqual
                    or OpCode.CheckLess or OpCode.CheckGreater or OpCode.CheckLessOrEqual or OpCode.CheckGreaterOrEqual;
                var comparisonType=comparison?ComparisonStackType(instruction):null;
                var floatingComparison = comparison && instruction.Operands.Skip(1).Any(o =>
                    o is FloatLiteral or DoubleLiteral || DestinationType(o)?.FullName is "System.Single" or "System.Double");
                var nativeArithmeticType=NativeIntegerArithmeticType(instruction,context);

                // (gap-rejects r9) `x == 0` on a local no pass typed: its CIL local is an object, so the zero is null (ldc.i4 0 beside
                // it compared O with I4: Viewer.OnUpdate's unbox null check of DebugMenuCell.Item.reference)
                if (instruction is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands.Count: 3 } && nativeArithmeticType == null
                    && (IsZeroConstant(instruction.Operands[1]) && instruction.Operands[2] is LocalVariable { Type: null } untypedRight
                            && locals.TryGetValue(untypedRight, out var rightLocal) && rightLocal.VariableType.ElementType == AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Object
                        || IsZeroConstant(instruction.Operands[2]) && instruction.Operands[1] is LocalVariable { Type: null } untypedLeft
                            && locals.TryGetValue(untypedLeft, out var leftLocal) && leftLocal.VariableType.ElementType == AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Object))
                {
                    foreach (var compared in instruction.Operands.Skip(1))
                        if (IsZeroConstant(compared)) instructions.Add(CilOpCodes.Ldnull);
                        else LoadOperandCore(compared, method, locals, writeLine, null, coerceIntegral: false);
                    instructions.Add(CilOpCodes.Ceq);
                    if (instruction.OpCode == OpCode.CheckNotEqual) { instructions.Add(CilOpCodes.Ldc_I4_0); instructions.Add(CilOpCodes.Ceq); }
                    StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                    break;
                }
                if(nativeArithmeticType!=null)
                    LoadNativeArithmeticOperand(instruction,instruction.Operands[1],context,method,locals,writeLine);
                else LoadOperandCore(instruction.Operands[1], method, locals, writeLine,
                    comparison ? comparisonType ?? DestinationType(instruction.Operands[2]) : nativeArithmeticType ?? integralArithmeticType ?? bitwiseType,
                    coerceIntegral:comparison || nativeArithmeticType!=null || wideBitwise);
                if (EnumArithmeticConversion(instruction.Operands[1], integralArithmeticType ?? bitwiseType) is { } enumConv1)
                    instructions.Add(enumConv1);
                if (floatConversion is { } conv1)
                    instructions.Add(conv1);
                if(nativeArithmeticType!=null)
                    LoadNativeArithmeticOperand(instruction,instruction.Operands[2],context,method,locals,writeLine);
                else LoadOperandCore(instruction.Operands[2], method, locals, writeLine,
                    comparison ? comparisonType ?? DestinationType(instruction.Operands[1]) : nativeArithmeticType ?? integralArithmeticType ?? bitwiseType,
                    coerceIntegral:comparison || nativeArithmeticType!=null || wideBitwise);
                if (EnumArithmeticConversion(instruction.Operands[2], integralArithmeticType ?? bitwiseType) is { } enumConv2)
                    instructions.Add(enumConv2);
                if (floatConversion is { } conv2)
                    instructions.Add(conv2);

                switch (instruction.OpCode)
                {
                    case OpCode.CheckEqual: instructions.Add(CilOpCodes.Ceq); break;
                    case OpCode.CheckGreater: instructions.Add(instruction.UnsignedComparison ? CilOpCodes.Cgt_Un : CilOpCodes.Cgt); break;
                    case OpCode.CheckLess: instructions.Add(instruction.UnsignedComparison ? CilOpCodes.Clt_Un : CilOpCodes.Clt); break;

                    // a != b  ==  (a == b) == 0
                    case OpCode.CheckNotEqual:
                        instructions.Add(CilOpCodes.Ceq);
                        instructions.Add(CilOpCodes.Ldc_I4_0);
                        instructions.Add(CilOpCodes.Ceq);
                        break;
                    // Ordered floating >= must negate unordered-or-less; NaN is false.
                    case OpCode.CheckGreaterOrEqual:
                        instructions.Add(instruction.UnsignedComparison || floatingComparison ? CilOpCodes.Clt_Un : CilOpCodes.Clt);
                        instructions.Add(CilOpCodes.Ldc_I4_0);
                        instructions.Add(CilOpCodes.Ceq);
                        break;
                    // Ordered floating <= must negate unordered-or-greater; NaN is false.
                    case OpCode.CheckLessOrEqual:
                        instructions.Add(instruction.UnsignedComparison || floatingComparison ? CilOpCodes.Cgt_Un : CilOpCodes.Cgt);
                        instructions.Add(CilOpCodes.Ldc_I4_0);
                        instructions.Add(CilOpCodes.Ceq);
                        break;

                    case OpCode.Add: instructions.Add(CilOpCodes.Add); break;
                    case OpCode.Subtract: instructions.Add(CilOpCodes.Sub); break;
                    case OpCode.Multiply: instructions.Add(CilOpCodes.Mul); break;
                    case OpCode.Divide: instructions.Add(CilOpCodes.Div); break;
                    case OpCode.Modulo: instructions.Add(CilOpCodes.Rem); break;

                    case OpCode.ShiftLeft: instructions.Add(CilOpCodes.Shl); break;
                    case OpCode.ShiftRight: instructions.Add(CilOpCodes.Shr); break;
                    case OpCode.ShiftRightUnsigned: instructions.Add(CilOpCodes.Shr_Un); break;

                    case OpCode.And: instructions.Add(CilOpCodes.And); break;
                    case OpCode.Or: instructions.Add(CilOpCodes.Or); break;
                    case OpCode.Xor: instructions.Add(CilOpCodes.Xor); break;
                }

                if(nativeArithmeticType!=null && IntegralLoadConversion(
                    new LocalVariable("nativeResult",new Register(null,"NATIVE_RESULT"),nativeArithmeticType),
                    DestinationType(instruction.Operands[0])) is {} resultConversion)
                    instructions.Add(resultConversion);
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.Absolute:
                if(instruction.NativeFloatingPointSize is not (4 or 8)
                    || context.DeclaringType?.FullName=="System.Math" && context.Name=="Abs")
                    throw new DecompilerException("Native floating absolute requires a nonrecursive runtime intrinsic reference");
                var absoluteType=instruction.NativeFloatingPointSize==4?context.AppContext.SystemTypes.SystemSingleType:
                    context.AppContext.SystemTypes.SystemDoubleType;
                var absoluteSource=instruction.Operands[1];
                if(DestinationType(instruction.Operands[0])?.FullName!=absoluteType.FullName
                    || DestinationType(absoluteSource)?.FullName!=absoluteType.FullName
                        && !(instruction.NativeFloatingPointSize==4 && absoluteSource is FloatLiteral)
                        && !(instruction.NativeFloatingPointSize==8 && absoluteSource is DoubleLiteral))
                    throw new DecompilerException("Native floating absolute source width/type differs");
                var absoluteModule=method.DeclaringModule!;
                var absoluteSignature=instruction.NativeFloatingPointSize==4?absoluteModule.CorLibTypeFactory.Single:
                    absoluteModule.CorLibTypeFactory.Double;
                var absolute=absoluteModule.CorLibTypeFactory.CorLibScope.CreateTypeReference("System","Math")
                    .CreateMemberReference("Abs",MethodSignature.CreateStatic(absoluteSignature,[absoluteSignature]));
                LoadOperand(instruction.Operands[1],method,locals,writeLine,absoluteType);
                instructions.Add(CilOpCodes.Call,absolute);
                StoreToOperand(instruction.Operands[0],method,locals,writeLine);
                break;

            case OpCode.Not:
            case OpCode.Negate:
                var nativeNegateType=instruction.OpCode==OpCode.Negate && instruction.NativeArithmeticSize is 4 or 8
                    && IntegralStackWidth(DestinationType(instruction.Operands[1])?.FullName)!=0
                    && IntegralStackWidth(DestinationType(instruction.Operands[0])?.FullName)!=0
                    ? instruction.NativeArithmeticSize==4?context.AppContext.SystemTypes.SystemUInt32Type
                        :context.AppContext.SystemTypes.SystemUInt64Type : null;
                LoadOperand(instruction.Operands[1], method, locals, writeLine,nativeNegateType);

                if (instruction.OpCode == OpCode.Negate)
                    instructions.Add(CilOpCodes.Neg);
                else if (IsBoolean(instruction.Operands[1], context) && !instruction.NativeBitwiseNot)
                {
                    instructions.Add(CilOpCodes.Ldc_I4_0);
                    instructions.Add(CilOpCodes.Ceq);
                }
                else
                    instructions.Add(CilOpCodes.Not);

                if(nativeNegateType!=null && IntegralLoadConversion(
                    new LocalVariable("nativeNegateResult",new Register(null,"NATIVE_NEGATE_RESULT"),nativeNegateType),
                    DestinationType(instruction.Operands[0])) is {} negateConversion)instructions.Add(negateConversion);
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            default:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic($"Unknown instruction: {instruction}"));
                instructions.Add(CilOpCodes.Call, writeLine);
                break;
        }

        // Return added IL ((BDSP 2026-12-02) only those: copying the whole body per instruction was quadratic in its size)
        var added = new List<CilInstruction>(instructions.Count - startIndex);
        for (var i = startIndex; i < instructions.Count; i++) added.Add(instructions[i]);
        return added;
    }
    
    private static int ConstructorReceiverIndex(Instruction constructorCall) => constructorCall.OpCode == OpCode.CallVoid ? 1 : 2;

    // (gap-dispatch) some instruction on a path from `from` (exclusive) to `to` (exclusive) defines one of `locals`
    private static bool DefinedBetween(ISILControlFlowGraph graph, Instruction from, Instruction to, HashSet<LocalVariable> locals)
    {
        var origin = graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(from));
        if (origin == null) return true;
        var pending = new Queue<(Block Block, int Start)>();
        pending.Enqueue((origin, origin.Instructions.IndexOf(from) + 1));
        var visited = new HashSet<Block>();
        while (pending.TryDequeue(out var item))
        {
            var (block, start) = item;
            if (start == 0 && !visited.Add(block)) continue;
            if (visited.Count > 4096) return true;
            var reached = false;
            for (var i = start; i < block.Instructions.Count; i++)
            {
                var instruction = block.Instructions[i];
                if (ReferenceEquals(instruction, to)) { reached = true; break; }
                if (instruction.Destination is LocalVariable written && locals.Contains(written)) return true;
                // a field / element store into an argument struct (the HFA temp's lanes: stfld on its address)
                if (instruction.OpCode == OpCode.Move && instruction.Operands.Count > 0 && instruction.Operands[0] switch
                    {
                        FieldReference { Local: var owner } => locals.Contains(owner),
                        MemoryOperand { Base: LocalVariable b } => locals.Contains(b),
                        _ => false,
                    }) return true;
            }
            if (!reached) foreach (var successor in block.Successors) pending.Enqueue((successor, 0));
        }
        return false;
    }

    // (BDSP 2026-12-02) which blocks hold each instruction, while IL generation does not move them (FindConstructorCall's
    // origin search scanned every block per allocation, three times per allocation: quadratic on huge methods)
    [System.ThreadStatic] private static (ISILControlFlowGraph Graph, Dictionary<Instruction, (Block Block, int Blocks)> Homes)? _homes;

    private static Dictionary<Instruction, (Block Block, int Blocks)> Homes(ISILControlFlowGraph graph)
    {
        var homes = new Dictionary<Instruction, (Block Block, int Blocks)>(ReferenceEqualityComparer.Instance);
        foreach (var block in graph.Blocks)
            foreach (var instruction in block.Instructions.Distinct(ReferenceEqualityComparer.Instance).Cast<Instruction>())
                homes[instruction] = homes.TryGetValue(instruction, out var home) ? (home.Block, home.Blocks + 1) : (block, 1);
        return homes;
    }

    // Try find the follow up CallVoid for a constructor, after a Newobj.
    internal static Instruction? FindConstructorCall(MethodAnalysisContext context, Instruction newobj)
    {
        var (matches,viaAlias,_)=FindConstructorCalls(context,newobj);
        if(matches.Count!=1)return null;
        // (gap-calls r7) a constructor reached only through a copy of the allocation (`x20 = new A; ... Base..ctor(x20, ..)`, the
        // copy made where two switch cases share the native constructor tail) serves the inlined-constructor form only: there the
        // call stays where it is; a fused newobj would load its arguments at the allocation instead
        if(viaAlias && (newobj.Operands is not [_,TypeAnalysisContext allocated]
            || matches[0].Operands is not [MethodAnalysisContext constructor,..]
            || Cpp2IL.Core.Analysis.TrivialConstructorRecovery.BindConstructorOwner(constructor,allocated)!=null))
            return null;
        return matches[0];
    }

    // every constructor call that takes this allocation (or a copy of it made on the way) as its receiver, on any path from the
    // allocation; whether one went through a copy; whether the allocation is used otherwise before its constructor
    internal static (List<Instruction> Matches,bool ViaAlias,bool UsedBefore) FindConstructorCalls(MethodAnalysisContext context, Instruction newobj)
    {
        var newObject = newobj.Operands[0];

        // A flattened BFS list interleaves mutually exclusive branches, and
        // post-SSA locals may be reused. Follow actual successor paths while
        // this allocation's value is live; never cross a redefinition.
        var graph=context.ControlFlowGraph!;
        Block? origin;
        if(_homes is var (homesGraph,homes) && ReferenceEquals(homesGraph,graph) && homes.TryGetValue(newobj,out var home) && home.Blocks==1)
            origin=home.Block;
        else if(_homes is var (homesGraph2,homes2) && ReferenceEquals(homesGraph2,graph) && !homes2.ContainsKey(newobj))
            origin=null;
        else origin=graph.Blocks.SingleOrDefault(b=>b.Instructions.Contains(newobj));
        var matches=new List<Instruction>();
        if(origin==null)return (matches,false,false);
        var pending=new Queue<(Block Block,int Start,IOperand[] Aliases)>();
        var visited=new HashSet<(Block,int,string)>();
        var viaAlias=false;var usedBefore=false;
        static bool Mentions(IOperand operand,IOperand[] names)=>names.Any(n=>ReferenceEquals(operand,n))
            || operand is MemoryOperand {Base:{ } memoryBase} && names.Any(n=>ReferenceEquals(memoryBase,n))
            || operand is AddressOf {Target:{ } addressed} && names.Any(n=>ReferenceEquals(addressed,n));
        pending.Enqueue((origin,origin.Instructions.IndexOf(newobj)+1,[newObject]));
        while(pending.Count>0)
        {
            var (block,start,aliases)=pending.Dequeue();
            if(!visited.Add((block,start,string.Join(",",aliases.Select(a=>a.GetHashCode())))))continue;
            var stopped=false;
            for(var i=start;i<block.Instructions.Count;i++)
            {
                var candidate=block.Instructions[i];
                if(candidate is {OpCode:OpCode.Call or OpCode.CallVoid,Operands:[MethodAnalysisContext {Name:".ctor"},..]}
                    && ConstructorReceiverIndex(candidate) is var receiver && candidate.Operands.Count>receiver
                    && aliases.Any(a=>ReferenceEquals(candidate.Operands[receiver],a)))
                {
                    if(!matches.Contains(candidate))matches.Add(candidate);
                    viaAlias|=!ReferenceEquals(candidate.Operands[receiver],newObject);
                    stopped=true;break;
                }
                if(ReferenceEquals(candidate.Destination,newObject)){stopped=true;break;}
                if(candidate is {OpCode:OpCode.Move,Operands:[LocalVariable copy,var copied]} && aliases.Any(a=>ReferenceEquals(copied,a)))
                {
                    if(!aliases.Any(a=>ReferenceEquals(a,copy)))aliases=[..aliases,copy];
                    continue;
                }
                if(candidate.Destination is { } written && aliases.Any(a=>ReferenceEquals(a,written)))
                    aliases=aliases.Where(a=>!ReferenceEquals(a,written)).ToArray();
                for(var k=candidate.Destination!=null?1:0;k<candidate.Operands.Count;k++)
                    if(Mentions(candidate.Operands[k],aliases)){usedBefore=true;break;}
            }
            if(!stopped)foreach(var successor in block.Successors)pending.Enqueue((successor,0,aliases));
        }
        return (matches,viaAlias,usedBefore);
    }

    internal static CilOpCode? EnumArithmeticConversion(IOperand operand, TypeAnalysisContext? expected)
    {
        // The native arithmetic has already been typed as a primitive integer.
        // Preserve the enum declaration, but make its integer use explicit in IL
        // so a C# decompiler cannot emit the invalid `int - enum` expression.
        // These conversions are evaluation-stack bit-pattern identities only:
        // never infer an enum width or widen/narrow it to fit another operand.
        if (DestinationType(operand) is not { IsEnumType: true, EnumUnderlyingType: { } underlying })
            return null;
        return (underlying.FullName, expected?.FullName) switch
        {
            ("System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16" or "System.Int32" or "System.UInt32",
                "System.Int32" or "System.UInt32") => CilOpCodes.Conv_I4,
            ("System.Int64" or "System.UInt64", "System.Int64" or "System.UInt64") => CilOpCodes.Conv_I8,
            _ => null,
        };
    }

    private static CilOpCode? FloatArithmeticConversion(Instruction instruction)
    {
        if (instruction.OpCode is not (OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide or OpCode.Modulo))
            return null;

        return (instruction.Operands[0] as LocalVariable)?.Type?.FullName switch
        {
            "System.Single" => CilOpCodes.Conv_R4,
            "System.Double" => CilOpCodes.Conv_R8,
            _ => null,
        };
    }

    // CIL evaluation-stack widths must agree with the exact managed field,
    // element, parameter or result contract. Never coerce references, pointer
    // carriers, bools, floats or unknown storage into integers to silence IL.
    static bool UnsignedIntegral(string? type)=>type is "System.Byte" or "System.UInt16" or "System.Char" or "System.UInt32" or "System.UInt64";

    static int IntegralStackWidth(string? type)=>type switch
    {
        "System.SByte" or "System.Byte" or "System.Int16" or "System.UInt16"
            or "System.Char" or "System.Int32" or "System.UInt32"=>4,
        "System.Int64" or "System.UInt64"=>8,_=>0,
    };

    static void LoadNativeArithmeticOperand(Instruction instruction,IOperand value,MethodAnalysisContext context,
        MethodDefinition method,Dictionary<LocalVariable,CilLocalVariable> locals,IMethodDescriptor writeLine)
    {
        var types=context.AppContext.SystemTypes;
        if(instruction.OpCode==OpCode.Multiply && instruction.NativeArithmeticSize==8 && instruction.NativeMultiplyInputSize==4)
        {
            var narrow=instruction.NativeMultiplySigned?types.SystemInt32Type:types.SystemUInt32Type;
            LoadOperand(value,method,locals,writeLine,narrow);
            // Native long multiply reads W bits, then sign/zero extends each
            // input independently BEFORE the full-width product.
            method.CilMethodBody!.Instructions.Add(instruction.NativeMultiplySigned?CilOpCodes.Conv_I4:CilOpCodes.Conv_U4);
            method.CilMethodBody.Instructions.Add(instruction.NativeMultiplySigned?CilOpCodes.Conv_I8:CilOpCodes.Conv_U8);
        }
        else LoadOperand(value,method,locals,writeLine,NativeIntegerArithmeticType(instruction,context));
    }

    // the 64-bit and the 32-bit operand of a binary op whose two stack widths differ (an immediate counts as 32-bit)
    private static (IOperand Wide, IOperand Narrow)? MixedIntegralWidths(Instruction instruction)
    {
        int Width(IOperand o)
        {
            if (o is Immediate) return 4;
            var t = DestinationType(o); if (t?.IsEnumType == true) t = t.EnumUnderlyingType;
            return IntegralStackWidth(t?.FullName);
        }
        var (a, b) = (instruction.Operands[1], instruction.Operands[2]);
        return (Width(a), Width(b)) switch { (8, 4) => (a, b), (4, 8) => (b, a), _ => null };
    }

    internal static TypeAnalysisContext? NativeIntegerArithmeticType(Instruction instruction,MethodAnalysisContext context)
    {
        // (gap-dispatch r4) an enum result is its underlying integer (SYSFLAG_INDEX)(i + 124) with a 64-bit i)
        var resultType=DestinationType(instruction.Operands[0]);if(resultType?.IsEnumType==true)resultType=resultType.EnumUnderlyingType;
        if(instruction.OpCode is not (OpCode.Add or OpCode.Subtract or OpCode.Multiply)
            || instruction.NativeArithmeticSize is not (4 or 8) || instruction.Operands.Count!=3
            || IntegralStackWidth(resultType?.FullName)==0)return null;
        foreach(var value in instruction.Operands.Skip(1))
        {
            var type=DestinationType(value);if(type?.IsEnumType==true)type=type.EnumUnderlyingType;
            if(value is not Immediate && IntegralStackWidth(type?.FullName)==0)return null;
        }
        // Only modulo add/sub/mul under an explicit native width. Division,
        // shifts, pointer carriers and floats require their own contracts.
        return instruction.NativeArithmeticSize==8?context.AppContext.SystemTypes.SystemUInt64Type
            :context.AppContext.SystemTypes.SystemUInt32Type;
    }

    internal static TypeAnalysisContext? ComparisonStackType(Instruction instruction)
    {
        var a=DestinationType(instruction.Operands[1]);var b=DestinationType(instruction.Operands[2]);
        if(a?.IsEnumType==true)a=a.EnumUnderlyingType;if(b?.IsEnumType==true)b=b.EnumUnderlyingType;
        // (BDSP fork) A native W comparison (cmp w, ...) reads only the low four bytes even
        // when an operand was typed as a 64-bit register value (a packed struct lane, a
        // zero-extended load): compare at 32 bits with the native signedness, not at 64.
        if(instruction.NativeComparisonSize==4 && (IntegralStackWidth(a?.FullName)==8 || IntegralStackWidth(b?.FullName)==8)
            && (a ?? b)?.AppContext.SystemTypes is {} system)
            return instruction.UnsignedComparison ? system.SystemUInt32Type : system.SystemInt32Type;
        // (gap-dispatch r5) a native X comparison of two 32-bit values of different signedness (mov w9, w0 of a uint, ldrsw x8
        // of an int; cmp x9, x8): each register holds its value widened by its own type - compare both at 64 bits (as C# does
        // for uint >= int), not as two I4s
        if(instruction.NativeComparisonSize==8 && IntegralStackWidth(a?.FullName)==4 && IntegralStackWidth(b?.FullName)==4
            && UnsignedIntegral(a!.FullName)!=UnsignedIntegral(b!.FullName))
            return a.AppContext.SystemTypes.SystemInt64Type;
        // Widen the I4 side; never independently swap/narrow the two stack
        // widths or truncate an I8 index just to compare against an I4 length.
        return (IntegralStackWidth(a?.FullName),IntegralStackWidth(b?.FullName)) switch
        { (8,4)=>a,(4,8)=>b,_=>null };
    }

    internal static CilOpCode? IntegralLoadConversion(IOperand operand,TypeAnalysisContext? expected)
    {
        var source=DestinationType(operand);
        if(source?.IsEnumType==true)source=source.EnumUnderlyingType;
        if(expected?.IsEnumType==true)expected=expected.EnumUnderlyingType;
        var from=IntegralStackWidth(source?.FullName);var to=IntegralStackWidth(expected?.FullName);
        if(from==0 || to==0 || from==to)return null;
        if(to==8)return source!.FullName is "System.Byte" or "System.UInt16" or "System.Char" or "System.UInt32"
            ? CilOpCodes.Conv_U8 : CilOpCodes.Conv_I8;
        return expected!.FullName switch
        {
            "System.SByte"=>CilOpCodes.Conv_I1,"System.Byte"=>CilOpCodes.Conv_U1,
            "System.Int16"=>CilOpCodes.Conv_I2,"System.UInt16" or "System.Char"=>CilOpCodes.Conv_U2,
            "System.UInt32"=>CilOpCodes.Conv_U4,_=>CilOpCodes.Conv_I4,
        };
    }

    private static void LoadArrayIndex(IOperand index,MethodDefinition method,
        Dictionary<LocalVariable,CilLocalVariable> locals,IMethodDescriptor writeLine)
    {
        LoadOperand(index,method,locals,writeLine);
        var type=DestinationType(index);
        // These checked width-preserving conversions cannot overflow on the
        // matching 64-bit image. Unlike unchecked conv.i/u, ILSpy recognizes
        // them as normal C# 7.3 long/ulong array indexes, not void* casts.
        if(type is {AppContext.Binary.PointerSizeBytes:8,FullName:"System.Int64" or "System.UInt64"})
            method.CilMethodBody!.Instructions.Add(type.FullName=="System.UInt64"
                ? CilOpCodes.Conv_Ovf_U_Un : CilOpCodes.Conv_Ovf_I);
    }

    // A generic parameter every instantiation of which is a reference type: `class` constraint or a class-type constraint (other
    // than object / ValueType / Enum, which a struct satisfies too)
    private static bool IsReferenceTypeParameter(GenericParameterTypeAnalysisContext parameter)
        => (parameter.Attributes & GenericParameterAttributes.ReferenceTypeConstraint) != 0
           || parameter.ConstraintTypes.Any(c => !c.IsInterface && c is not GenericParameterTypeAnalysisContext
                                                 && c.FullName is not ("System.Object" or "System.ValueType" or "System.Enum"));

    private static void LoadOperand(IOperand operand, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine,
        TypeAnalysisContext? expectedType = null)
    {
        LoadOperandCore(operand,method,locals,writeLine,expectedType,true);
        // (gap-dispatch r3) a value of a generic parameter T where a reference type is wanted (an object argument, a class
        // receiver, the isinst operand): box !T - a no-op for a reference T, a box for a struct T, and what the JIT requires
        // (isinst / object arguments on an unboxed T crashed it compiling PlayerPrefsProvider<T>.Save)
        if (expectedType is { IsValueType: false } and not (GenericParameterTypeAnalysisContext or PointerTypeAnalysisContext
                or ByRefTypeAnalysisContext)
            && !IsZeroConstant(operand)
            && DestinationType(operand) is GenericParameterTypeAnalysisContext genericValue)
            method.CilMethodBody!.Instructions.Add(CilOpCodes.Box, genericValue.ToTypeSignature().ToTypeDefOrRef());
    }

    private static void LoadOperandCore(IOperand operand, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine,
        TypeAnalysisContext? expectedType,bool coerceIntegral)
    {
        var instructions = method.CilMethodBody!.Instructions;

        var module = method.DeclaringModule!;

        // A null reference reaches us as an integer zero, which would otherwise be emitted as a literal 0
        // and read back as a cast from a number.
        // (BDSP) an unmanaged pointer's null is the native integer 0, not an object reference
        // (gap-verify r3) a null managed pointer (a `ref` local that is 0 on some path, IL2CPP's `T* p = NULL`) is the same native
        // zero: `ldc.i4.0; conv.u` (what Unsafe.NullRef<T>() is) - ldnull is an object reference, never valid in a byref slot
        if (expectedType is PointerTypeAnalysisContext or ByRefTypeAnalysisContext && IsZeroConstant(operand))
        {
            instructions.Add(CilOpCodes.Ldc_I4_0);
            instructions.Add(CilOpCodes.Conv_U);
            return;
        }
        // (BDSP 2026-12-02) a zero for a generic parameter that may be a value type is default(T), not null: IL2CPP's shared code
        // the body comes from is the reference-type (__Canon) instance, where default(T) is a null pointer, but the IL method also
        // runs for struct arguments. Mem.Del<T>(ref T p) { p = default; } came out as `ldnull; stloc T` - Del<CameraData> (a struct)
        // made CoreCLR's JIT crash (SIGSEGV in libclrjit) when it compiled that instantiation in battle (tests 07, s_trainers_01).
        if (expectedType is GenericParameterTypeAnalysisContext genericParameter && IsZeroConstant(operand)
            && !IsReferenceTypeParameter(genericParameter))
        {
            var defaultValue = new CilLocalVariable(genericParameter.ToTypeSignature());
            method.CilMethodBody!.LocalVariables.Add(defaultValue);
            instructions.Add(CilOpCodes.Ldloca, defaultValue);
            instructions.Add(CilOpCodes.Initobj, genericParameter.ToTypeSignature().ToTypeDefOrRef());
            instructions.Add(CilOpCodes.Ldloc, defaultValue);
            return;
        }
        if (expectedType is { IsValueType: false } && IsZeroConstant(operand))
        {
            instructions.Add(CilOpCodes.Ldnull);
            return;
        }

        // Enum values have the evaluation-stack width of their metadata
        // underlying type, not the width suggested by an unsigned literal.
        var integralType = expectedType is { IsEnumType: true } ? expectedType.EnumUnderlyingType : expectedType;

        switch (operand)
        {
            // (BDSP fork) an integer constant stored where a float is wanted is that float's BITS: `mov w8, #0x3EDE...;
            // str w8, [x9, x10, lsl #2]` into a float[] element / float field (scvtf conversions are NumericConvert, never this)
            case Immediate { Value: >= int.MinValue and <= uint.MaxValue } singleBits when expectedType?.FullName == "System.Single":
                instructions.Add(CilOpCodes.Ldc_R4, System.BitConverter.Int32BitsToSingle(unchecked((int)singleBits.Value)));
                break;
            case Immediate doubleBits when expectedType?.FullName == "System.Double":
                instructions.Add(CilOpCodes.Ldc_R8, System.BitConverter.Int64BitsToDouble(doubleBits.Value));
                break;
            case Immediate wide when integralType is { FullName: "System.Int64" or "System.UInt64" }:
                // Even zero and one must be I8 for a long field/argument/return.
                instructions.Add(CilOpCodes.Ldc_I8, wide.Value);
                break;
            case Immediate { Value: > int.MaxValue and <= uint.MaxValue } mask
                when integralType is { FullName: "System.Int32" or "System.UInt32" }:
                // An Int32 bitmask such as 0x80000000 is an I4 bit pattern,
                // not an I8 operand merely because its unsigned spelling is positive.
                instructions.Add(CilOpCodes.Ldc_I4, unchecked((int)mask.Value));
                break;
            case Immediate { Value: >= int.MinValue and <= int.MaxValue } immediate:
                instructions.Add(CilOpCodes.Ldc_I4, (int)immediate.Value);
                break;
            case Immediate immediate:
                instructions.Add(CilOpCodes.Ldc_I8, immediate.Value);
                break;
            case FloatLiteral f:
                instructions.Add(CilOpCodes.Ldc_R4, f.Value);
                break;
            case ConstantTable table:
            {
                var system = method.DeclaringModule!.CorLibTypeFactory;
                LoadOperand(table.Index, method, locals, writeLine, null);
                // the index on the stack as an int32 for `switch` (a 64-bit index: conv.i4 - the native bound check keeps it small)
                if (table.Index is LocalVariable { Type.FullName: "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr" }
                    or Immediate) instructions.Add(CilOpCodes.Conv_I4);
                var end = new CilInstructionLabel();
                var cases = table.Values.Select(_ => (ICilLabel)new CilInstructionLabel()).ToList();
                instructions.Add(CilOpCodes.Switch, cases);
                if (table.Float) instructions.Add(CilOpCodes.Ldc_R4, 0f); else instructions.Add(CilOpCodes.Ldc_I4_0);
                instructions.Add(CilOpCodes.Br, end);
                for (var k = 0; k < table.Values.Length; k++)
                {
                    var first = table.Float
                        ? instructions.Add(CilOpCodes.Ldc_R4, System.BitConverter.Int32BitsToSingle(unchecked((int)table.Values[k])))
                        : instructions.Add(CilOpCodes.Ldc_I4, unchecked((int)table.Values[k]));
                    ((CilInstructionLabel)cases[k]).Instruction = first;
                    instructions.Add(CilOpCodes.Br, end);
                }
                end.Instruction = instructions.Add(CilOpCodes.Nop);
                break;
            }
            case PinnedStringAddress pinnedString:
            {
                // ldloc s; stloc pin; ldloc pin; conv.u; dup; brfalse done; call OffsetToStringData; add; done:
                var stringModule = method.DeclaringModule!;
                var pin = new CilLocalVariable(new PinnedTypeSignature(stringModule.CorLibTypeFactory.String));
                method.CilMethodBody!.LocalVariables.Add(pin);
                var offsetToStringData = stringModule.CorLibTypeFactory.CorLibScope
                    .CreateTypeReference("System.Runtime.CompilerServices", "RuntimeHelpers")
                    .CreateMemberReference("get_OffsetToStringData", MethodSignature.CreateStatic(stringModule.CorLibTypeFactory.Int32));
                var stringDone = new CilInstructionLabel();
                LoadLocal(pinnedString.Text, method, locals);
                instructions.Add(CilOpCodes.Stloc, pin);
                instructions.Add(CilOpCodes.Ldloc, pin);
                instructions.Add(CilOpCodes.Conv_U);
                instructions.Add(CilOpCodes.Dup);
                instructions.Add(CilOpCodes.Brfalse, stringDone);
                instructions.Add(CilOpCodes.Call, offsetToStringData);
                instructions.Add(CilOpCodes.Add);
                stringDone.Instruction = instructions.Add(CilOpCodes.Nop);
                break;
            }
            case PinnedArrayAddress pinned:
            {
                var element = pinned.ElementType.ToTypeSignature();
                var pin = new CilLocalVariable(new PinnedTypeSignature(new ByReferenceTypeSignature(element)));
                method.CilMethodBody!.LocalVariables.Add(pin);
                // native computes array+0x20 even for a null/empty array (the caller's ternary drops it): ldelema would throw
                var toNull = new CilInstructionLabel(); var done = new CilInstructionLabel();
                LoadLocal(pinned.Array, method, locals);
                instructions.Add(CilOpCodes.Brfalse, toNull);
                LoadLocal(pinned.Array, method, locals);
                instructions.Add(CilOpCodes.Ldlen);
                instructions.Add(CilOpCodes.Brfalse, toNull);
                LoadLocal(pinned.Array, method, locals);
                instructions.Add(CilOpCodes.Ldc_I4_0);
                instructions.Add(CilOpCodes.Ldelema, element.ToTypeDefOrRef());
                instructions.Add(CilOpCodes.Stloc, pin);
                instructions.Add(CilOpCodes.Ldloc, pin);
                instructions.Add(CilOpCodes.Conv_U);
                instructions.Add(CilOpCodes.Br, done);
                toNull.Instruction = instructions.Add(CilOpCodes.Ldc_I4_0);
                instructions.Add(CilOpCodes.Conv_U);
                done.Instruction = instructions.Add(CilOpCodes.Nop);
                break;
            }
            case DefaultStructValue value:
                var initialized=new CilLocalVariable(value.Type.ToTypeSignature());
                method.CilMethodBody!.LocalVariables.Add(initialized);
                instructions.Add(CilOpCodes.Ldloca,initialized);
                instructions.Add(CilOpCodes.Initobj,value.Type.ToTypeSignature().ToTypeDefOrRef());
                instructions.Add(CilOpCodes.Ldloc,initialized);
                break;
            case DoubleLiteral d:
                instructions.Add(CilOpCodes.Ldc_R8, d.Value);
                break;
            case StringLiteral s:
                instructions.Add(CilOpCodes.Ldstr, s.Value);
                break;
            // (gap-verify r3) a struct value where a value of its offset-0 field's kind is wanted (see HeadFieldRead): that field
            // (AudioManager.Load: audioData._bankName = loadParam - the register held LoadParam's first 8 bytes, its bankName)
            case LocalVariable { Type: { } wholeType } headOwner when expectedType != null
                && (headOwner.IsThis || ParameterFor(headOwner, method) != null || locals.ContainsKey(headOwner))
                && HeadFieldRead(wholeType, expectedType) is { } readHead:
                LoadLocalAddress(headOwner, method, locals);
                instructions.Add(CilOpCodes.Ldfld, readHead.ToFieldDescriptor());
                break;
            case FieldReference { Field.FieldType: { } wholeFieldType } headField when expectedType != null
                && HeadFieldRead(wholeFieldType, expectedType) is { } readFieldHead:
                if (headField.Field.IsStatic) instructions.Add(CilOpCodes.Ldsflda, headField.Field.ToFieldDescriptor());
                else
                {
                    LoadFieldReceiver(headField, method, locals);
                    instructions.Add(CilOpCodes.Ldflda, headField.Field.ToFieldDescriptor());
                }
                instructions.Add(CilOpCodes.Ldfld, readFieldHead.ToFieldDescriptor());
                break;
            case LocalVariable local:
                LoadLocal(local, method, locals);
                break;
            case ArrayLength arrayLength:
                LoadLocal(arrayLength.Array, method, locals);
                instructions.Add(CilOpCodes.Ldlen);
                instructions.Add(CilOpCodes.Conv_I4);
                break;
            case AddressOf { Target: LocalVariable addressed }:
                LoadLocalAddress(addressed, method, locals);
                break;
            case AddressOf { Target: FieldReference addressedField }:
                if (addressedField.Field.IsStatic)
                    instructions.Add(CilOpCodes.Ldsflda, addressedField.Field.ToFieldDescriptor());
                else
                {
                    LoadFieldReceiver(addressedField, method, locals);
                    instructions.Add(CilOpCodes.Ldflda, addressedField.Field.ToFieldDescriptor());
                }
                break;
            case AddressOf { Target: ArrayAccess elementAddress }:
                LoadLocal(elementAddress.Array, method, locals);
                LoadArrayIndex(elementAddress.Index, method, locals, writeLine);
                instructions.Add(CilOpCodes.Ldelema,
                    ((SzArrayTypeAnalysisContext)elementAddress.Array.Type!).ElementType.ToTypeSignature().ToTypeDefOrRef());
                break;
            case ArrayAccess arrayAccess:
                LoadLocal(arrayAccess.Array, method, locals);
                LoadArrayIndex(arrayAccess.Index, method, locals, writeLine);
                EmitArrayElement(instructions,
                    ((SzArrayTypeAnalysisContext)arrayAccess.Array.Type!).ElementType.ToTypeSignature(), false);
                break;
            case FieldReference field:
                if (field.Field.IsStatic)
                {
                    instructions.Add(CilOpCodes.Ldsfld, field.Field.ToFieldDescriptor());
                    break;
                }

                LoadFieldReceiver(field, method, locals);
                instructions.Add(CilOpCodes.Ldfld, field.Field.ToFieldDescriptor());
                break;
            case PointerAccess pointerLoad:
                EmitPointerAddress(pointerLoad, method, locals, writeLine);
                instructions.Add(PointerLoad(pointerLoad.Element));
                break;
            case MemoryOperand memory:
                // (gap-eh verify) an untyped or integer base is a raw address: `[p]` reads memory there, it is not p itself
                // (GetPpColor's lane loads through arr + 0x40 came out as the address stored into Color.r)
                if (memory.Index == null && memory.Addend == 0 && memory.Scale == 0
                    && memory.Base is LocalVariable local2 && !NativePointer(local2)
                    && local2.Type is not (null or { IsValueType: true, IsEnumType: false } and not GenericParameterTypeAnalysisContext))
                {
                    LoadLocal(local2, method, locals);

                    // A load through a managed pointer (byref) dereferences it to yield the referent.
                    if (local2.Type is ByRefTypeAnalysisContext { ElementType: { } referent })
                        // An unconstrained generic parameter may be a value
                        // type at runtime. ldind.ref would misread its storage.
                        // (gap-eh verify) an unmanaged pointer referent (SEND_DATA_BUFFER*&) is a native int: ldind.i, not ldind.ref
                        instructions.Add(referent is PointerTypeAnalysisContext ? new CilInstruction(CilOpCodes.Ldind_I)
                            : referent.IsValueType || referent is GenericParameterTypeAnalysisContext
                            ? new CilInstruction(CilOpCodes.Ldobj, referent.ToTypeSignature().ToTypeDefOrRef())
                            : new CilInstruction(CilOpCodes.Ldind_Ref));
                    break;
                }
                instructions.Add(CilOpCodes.Ldstr, Diagnostic("Unmanaged memory load: " + operand));
                instructions.Add(CilOpCodes.Call, writeLine);
                instructions.Add(CilOpCodes.Ldc_I4_0);
                instructions.Add(CilOpCodes.Conv_I);
                break;
            case RuntimeMethodInfoAnalysisContext runtimeMethod:
                // A delegate constructor takes its target as a native pointer, which is exactly ldftn.
                if (expectedType?.FullName == "System.IntPtr")
                {
                    instructions.Add(CilOpCodes.Ldftn, runtimeMethod.RepresentedMethod.ToMethodDescriptor());
                    break;
                }

                //Not fully implemented, these basically shouldn't actually ever exist in the final IL.
                instructions.Add(CilOpCodes.Ldc_I4_0);
                instructions.Add(CilOpCodes.Conv_I);
                break;
            case RuntimeFieldInfoAnalysisContext runtimeField:
                // fieldof(F), e.g. the handle InitializeArray takes.
                if (expectedType?.FullName == "System.RuntimeFieldHandle")
                {
                    instructions.Add(CilOpCodes.Ldtoken, runtimeField.RepresentedField.ToFieldDescriptor());
                    break;
                }

                instructions.Add(CilOpCodes.Ldc_I4_0);
                instructions.Add(CilOpCodes.Conv_I);
                break;
            case RuntimeClassTypeAnalysisContext runtimeClass when expectedType?.FullName == "System.RuntimeTypeHandle":
                instructions.Add(CilOpCodes.Ldtoken, runtimeClass.RepresentedType.ToTypeSignature().ToTypeDefOrRef());
                break;
            case RuntimeClassTypeAnalysisContext or RgctxTableTypeAnalysisContext
                or MethodRgctxTableTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext:
                instructions.Add(CilOpCodes.Ldc_I4_0);
                instructions.Add(CilOpCodes.Conv_I);
                break;
            case TypeAnalysisContext type:
                if (expectedType?.FullName == "System.RuntimeTypeHandle")
                {
                    instructions.Add(CilOpCodes.Ldtoken, type.ToTypeSignature().ToTypeDefOrRef());
                    break;
                }
                //typeof(T)
                var corLibScope = module.CorLibTypeFactory.CorLibScope;
                var typeFromHandle = corLibScope
                    .CreateTypeReference("System", "Type")
                    .CreateMemberReference("GetTypeFromHandle", MethodSignature.CreateStatic(
                        corLibScope.CreateTypeReference("System", "Type").ToTypeSignature(false),
                        [corLibScope.CreateTypeReference("System", "RuntimeTypeHandle").ToTypeSignature(true)]));

                instructions.Add(CilOpCodes.Ldtoken, type.ToTypeSignature().ToTypeDefOrRef());
                instructions.Add(CilOpCodes.Call, typeFromHandle);
                break;
            default:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic("Unknown operand: " + operand));
                instructions.Add(CilOpCodes.Call, writeLine);
                instructions.Add(CilOpCodes.Ldnull);
                break;
        }
        if(coerceIntegral && IntegralLoadConversion(operand,expectedType) is {} integralConversion)
        {
            if(integralConversion==CilOpCodes.Conv_I8 && UnsignedWordValue(operand))integralConversion=CilOpCodes.Conv_U8;
            if(SignExtendReport!=null && integralConversion==CilOpCodes.Conv_I8)ReportSignExtension(operand,"load");
            instructions.Add(integralConversion);
        }
    }
    
    private static bool TryEmitExactTypeComparison(Instruction instruction, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        var left = instruction.Operands[1];
        var right = instruction.Operands[2];

        IOperand typeOperand;
        LocalVariable objLocal;

        if (left is TypeAnalysisContext && IsKlassPointerLoad(right, out var rightLocal))
            (typeOperand, objLocal) = (left, rightLocal);
        else if (right is TypeAnalysisContext && IsKlassPointerLoad(left, out var leftLocal))
            (typeOperand, objLocal) = (right, leftLocal);
        else
            return false;

        var module = method.DeclaringModule!;
        var instructions = method.CilMethodBody!.Instructions;

        var getType = module.CorLibTypeFactory.CorLibScope
            .CreateTypeReference("System", "Object")
            .CreateMemberReference("GetType", MethodSignature.CreateInstance(
                module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "Type").ToTypeSignature(false)));

        LoadLocal(objLocal, method, locals);
        instructions.Add(CilOpCodes.Callvirt, getType);
        LoadOperand(typeOperand, method, locals, writeLine); // emits typeof(T)
        instructions.Add(CilOpCodes.Ceq);

        if (instruction.OpCode == OpCode.CheckNotEqual)
        {
            instructions.Add(CilOpCodes.Ldc_I4_0);
            instructions.Add(CilOpCodes.Ceq);
        }

        StoreToOperand(instruction.Operands[0], method, locals, writeLine);
        return true;
    }
    
    private static bool TryEmitScalarStructComparison(Instruction instruction, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        if (instruction.Operands.Count != 3 || DestinationType(instruction.Operands[1]) is not { IsValueType: true } left
            || DestinationType(instruction.Operands[2]) is not { IsValueType: true } right
            || !TrivialConstructorRecovery.SameType(left, right)
            || NativeScalarStructComparison.Find(left, instruction.NativeComparisonSize) is not { } getter) return false;
        var code = method.CilMethodBody!.Instructions;
        foreach (var operand in instruction.Operands.Skip(1))
        {
            // A fresh, addressable CURRENT value preserves operand evaluation
            // order and needs no private field access or unsafe reinterpretation.
            var scratch = new CilLocalVariable(left.ToTypeSignature());
            method.CilMethodBody.LocalVariables.Add(scratch);
            LoadOperand(operand, method, locals, writeLine);
            code.Add(CilOpCodes.Stloc, scratch);
            code.Add(CilOpCodes.Ldloca, scratch);
            code.Add(CilOpCodes.Call, getter.ToMethodDescriptor());
        }
        code.Add(CilOpCodes.Ceq);
        if (instruction.OpCode == OpCode.CheckNotEqual)
        {
            code.Add(CilOpCodes.Ldc_I4_0); code.Add(CilOpCodes.Ceq);
        }
        StoreToOperand(instruction.Operands[0], method, locals, writeLine);
        return true;
    }

    // (gap-verify) `x as SealedT` / an exact class test inlined: ldr x10, [obj]; ldr x9, =T's class; cmp x10, x9 - the klass load
    // stays in its own local when obj is used again (csel x8, x8, xzr, eq). Such a local was emitted as a native int holding obj
    // itself (verify: stores O into a I local), compared with typeof(T): never equal. A local of the runtime class type whose every
    // definition is a klass load from a reference (or a plain type constant, or another such local) and whose every use is an
    // equality test against a type constant or another such local holds exactly obj.GetType() / typeof(T): System.Type, and the
    // tests compare the Type objects (exact type, as the class pointers).
    private static HashSet<LocalVariable> ExactTypeLocals(MethodAnalysisContext context)
    {
        var result = new HashSet<LocalVariable>();
        if (context.ControlFlowGraph is not { } graph) return result;
        static bool TypeConstant(IOperand o) => o is TypeAnalysisContext and not (RuntimeClassTypeAnalysisContext or RgctxTableTypeAnalysisContext
            or MethodRgctxTableTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext) && o is not GenericParameterTypeAnalysisContext;
        foreach (var local in context.Locals)
            if (local.Type is RuntimeClassTypeAnalysisContext && !local.IsThis) result.Add(local);
        // (gap-verify r6) or an untyped / native-int register a class constant is copied into (`mov x9, x8` of a klass both arms of a
        // csel compare: the sealed `asset as GameObject` re-test of the AppendLoad* callbacks - "stores O into a I local"): the
        // same use check below decides
        foreach (var instruction in graph.Instructions)
            if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable { Type: null or { FullName: "System.IntPtr" } } copy, var constant] }
                && TypeConstant(constant) && !copy.IsThis && copy.ParameterIndex < 0)
                result.Add(copy);
        bool changed = true;
        while (changed && result.Count > 0)
        {
            changed = false;
            foreach (var local in result.ToArray())
            {
                var ok = true; var definitions = 0;
                foreach (var instruction in graph.Instructions)
                {
                    var operands = instruction.Operands;
                    for (var i = 0; i < operands.Count && ok; i++)
                    {
                        if (!Mentions(operands[i], local)) continue;
                        if (instruction.OpCode == OpCode.Move && i == 0 && operands.Count == 2 && ReferenceEquals(operands[0], local))
                        {
                            definitions++;
                            ok = IsKlassPointerLoad(operands[1], out _) || TypeConstant(operands[1])
                                 || operands[1] is LocalVariable other && result.Contains(other);
                        }
                        else if (instruction.OpCode == OpCode.Move && i == 1 && operands.Count == 2 && ReferenceEquals(operands[1], local))
                            ok = operands[0] is LocalVariable target && result.Contains(target);
                        else if (instruction.OpCode is OpCode.CheckEqual or OpCode.CheckNotEqual && operands.Count == 3 && i > 0
                                 && ReferenceEquals(operands[i], local))
                        {
                            var otherSide = operands[i == 1 ? 2 : 1];
                            ok = TypeConstant(otherSide) || otherSide is LocalVariable peer && result.Contains(peer);
                        }
                        else ok = false;
                    }
                    if (!ok) break;
                }
                if (!ok || definitions == 0 || local.ParameterIndex >= 0 || local.IsReturn || local.IsMethodInfo) { result.Remove(local); changed = true; }
            }
        }
        return result;
    }

    private static bool Mentions(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        MemoryOperand m => m.Base is { } b && Mentions(b, local) || m.Index is { } x && Mentions(x, local),
        AddressOf a => Mentions(a.Target, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Mentions(f.Parent, local),
        _ => false,
    };

    private static bool IsKlassPointerLoad(IOperand operand, out LocalVariable local)
    {
        if (operand is MemoryOperand { Index: null, Addend: 0, Scale: 0, Base: LocalVariable { Type.IsValueType: false } baseLocal })
        {
            local = baseLocal;
            return true;
        }

        local = null!;
        return false;
    }

    private static void PushDefaultOf(TypeAnalysisContext type, CilInstructionCollection instructions)
    {
        //TODO Remove this, we should be handling arguments correctly in ISIL resolution, this is a hack to emit balanced stacks.
        //TODO At the *very* least we should emit a console.writeline saying that we did this.
        if (!type.IsValueType)
        {
            instructions.Add(CilOpCodes.Ldnull);
            return;
        }

        switch (type.FullName)
        {
            case "System.Single": instructions.Add(CilOpCodes.Ldc_R4, 0f); break;
            case "System.Double": instructions.Add(CilOpCodes.Ldc_R8, 0d); break;
            case "System.Int64" or "System.UInt64": instructions.Add(CilOpCodes.Ldc_I8, 0L); break;
            default: instructions.Add(CilOpCodes.Ldc_I4_0); break;
        }
    }

    private static bool IsBoolean(IOperand operand, MethodAnalysisContext context) =>
        operand is LocalVariable { Type: { } type } && type == context.AppContext.SystemTypes.SystemBooleanType;

    private static bool IsZeroConstant(IOperand operand) => operand is Immediate { Value: 0 };
    
    // (gap-verify r3) the offset-0 field of a struct that a store of a non-struct value into the struct fills (see OpCode.Move):
    // a reference of the field's type (or a type deriving from it), or an integer / float exactly as wide as the field and the
    // native store; null for anything else (a packed store of several fields, a value of another kind, an unknown width)
    private static FieldAnalysisContext? HeadFieldStored(TypeAnalysisContext holder, IOperand value, int nativeWriteSize, int pointerSize)
    {
        if (TypeSizes.IsScalarValueType(holder) || holder is GenericInstanceTypeAnalysisContext || holder.HasAnyGenericParameters())
            return null;
        if (holder.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0)
                .OrderBy(f => f.Offset).FirstOrDefault() is not { Offset: 0 } head)
            return null;
        var fieldType = head.FieldType;
        if (fieldType is GenericParameterTypeAnalysisContext or PointerTypeAnalysisContext or ByRefTypeAnalysisContext)
            return null;
        var storage = fieldType.IsEnumType ? fieldType.EnumUnderlyingType : fieldType;
        if (storage == null) return null;
        var isFloat = storage.FullName is "System.Single" or "System.Double";
        var isInteger = TypeSizes.IsScalarValueType(storage) && !isFloat && storage.FullName is not ("System.IntPtr" or "System.UIntPtr");
        var fieldSize = fieldType.IsValueType ? TypeSizes.UnboxedSize(storage, pointerSize) : pointerSize;
        switch (value)
        {
            case LocalVariable { Type: { } valueType } when !fieldType.IsValueType:
                if (valueType.IsValueType || valueType is GenericParameterTypeAnalysisContext or PointerTypeAnalysisContext
                        or ByRefTypeAnalysisContext || nativeWriteSize != 0 && nativeWriteSize != pointerSize)
                    return null;
                return Cpp2IL.Core.Extensions.AccessibilityExtensions.IsAssignableTo(valueType, fieldType) ? head : null;
            case LocalVariable { Type: { IsValueType: true } valueType } when isInteger || isFloat:
                var valueStorage = valueType.IsEnumType ? valueType.EnumUnderlyingType : valueType;
                if (valueStorage == null || !TypeSizes.IsScalarValueType(valueStorage)) return null;
                var valueFloat = valueStorage.FullName is "System.Single" or "System.Double";
                var valueSize = TypeSizes.UnboxedSize(valueStorage, pointerSize);
                // (gap-verify r8) or a wider store whose extra bytes are padding after the field, of a value exactly as wide as the
                // field (NexPlugin CppArray {int count; IntPtr ptr} copied piecewise: `ldr x8, [src]; str x8, [dst]` - the read was
                // narrowed to count, the store also carried count's 4 padding bytes)
                if (nativeWriteSize != fieldSize
                    && !(nativeWriteSize > fieldSize && valueSize == fieldSize && !valueFloat
                        && holder.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0 && !ReferenceEquals(f, head))
                            .All(f => f.Offset >= nativeWriteSize) && TypeSizes.UnboxedSize(holder, pointerSize) >= nativeWriteSize)) return null;
                if (isFloat) return valueFloat && valueSize == fieldSize ? head : null;
                return !valueFloat && valueStorage.FullName is not ("System.IntPtr" or "System.UIntPtr")
                       && valueSize >= fieldSize && (valueSize <= 4) == (fieldSize <= 4) ? head : null;
            case Immediate { Value: var constant } when (isInteger || storage.FullName == "System.Single") && nativeWriteSize == fieldSize:
                if (fieldSize >= 8) return head;
                var high = constant >> (int)(8 * fieldSize);
                return high == 0 || high == -1 && constant < 0 ? head : null;
            default:
                return null;
        }
    }

    // (gap-verify r3) the field of a struct value that stands for it where a value of another kind is wanted: the offset-0 field
    // of a reference type the wanted class takes (a register holding a struct holds its first 8 bytes - that reference), or the
    // only field of a one-field wrapper (PokeTypePair.value, nn.Result.innerValue, BTL_ACTION_PARAM.raw) of the same scalar
    // kind. Never for object / ValueType / an interface (that is a box of the struct) or a multi-field struct read as a scalar
    // (packed lanes)
    private static FieldAnalysisContext? HeadFieldRead(TypeAnalysisContext holder, TypeAnalysisContext wanted)
    {
        if (!holder.IsValueType || holder.IsEnumType || TypeSizes.IsScalarValueType(holder) || holder is GenericInstanceTypeAnalysisContext
            || holder.HasAnyGenericParameters() || wanted is GenericParameterTypeAnalysisContext or PointerTypeAnalysisContext or ByRefTypeAnalysisContext
            || TrivialConstructorRecovery.SameType(holder, wanted) || holder.FullName == wanted.FullName)
            return null;
        var fields = holder.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0).OrderBy(f => f.Offset).ToList();
        if (fields.Count == 0 || fields[0].Offset != 0 || fields.Count(f => f.Offset == 0) != 1) return null;
        var head = fields[0];
        var headType = head.FieldType;
        if (headType is GenericParameterTypeAnalysisContext or PointerTypeAnalysisContext or ByRefTypeAnalysisContext) return null;
        if (!wanted.IsValueType)
        {
            if (wanted.IsInterface || wanted.FullName is "System.Object" or "System.ValueType" or "System.Enum" || headType.IsValueType)
                return null;
            return Cpp2IL.Core.Extensions.AccessibilityExtensions.IsAssignableTo(headType, wanted) ? head : null;
        }
        if (fields.Count != 1 || !headType.IsValueType) return null;
        var headStorage = headType.IsEnumType ? headType.EnumUnderlyingType : headType;
        var wantedStorage = wanted.IsEnumType ? wanted.EnumUnderlyingType : wanted;
        if (headStorage == null || wantedStorage == null || !TypeSizes.IsScalarValueType(headStorage) || !TypeSizes.IsScalarValueType(wantedStorage))
            return null;
        var headFloat = headStorage.FullName is "System.Single" or "System.Double";
        var wantedFloat = wantedStorage.FullName is "System.Single" or "System.Double";
        if (headFloat != wantedFloat || headFloat && headStorage.FullName != wantedStorage.FullName) return null;
        // the field must be all of the struct: a fixed buffer (<bankUniqueID>e__FixedBuffer: one byte field, 8 bytes) read whole
        // is its bytes, not its first element
        return TypeSizes.UnboxedSize(holder, 8) == TypeSizes.UnboxedSize(headStorage, 8) ? head : null;
    }

    // (gap-verify r3, gate-hole probe) CPP2IL_PARTIAL_COPY_REPORT=<file>: every whole struct copy emitted whose native access was
    // narrower than the struct (a 4-byte read of an X8 hidden-return slot lifted as `copy = slot` - CheckAttackMotionTimming in
    // a gap-boot intermediate dropped the field stores after it and still passed verify + diffscan). One line per copy:
    // method rva, native address, struct, native read / write width, struct size. Report only; no behaviour change.
    private static readonly object PartialCopyReportLock = new();
    // the report file: CPP2IL_PARTIAL_COPY_REPORT, else beside a full run's address map (<run>-addresses.tsv ->
    // <run>-partial_copies.tsv, what prepare.sh's warning list reads); emptied when the process starts
    private static readonly string? PartialCopyReportPath = ResolvePartialCopyReportPath();
    private static string? ResolvePartialCopyReportPath()
    {
        var path = System.Environment.GetEnvironmentVariable("CPP2IL_PARTIAL_COPY_REPORT");
        if (string.IsNullOrEmpty(path) && System.Environment.GetEnvironmentVariable("CPP2IL_ADDRESS_MAP") is { Length: > 0 } map
            && map.EndsWith("-addresses.tsv", System.StringComparison.Ordinal))
            path = map.Substring(0, map.Length - "-addresses.tsv".Length) + "-partial_copies.tsv";
        if (string.IsNullOrEmpty(path)) return null;
        try { System.IO.File.WriteAllText(path, ""); } catch { return null; }
        return path;
    }
    private static void ReportPartialWholeCopy(MethodAnalysisContext context, Instruction instruction)
    {
        var path = PartialCopyReportPath;
        if (path == null || instruction.Operands is not [var destination, var source]) return;
        if (DestinationType(destination) is not { IsValueType: true, IsEnumType: false } type || TypeSizes.IsScalarValueType(type)
            || type.HasAnyGenericParameters()) return;
        var sourceType = source switch
        {
            LocalVariable l => l.Type,
            FieldReference f => f.Field.FieldType,
            MemoryOperand { Base: LocalVariable { Type: ByRefTypeAnalysisContext { ElementType: var referent } }, Index: null, Addend: 0 } => referent,
            ArrayAccess { Array.Type: SzArrayTypeAnalysisContext { ElementType: var element } } => element,
            _ => null,
        };
        if (sourceType == null || !TrivialConstructorRecovery.SameType(sourceType, type) && sourceType.FullName != type.FullName) return;
        var size = type is GenericInstanceTypeAnalysisContext
            ? ClosedGenericValueLayout.TryGet(type, 8)?.Size ?? 0 : TypeSizes.UnboxedSize(type, 8);
        var read = instruction.NativeReadSize; var write = instruction.NativeWriteSize;
        if (size <= 0 || !(read > 0 && read < size || write > 0 && write < size)) return;
        lock (PartialCopyReportLock)
            System.IO.File.AppendAllText(path, $"{context.UnderlyingPointer:X}\t{instruction.NativeAddress:X}\t{type.FullName}\t{read}\t{write}\t{size}\t{context.FullName}\n");
    }

    private static TypeAnalysisContext? DestinationType(IOperand destination) =>
        destination switch
        {
            LocalVariable local => local.Type,
            FieldReference field => field.Field.FieldType,
            ArrayAccess { Array.Type: SzArrayTypeAnalysisContext array } => array.ElementType,
            MemoryOperand { Base: LocalVariable { Type: ByRefTypeAnalysisContext reference }, Index: null, Scale: 0, Addend: 0 } => reference.ElementType,
            _ => null
        };

    private static void BindParameterIdentities(MethodAnalysisContext context)
    {
        // The complete ordered incoming set, not display names, identifies
        // parameters. A partial set needs explicit ordinals from CreateAll.
        var incoming=context.ParameterLocals.Where(l=>!l.IsThis && !l.IsMethodInfo).ToArray();
        if(incoming.Length!=context.Parameters.Count)return;
        for(var ordinal=0;ordinal<incoming.Length;ordinal++)
        {
            if(incoming[ordinal].ParameterIndex<0)incoming[ordinal].ParameterIndex=context.Parameters[ordinal].ParameterIndex;
        }
    }

    private static AsmResolver.DotNet.Collections.Parameter? ParameterFor(LocalVariable local,MethodDefinition method)
    {
        if(local.ParameterIndex<0)return null;
        var signatureIndex=local.ParameterIndex+method.Parameters.MethodSignatureIndexBase;
        if(!method.Parameters.ContainsSignatureIndex(signatureIndex))
            throw new DecompilerException("incoming parameter ordinal outside managed signature");
        return method.Parameters.GetBySignatureIndex(signatureIndex);
    }

    // (gap-verify r8) no instruction writes into the local's fields / memory or takes its address: it is only read as a value
    private static bool OnlyReadAsValue(MethodAnalysisContext context, LocalVariable local)
    {
        if (context.ControlFlowGraph is not { } graph) return false;
        static bool Inside(IOperand? o, LocalVariable l) => o switch
        {
            FieldReference f => ReferenceEquals(f.Local, l) || f.Parent != null && Inside(f.Parent, l),
            MemoryOperand m => m.Base is LocalVariable b && ReferenceEquals(b, l) || m.Index is LocalVariable x && ReferenceEquals(x, l),
            AddressOf a => a.Target is LocalVariable t && ReferenceEquals(t, l) || Inside(a.Target, l),
            _ => false
        };
        foreach (var i in graph.Instructions)
        {
            if (i.Operands.Any(o => o is AddressOf a && (a.Target is LocalVariable t && ReferenceEquals(t, local) || Inside(a.Target, local)))) return false;
            if (i.Operands.Count > 0 && i.OpCode == OpCode.Move && i.Operands[0] is FieldReference or MemoryOperand && Inside(i.Operands[0], local)) return false;
        }
        return true;
    }

    private static void LoadLocal(LocalVariable local, MethodDefinition method, Dictionary<LocalVariable, CilLocalVariable> locals)
    {
        var instructions = method.CilMethodBody!.Instructions;

        if (local.IsThis)
        {
            instructions.Add(CilOpCodes.Ldarg_0);
            return;
        }

        var parameter = ParameterFor(local,method);

        if (parameter != null)
            instructions.Add(CilOpCodes.Ldarg, parameter);
        else
            instructions.Add(CilOpCodes.Ldloc, locals[local]);
    }

    private static void LoadLocalAddress(LocalVariable local, MethodDefinition method, Dictionary<LocalVariable, CilLocalVariable> locals)
    {
        var instructions = method.CilMethodBody!.Instructions;
        if (local.IsThis)
        {
            if (method.Signature?.HasThis != true)
                throw new DecompilerException("this address requested in static method");
            // A value-type this is already a managed pointer. Taking the
            // address of a class this instead addresses its argument slot.
            if (local.Type?.IsValueType == true) instructions.Add(CilOpCodes.Ldarg_0);
            else instructions.Add(CilOpCodes.Ldarga, method.Parameters.GetBySignatureIndex(0));
            return;
        }
        var parameter = ParameterFor(local, method);
        if (parameter != null) instructions.Add(CilOpCodes.Ldarga, parameter);
        else instructions.Add(CilOpCodes.Ldloca, locals[local]);
    }

    private static void LoadFieldReceiver(FieldReference field,MethodDefinition method,Dictionary<LocalVariable,CilLocalVariable> locals)
        => LoadFieldReceiver(field,field.Local,method,locals);

    private static void LoadFieldReceiver(FieldReference field,LocalVariable root,MethodDefinition method,Dictionary<LocalVariable,CilLocalVariable> locals)
    {
        if(field.Parent==null)
        {
            if(root.Type?.IsValueType==true && !root.IsThis)
            {
                var parameter=ParameterFor(root,method);
                if(parameter!=null) method.CilMethodBody!.Instructions.Add(CilOpCodes.Ldarga,parameter);
                else method.CilMethodBody!.Instructions.Add(CilOpCodes.Ldloca,locals[root]);
            }
            else LoadLocal(root,method,locals);
            return;
        }
        if(field.Parent.Field.IsStatic)
            method.CilMethodBody!.Instructions.Add(CilOpCodes.Ldsflda,field.Parent.Field.ToFieldDescriptor());
        else
        {
            LoadFieldReceiver(field.Parent,root,method,locals);
            method.CilMethodBody!.Instructions.Add(CilOpCodes.Ldflda,field.Parent.Field.ToFieldDescriptor());
        }
    }

    // (BDSP fork) Base + Index*Scale + Addend as a native int
    private static void EmitPointerAddress(PointerAccess access, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        var instructions = method.CilMethodBody!.Instructions;
        LoadLocal(access.Base, method, locals);
        if (access.Index != null)
        {
            LoadOperand(access.Index, method, locals, writeLine);
            instructions.Add(CilOpCodes.Conv_I);
            if (access.Scale > 1)
            {
                instructions.Add(CilOpCodes.Ldc_I4, checked((int)access.Scale));
                instructions.Add(CilOpCodes.Conv_I);
                instructions.Add(CilOpCodes.Mul);
            }
            instructions.Add(CilOpCodes.Add);
        }
        if (access.Addend != 0)
        {
            instructions.Add(CilOpCodes.Ldc_I8, access.Addend);
            instructions.Add(CilOpCodes.Conv_I);
            instructions.Add(CilOpCodes.Add);
        }
    }

    private static CilInstruction PointerLoad(TypeAnalysisContext element) => element.FullName switch
    {
        "System.Byte" or "System.Boolean" => new(CilOpCodes.Ldind_U1),
        "System.SByte" => new(CilOpCodes.Ldind_I1),
        "System.Int16" => new(CilOpCodes.Ldind_I2),
        "System.UInt16" or "System.Char" => new(CilOpCodes.Ldind_U2),
        "System.Int32" => new(CilOpCodes.Ldind_I4),
        "System.UInt32" => new(CilOpCodes.Ldind_U4),
        "System.Int64" or "System.UInt64" => new(CilOpCodes.Ldind_I8),
        "System.Single" => new(CilOpCodes.Ldind_R4),
        "System.Double" => new(CilOpCodes.Ldind_R8),
        "System.IntPtr" or "System.UIntPtr" => new(CilOpCodes.Ldind_I),
        _ when element is PointerTypeAnalysisContext => new(CilOpCodes.Ldind_I),
        _ when element.IsValueType => new(CilOpCodes.Ldobj, element.ToTypeSignature().ToTypeDefOrRef()),
        _ => new(CilOpCodes.Ldind_Ref),
    };

    private static CilInstruction PointerStore(TypeAnalysisContext element) => element.FullName switch
    {
        "System.Byte" or "System.Boolean" or "System.SByte" => new(CilOpCodes.Stind_I1),
        "System.Int16" or "System.UInt16" or "System.Char" => new(CilOpCodes.Stind_I2),
        "System.Int32" or "System.UInt32" => new(CilOpCodes.Stind_I4),
        "System.Int64" or "System.UInt64" => new(CilOpCodes.Stind_I8),
        "System.Single" => new(CilOpCodes.Stind_R4),
        "System.Double" => new(CilOpCodes.Stind_R8),
        "System.IntPtr" or "System.UIntPtr" => new(CilOpCodes.Stind_I),
        _ when element is PointerTypeAnalysisContext => new(CilOpCodes.Stind_I),
        _ when element.IsValueType => new(CilOpCodes.Stobj, element.ToTypeSignature().ToTypeDefOrRef()),
        _ => new(CilOpCodes.Stind_Ref),
    };

    private static void StoreToOperand(IOperand operand, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        var instructions = method.CilMethodBody!.Instructions;

        switch (operand)
        {
            case LocalVariable local:
                instructions.Add(CilOpCodes.Stloc, locals[local]);
                break;

            case FieldReference field:
                var fieldDescriptor = field.Field.ToFieldDescriptor();

                if (field.Field.IsStatic)
                {
                    instructions.Add(CilOpCodes.Stsfld, fieldDescriptor);
                    break;
                }

                // stfld wants the object underneath the value, but the value is already on the stack, so
                // park it in a temporary while we load the object.
                var scratch = new CilLocalVariable(fieldDescriptor.Signature!.FieldType);
                method.CilMethodBody!.LocalVariables.Add(scratch);

                instructions.Add(CilOpCodes.Stloc, scratch);
                LoadFieldReceiver(field, method, locals);
                instructions.Add(CilOpCodes.Ldloc, scratch);
                instructions.Add(CilOpCodes.Stfld, fieldDescriptor);
                break;

            case ArrayAccess arrayAccess:
                // stelem needs array and index before the value, so the same trick as stfld
                var elementType = ((SzArrayTypeAnalysisContext)arrayAccess.Array.Type!).ElementType;
                var elementScratch = new CilLocalVariable(elementType.ToTypeSignature());
                method.CilMethodBody!.LocalVariables.Add(elementScratch);

                instructions.Add(CilOpCodes.Stloc, elementScratch);
                LoadLocal(arrayAccess.Array, method, locals);
                LoadArrayIndex(arrayAccess.Index, method, locals, writeLine);
                instructions.Add(CilOpCodes.Ldloc, elementScratch);
                EmitArrayElement(instructions, elementType.ToTypeSignature(), true);
                break;

            case PointerAccess pointerStore:
            {
                // the value is on the stack: park it, compute the address, store
                var parked = new CilLocalVariable(pointerStore.Element.ToTypeSignature());
                method.CilMethodBody!.LocalVariables.Add(parked);
                instructions.Add(CilOpCodes.Stloc, parked);
                EmitPointerAddress(pointerStore, method, locals, writeLine);
                instructions.Add(CilOpCodes.Ldloc, parked);
                instructions.Add(PointerStore(pointerStore.Element));
                break;
            }
            case MemoryOperand memory:
                // (gap-verify r5) an untyped or integer / enum base is a raw address, and `[p] = v` writes memory there - never the
                // local p itself (BTL_SEQ_FUNC_DEF_DprParticleCreateSeal's cached delegate `str x26, [x22]` with x22 = displayClass +
                // 0x20 came out as `p = action`, the field store lost; DigBoard.DigMap's `BuildupMap[y, x]--` as `p = v - 1`). A
                // struct-typed base (a return buffer, a struct `this`) is the struct's own storage: the whole value, as before
                if (memory.Index == null && memory.Addend == 0 && memory.Scale == 0
                    && memory.Base is LocalVariable local2 && !NativePointer(local2)
                    && local2.Type is { } baseType && !(baseType.IsValueType && (baseType.IsEnumType || TypeSizes.IsScalarValueType(baseType))))
                {
                    if (local2.Type is ByRefTypeAnalysisContext { ElementType: { } referent })
                    {
                        var value = new CilLocalVariable(referent.ToTypeSignature());
                        method.CilMethodBody!.LocalVariables.Add(value);
                        instructions.Add(CilOpCodes.Stloc, value);
                        LoadLocal(local2, method, locals);
                        instructions.Add(CilOpCodes.Ldloc, value);
                        // stobj !0 is valid for both generic instantiation
                        // kinds; stind.ref is valid only for known references.
                        instructions.Add(referent is PointerTypeAnalysisContext ? new CilInstruction(CilOpCodes.Stind_I)
                            : referent.IsValueType || referent is GenericParameterTypeAnalysisContext
                            ? new CilInstruction(CilOpCodes.Stobj, referent.ToTypeSignature().ToTypeDefOrRef())
                            : new CilInstruction(CilOpCodes.Stind_Ref));
                    }
                    else
                        instructions.Add(CilOpCodes.Stloc, locals[local2]);
                    break;
                }
                instructions.Add(CilOpCodes.Ldstr, Diagnostic($"Unmanaged memory store: {memory}"));
                instructions.Add(CilOpCodes.Call, writeLine);
                instructions.Add(CilOpCodes.Pop);
                break;

            default:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic($"Store into unknown operand: {operand}"));
                instructions.Add(CilOpCodes.Call, writeLine);
                instructions.Add(CilOpCodes.Pop);
                break;
        }
    }

    // (BDSP 2026-11-30) [p+0] through a native pointer is a read/write of the memory it points at, never of the local: emitting
    // the local itself (the stack-slot convention below) silently dropped the dereference - Pml.PokePara.Encoder.Encode copied and
    // overwrote the pointer instead of XORing the data. Until loads/stores through pointers are emitted (ldind/stind by width),
    // they stay unmanaged markers: the method is refused, not spliced wrong.
    private static bool NativePointer(LocalVariable local)
        => local.Type is PointerTypeAnalysisContext
           || local.Type?.FullName is "System.Void*" or "System.IntPtr" or "System.UIntPtr";

    // a class strictly above `type` in its base chain (not the type itself, never a value type or interface)
    private static bool StrictAncestor(TypeAnalysisContext? ancestor, TypeAnalysisContext type)
    {
        if (ancestor == null || type.IsValueType || type.IsInterface || ancestor.IsInterface) return false;
        var current = type.BaseType;
        for (var depth = 0; current != null && depth < 32; depth++, current = current.BaseType)
            if (Cpp2IL.Core.Analysis.TrivialConstructorRecovery.SameType(current, ancestor) || ReferenceEquals(current, ancestor)) return true;
        return false;
    }
}
