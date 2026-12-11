using System;
using System.Collections.Generic;
using System.Diagnostics.CodeAnalysis;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Logging;
using Cpp2IL.Core.Utils;
using LibCpp2IL;
using LibCpp2IL.Metadata;
using StableNameDotNet.Providers;

namespace Cpp2IL.Core.Model.Contexts;

/// <summary>
/// Represents one method within the application. Can be analyzed to attempt to reconstruct the function body.
/// </summary>
public class MethodAnalysisContext : HasGenericParameters, IMethodInfoProvider, ISIL.IOperand
{
    /// <summary>
    /// The underlying metadata for the method.
    ///
    /// Nullable iff this is a subclass.
    /// </summary>
    public readonly Il2CppMethodDefinition? Definition;

    /// <summary>
    /// The analysis context for the declaring type of this method.
    /// </summary>
    public readonly TypeAnalysisContext? DeclaringType;

    /// <summary>
    /// The address of this method as defined in the underlying metadata.
    /// </summary>
    public virtual ulong UnderlyingPointer => Definition?.MethodPointer ?? throw new("Subclasses of MethodAnalysisContext should override UnderlyingPointer");

    public ulong Rva => UnderlyingPointer == 0 ? 0 : AppContext.Binary.GetRva(UnderlyingPointer);

    /// <summary>
    /// The raw method body as machine code in the active instruction set.
    /// </summary>
    public BinarySlice RawBytes = BinarySlice.Empty;

    /// <summary>
    /// The first-stage-analyzed Instruction-Set-Independent Language Instructions.
    /// </summary>
    public List<Instruction>? ConvertedIsil;

    /// <summary>
    /// All ISIL local variables.
    /// </summary>
    public LocalVariableList Locals = [];

    /// <summary>
    /// Operands used as parameters.
    /// </summary>
    public List<ISIL.IOperand> ParameterOperands = [];

    /// <summary>
    /// The control flow graph for this method, if one is built.
    /// </summary>
    public ISILControlFlowGraph? ControlFlowGraph;

    /// <summary>
    /// Dominance info for the control flow graph.
    /// </summary>
    public DominatorInfo? DominatorInfo;

    public List<string> AnalysisWarnings = [];

    // (BDSP 2026-12-02) CPP2IL_MAX_METHOD_BYTES overrides (-1 = no cap): the game's ability / move function tables are filled in static
    // constructors of 86-105 KB (Handler.Tokusei / Handler.Waza .cctor), which the 30 KB cap left as "No native instructions".
    // With the analysis near-linear (gap-bigmethods) the default is 256 KB: it covers every game method of BDSP (the largest,
    // BTL_STRID_SET .cctor, is 191 KB: ~6-12 s alone, ~100 MB live) and leaves out only Pml.DebugViewTable .cctor (540 KB, a debug
    // UI table: ~40-50 s on one thread, ~300 MB live), which would be the long pole of a PC run and half of a phone's. The
    // attribute generator keeps its own 30 KB cap (on BDSP it is a 23 MB span, not a method).
    public static int MaxAttributeGeneratorSizeBytes = int.TryParse(System.Environment.GetEnvironmentVariable("CPP2IL_MAX_ATTRIBUTE_GENERATOR_BYTES"), out var maxAg) ? maxAg : 30000;
    public static int MaxMethodSizeBytes = int.TryParse(System.Environment.GetEnvironmentVariable("CPP2IL_MAX_METHOD_BYTES"), out var max) ? max : 262144;

    public List<ParameterAnalysisContext> Parameters = [];

    public List<LocalVariable> ParameterLocals = [];
    // (BDSP 2026-11-30) native try regions recovered from the LSDA (null: none, or the method has no landing pads)
    public List<Cpp2IL.Core.Analysis.NativeTryRegions.Region>? NativeTryRegions;
    // (gap-calls r11) call sites (native address) whose target is known only from an earlier attempt's late resolution (a virtual
    // call, a shared generic address): the by-value copy assembly before SSA takes them as direct calls of that method
    public Dictionary<ulong, MethodAnalysisContext>? ByValueCallHints;
    // (gap-typetail r5) class elements the pointer inductions typed after the type fixpoint (InductionArrayAccessRecovery)
    public HashSet<Cpp2IL.Core.ISIL.LocalVariable>? LateTypedElements;

    /// <summary>
    /// Does this method return void?
    /// </summary>
    public bool IsVoid => ReturnType == AppContext.SystemTypes.SystemVoidType;

    public bool IsStatic => (Attributes & MethodAttributes.Static) != 0;

    public bool IsVirtual => (Attributes & MethodAttributes.Virtual) != 0;

    public bool IsAbstract => (Attributes & MethodAttributes.Abstract) != 0;

    public bool IsNewSlot => (Attributes & MethodAttributes.NewSlot) != 0;

    public bool IsFinal => (Attributes & MethodAttributes.Final) != 0;

    protected override int CustomAttributeIndex => Definition?.customAttributeIndex ?? throw new("Subclasses of MethodAnalysisContext should override CustomAttributeIndex if they have custom attributes");

    public override AssemblyAnalysisContext CustomAttributeAssembly => DeclaringType?.DeclaringAssembly ?? throw new("Subclasses of MethodAnalysisContext should override CustomAttributeAssembly if they have custom attributes");

    public override string DefaultName => Definition?.Name ?? throw new("Subclasses of MethodAnalysisContext should override DefaultName");

    public string FullName => DeclaringType == null ? Name : $"{DeclaringType.FullName}::{Name}";

    public string FullNameWithSignature => $"{ReturnType.FullName} {FullName}({string.Join(", ", Parameters.Select(p => p.HumanReadableSignature))})";

    public virtual MethodAttributes DefaultAttributes => Definition?.Attributes ?? throw new($"Subclasses of MethodAnalysisContext should override {nameof(DefaultAttributes)}");

    public virtual MethodAttributes? OverrideAttributes { get; set; }

    public MethodAttributes Attributes
    {
        get => OverrideAttributes ?? DefaultAttributes;
        set => OverrideAttributes = value;
    }

    public virtual MethodImplAttributes DefaultImplAttributes => Definition?.MethodImplAttributes ?? throw new($"Subclasses of MethodAnalysisContext should override {nameof(DefaultImplAttributes)}");

    public virtual MethodImplAttributes? OverrideImplAttributes { get; set; }

    public MethodImplAttributes ImplAttributes
    {
        get => OverrideImplAttributes ?? DefaultImplAttributes;
        set => OverrideImplAttributes = value;
    }

    public MethodAttributes Visibility
    {
        get
        {
            return Attributes & MethodAttributes.MemberAccessMask;
        }
        set
        {
            Attributes = (Attributes & ~MethodAttributes.MemberAccessMask) | (value & MethodAttributes.MemberAccessMask);
        }
    }

    private List<GenericParameterTypeAnalysisContext>? _genericParameters;
    public override List<GenericParameterTypeAnalysisContext> GenericParameters
    {
        get
        {
            // Lazy load the generic parameters
            _genericParameters ??= Definition?.GenericContainer?.GenericParameters.Select(p => new GenericParameterTypeAnalysisContext(p, this)).ToList() ?? [];
            return _genericParameters;
        }
    }

    private ushort Slot => Definition?.slot ?? ushort.MaxValue;

    public virtual TypeAnalysisContext DefaultReturnType => AppContext.ResolveIl2CppType(Definition?.RawReturnType) ?? throw new($"Subclasses of MethodAnalysisContext should override {nameof(DefaultReturnType)}");

    public TypeAnalysisContext? OverrideReturnType { get; set; }

    //TODO Support custom attributes on return types (v31 feature)
    public TypeAnalysisContext ReturnType
    {
        get => OverrideReturnType ?? DefaultReturnType;
        set => OverrideReturnType = value;
    }

    public MethodAnalysisContext? BaseMethod
    {
        get
        {
            if (Definition == null)
                return null;

            var vtable = DeclaringType?.Definition?.VTable;
            if (vtable == null)
                return null;

            for (var i = 0; i < vtable.Length; ++i)
            {
                var vtableEntry = vtable[i];
                if (vtableEntry is null or { Type: not MetadataUsageType.MethodDef } || vtableEntry.AsMethod() != Definition)
                    continue;

                if (IsInterfaceSlot(this, i))
                {
                    continue;
                }

                var baseType = DeclaringType?.DefaultBaseType;
                while (baseType is not null)
                {
                    if (TryGetMethodForSlot(baseType, i, out var method))
                    {
                        return method;
                    }
                    baseType = baseType.DefaultBaseType;
                }
            }
            return null;
        }
    }

    private List<MethodAnalysisContext>? _overrides;

    /// <summary>
    /// The set of interface methods which this method explicitly overrides.
    /// </summary>
    public List<MethodAnalysisContext> Overrides
    {
        get
        {
            // Lazy load the overrides
            return _overrides ??= GetOverrides().ToList();
        }
    }

    private IEnumerable<MethodAnalysisContext> GetOverrides()
    {
        if (Definition == null)
            return [];

        var declaringTypeDefinition = DeclaringType?.Definition;
        if (declaringTypeDefinition == null)
            return [];

        var vtable = declaringTypeDefinition.VTable;
        if (vtable == null)
            return [];

        return GetOverriddenMethods(declaringTypeDefinition, vtable);

        IEnumerable<MethodAnalysisContext> GetOverriddenMethods(Il2CppTypeDefinition declaringTypeDefinition, MetadataUsage?[] vtable)
        {
            for (var i = 0; i < vtable.Length; ++i)
            {
                var vtableEntry = vtable[i];
                if (vtableEntry is null or { Type: not MetadataUsageType.MethodDef })
                    continue;

                if (vtableEntry.AsMethod() != Definition)
                    continue;

                // Interface inheritance
                foreach (var interfaceOffset in declaringTypeDefinition.InterfaceOffsets)
                {
                    if (i >= interfaceOffset.offset)
                    {
                        var interfaceTypeContext = AppContext.ResolveIl2CppType(interfaceOffset.Type);
                        var slot = i - interfaceOffset.offset;
                        if (TryGetMethodForSlot(interfaceTypeContext, slot, out var method) && !IsInterfaceSlot(method, slot))
                        {
                            yield return method;
                        }
                    }
                }
            }
        }
    }

    private static bool IsInterfaceSlot(MethodAnalysisContext method, int slot)
    {
        var declaringTypeDefinition = method.DeclaringType?.Definition;
        if (declaringTypeDefinition == null)
            return false;

        foreach (var interfaceOffset in declaringTypeDefinition.InterfaceOffsets)
        {
            if (slot >= interfaceOffset.offset)
            {
                var interfaceTypeContext = method.AppContext.ResolveIl2CppType(interfaceOffset.Type);
                if (HasMethodForSlot(interfaceTypeContext, slot - interfaceOffset.offset))
                {
                    return true;
                }
            }
        }
        return false;
    }

    private static bool HasMethodForSlot(TypeAnalysisContext declaringType, int slot)
    {
        if (declaringType is GenericInstanceTypeAnalysisContext genericInstanceType)
        {
            return genericInstanceType.GenericType.Methods.Any(m => m.Slot == slot);
        }
        else
        {
            return declaringType.Methods.Any(m => m.Slot == slot);
        }
    }

    private static bool TryGetMethodForSlot(TypeAnalysisContext declaringType, int slot, [NotNullWhen(true)] out MethodAnalysisContext? method)
    {
        if (declaringType is GenericInstanceTypeAnalysisContext genericInstanceType)
        {
            var genericMethod = genericInstanceType.GenericType.Methods.FirstOrDefault(m => m.Slot == slot);
            if (genericMethod is not null)
            {
                method = new ConcreteGenericMethodAnalysisContext(genericMethod, genericInstanceType.GenericArguments, []);
                return true;
            }
        }
        else
        {
            var baseMethod = declaringType.Methods.FirstOrDefault(m => m.Slot == slot);
            if (baseMethod is not null)
            {
                method = baseMethod;
                return true;
            }
        }

        method = null;
        return false;
    }

    public MethodAnalysisContext(Il2CppMethodDefinition? definition, TypeAnalysisContext parent) : base(definition?.token ?? 0, parent.AppContext)
    {
        DeclaringType = parent;
        Definition = definition;

        if (Definition != null)
        {
            var t0 = Utils.StageClock.Allocated();
            InitCustomAttributeData();
            Utils.StageClock.Count("method attributes", t0); t0 = Utils.StageClock.Allocated();

            var parameterData = Definition.InternalParameterData!;
            Utils.StageClock.Count("method parameter data", t0);
            for (var i = 0; i < Definition.InternalParameterData!.Length; i++)
            {
                var parameterDefinition = Definition.InternalParameterData![i];
                Parameters.Add(new(parameterDefinition, i, this));
            }
        }
    }

    public void EnsureRawBytes()
    {
        //Some abstract methods (on interfaces, no less) apparently have a body? Unity doesn't support default interface methods so idk what's going on here.
        //E.g. UnityEngine.Purchasing.AppleCore.dll: UnityEngine.Purchasing.INativeAppleStore::SetUnityPurchasingCallback on among us (itch.io build)
        if (UnderlyingPointer != 0 && !DefaultAttributes.HasFlag(MethodAttributes.Abstract))
        {
            RawBytes = AppContext.InstructionSet.GetRawBytesForMethod(this, this is AttributeGeneratorMethodAnalysisContext);

            if (RawBytes.Length == 0)
            {
                Logger.VerboseNewline("\t\t\tUnexpectedly got 0-byte method body for " + this + $". Pointer was 0x{UnderlyingPointer:X}", "MAC");
            }
        }
    }

    protected MethodAnalysisContext(ApplicationAnalysisContext context) : base(0, context)
    { }

    [MemberNotNull(nameof(ConvertedIsil))]
    public void Analyze()
    {
        void TraceAnalysis(string stage)
        {
            var requested = Environment.GetEnvironmentVariable("CPP2IL_TRACE_ANALYSIS_RVAS");
            if (requested == null || !requested.Split(',').Any(value => string.Equals(value.Trim(),
                    UnderlyingPointer.ToString("X"), StringComparison.OrdinalIgnoreCase))) return;
            Console.Error.WriteLine("ANALYSIS_STAGE " + stage + " " + FullName);
            var traceSizes = Environment.GetEnvironmentVariable("CPP2IL_TRACE_SIZES") == "1";
            foreach (var block in ControlFlowGraph!.Blocks)
            {
                Console.Error.WriteLine("BLOCK " + block.ID + " PREDECESSORS "
                    + string.Join(",", block.Predecessors.Select(b => b.ID)));
                foreach (var instruction in block.Instructions) Console.Error.WriteLine((instruction.NativeAddress != 0 ? instruction.NativeAddress.ToString("X") + " " : "") + instruction
                    // (gap-verify r3) CPP2IL_TRACE_SIZES=1: the native read / write / zero widths beside each instruction
                    + (traceSizes && (instruction.NativeReadSize | instruction.NativeWriteSize | instruction.NativeZeroSize) != 0
                        ? $"  [r{instruction.NativeReadSize} w{instruction.NativeWriteSize} z{instruction.NativeZeroSize}]" : ""));
            }
        }
        // (BDSP 2026-12-02) the attribute generator keeps the 30 KB cap whatever CPP2IL_MAX_METHOD_BYTES says: on BDSP it is a
        // 23 MB span, not a method (uncapped, it alone held a run for >10 min at 12 GB)
        var cap = this is AttributeGeneratorMethodAnalysisContext ? MaxAttributeGeneratorSizeBytes : MaxMethodSizeBytes;
        if (cap != -1 && RawBytes.Length > cap)
        {
            Logger.WarnNewline($"Method {FullName} is too big ({RawBytes.Length} bytes), skipping analysis.");
            ConvertedIsil = [];
            return;
        }

        if (ConvertedIsil != null)
            return;

        if (UnderlyingPointer == 0)
        {
            ConvertedIsil = [];
            return;
        }

        var _prof = Cpp2IL.Core.Analysis.AnalysisProfiler.Start(this);
        ConvertedIsil = AppContext.InstructionSet.GetIsilFromMethod(this); _prof?.Mark();
        ParameterOperands = AppContext.InstructionSet.GetParameterOperandsFromMethod(this); _prof?.Mark();

        if (ConvertedIsil.Count == 0)
            return; //Nothing to do, empty function

        ControlFlowGraph = new ISILControlFlowGraph(ConvertedIsil); _prof?.Mark();
        TraceAnalysis("raw"); _prof?.Mark();
        Cpp2IL.Core.Analysis.NativeTryRegions.CheckEntryState(this); _prof?.Mark();

        // Indirect jumps/calls should probably be resolved here before stack analysis

        NativeStoreLeafExpansion.Run(this); _prof?.Mark();
        NativeFloatingLoadLeafExpansion.Run(this); _prof?.Mark();
        NativeIntegerLoadLeafExpansion.Run(this); _prof?.Mark();
        // (gap-memory r9) mov + movk = one constant, before the stack byte models look at the stores
        MoveKeepConstantFold.Run(this); _prof?.Mark();
        StackAnalyzer.Analyze(this); _prof?.Mark();
        // (gap-dispatch r3b) RGCTX MethodInfo calls of shared generic code as the direct calls of their shared bodies, before the
        // ABI passes below (a struct returned through X8, HFA and pair arguments) look for direct calls
        Cpp2IL.Core.Analysis.RgctxCallTargetRecovery.Run(this); _prof?.Mark();
        SelectedStackAddressMerge.Run(this); _prof?.Mark();
        HeapFieldStackCopy.Run(this); _prof?.Mark();
        InlineBoxedHfaRecovery.Run(this); _prof?.Mark();
        NativeNullableConstructorRecovery.PrepareStackReceivers(this); _prof?.Mark();
        NativeNullableAccessorRecovery.PrepareStackReceivers(this); _prof?.Mark();
        NativeScalarStoreRecovery.Run(this); _prof?.Mark();
        Arm64HfaRecovery.Run(this); _prof?.Mark();
        // (gap-battleui r4) a pair-returned struct spilled whole to the frame and read back by field: the call result's fields
        CallPairResultFieldForward.Run(this); _prof?.Mark();
        // (gap-battleui r4) a 9..16-byte non-HFA struct returned in X0:X1: both registers kept (resolved after typing)
        PairRegisterReturnRecovery.Prepare(this); _prof?.Mark();
        Arm64IntegerReturnCopyRecovery.Run(this); _prof?.Mark();
        HiddenStructReturnRecovery.Run(this); _prof?.Mark();
        WholeStackValueCopyRecovery.Run(this); _prof?.Mark();
        // (gap-e2e) memcpy/memset of large frame structs (from a hidden return buffer): whole moves, field slots as [slot + k]
        StackMemcpyAggregateRecovery.Run(this); _prof?.Mark();
        // (gap-e2e) a by-value struct argument copied slot by slot from frame copies of the local built in place: whole moves
        StackSlotCopyChainRecovery.Run(this); _prof?.Mark();
        ByRefReturnCopyRecovery.Run(this); _prof?.Mark();
        WholeStructInitializationRecovery.Run(this); _prof?.Mark();
        AddressedStackFieldStoreRecovery.Run(this); _prof?.Mark();
        BoxAddressRecovery.Run(this); _prof?.Mark();
        // (gap-calls r3) a returning tail shared by switch cases that each select a MethodInfo: one copy per case
        MetadataSelectTailDuplication.Run(this); _prof?.Mark();
        // (gap-verify r6) a store opening a merge block through a register each path set to a different field address: per path
        MetadataSelectTailDuplication.HoistSelectedAddressStores(this); _prof?.Mark();
        StackAddressStoreRecovery.Run(this); _prof?.Mark();
        // (gap-memory r9) loads of stack bytes written by stores of other widths / start offsets (struct built field-wise, copied
        // out in 8-byte pieces): constants or 4-byte halves, before SSA names the slots by start offset only
        MixedWidthStackLoadRecovery.Run(this); _prof?.Mark();
        TraceAnalysis("stack-recovered"); _prof?.Mark();

        // Dominator info must be computed after stack analysis, which removes unreachable/empty
        // blocks and would otherwise leave the dominator tree out of sync with the graph SSA sees.
        DominatorInfo = new DominatorInfo(ControlFlowGraph); _prof?.Mark();

        // Create locals
        SsaForm.Build(this); _prof?.Mark();
        LocalVariables.CreateAll(this); _prof?.Mark();
        Cpp2IL.Core.Analysis.NativeTryRegions.TypeCaughtLocals(this); _prof?.Mark();
        TraceAnalysis("ssa-locals"); _prof?.Mark();
        NativeWord32IdentityRecovery.Run(this); _prof?.Mark();

        // Fold the explicit per-comparison flag arithmetic back into single relational comparisons,
        // then eliminate the now-dead flag computations. Both run in SSA form, where each
        // flag/temporary has a single, version-stable definition.
        FlagConditionRecovery.Run(this); TraceAnalysis("flag-conditions"); _prof?.Mark();
        // (gap-typetail r8) a frame slot reused for structs of different types: one local per occupant, before typing
        Cpp2IL.Core.Analysis.FrameSlotOccupancy.SplitEarly(this); _prof?.Mark();
        DeadCodeEliminator.Run(this); _prof?.Mark();
        // (BDSP fork) a null-tested register's phi input on its zero edge is the constant 0 (before typing)
        NullEdgePhiConstant.Run(this); _prof?.Mark();

        // Resolve call targets, strings and getters, then run the combined type-propagation and
        // field-resolution fixpoint - all while still in SSA form, so every local is
        // single-assignment and a type, once known, is stable for that value.
        // (gap-eh round 6) accesses through a pre-index written-back interior pointer ([p - 8], p = b + 0x18) onto b
        InteriorPointerFold.Run(this); _prof?.Mark();
        MetadataResolver.ResolveAll(this); TraceAnalysis("metadata-resolved"); _prof?.Mark();

        // Resolve KeyFunctionAddress calls, then collect what removing the write barriers left dead.
        KeyFunctionRecovery.Run(this); _prof?.Mark();
        PInvokeStringMarshalRecovery.Run(this); TraceAnalysis("key-functions"); _prof?.Mark();
        DeadCodeEliminator.Run(this); _prof?.Mark();

        // Delete any il2cpp_codegen_initialize_runtime_metadata/il2cpp_codegen_initialize_method
        MetadataInitGuardRemover.Run(this); TraceAnalysis("init-guards"); _prof?.Mark();
        MetadataInitForkRecovery.Run(ControlFlowGraph!); TraceAnalysis("init-forks"); _prof?.Mark();

        // Delete inlined GC write barriers
        WriteBarrierRecovery.Run(this); _prof?.Mark();

        InjectedCheckRemover.Run(this); TraceAnalysis("injected-checks"); _prof?.Mark();

        ArrayRecovery.RecoverAllocationsOnly(this); _prof?.Mark();
        InterfaceInvokerThunkRecovery.Run(this); _prof?.Mark();
        AllocatedObjectArrayHelperRecovery.TrimKnownHelperPadding(this); _prof?.Mark();
        AllocatedObjectArrayHelperRecovery.Run(this); _prof?.Mark();
        ForwardNullCheckRecovery.Run(this); _prof?.Mark();
        if(RuntimeHelperArgumentPaddingRecovery.Run(this)>0)DeadCodeEliminator.Run(this); _prof?.Mark();
        // (gap-dispatch) the checks removed above (a null check's throw call falling through into the next lookup's code) took
        // their edges' phi inputs with them: a register holding one GOT pointer on every remaining path (the interface class
        // cell, reused by duplicated lookups) is now an exact pointer phi ResolveAll could not prove - resolve those loads again
        MetadataResolver.ResolveMetadataUsages(this); _prof?.Mark();
        // Preserve early dispatch binding before stale raw return registers
        // can acquire a managed type from a later use of the same native bank.
        var interfaceDispatchState=InterfaceDispatchRecovery.RunWithState(this); _prof?.Mark();
        LocalVariables.ResolveTypesAndFields(this); _prof?.Mark();

        // Interface cleanup also needs the managed receiver/vtable identities:
        // a previous virtual call's MethodInfo can survive into its merge phis.
        InterfaceDispatchRecovery.RunWithState(this,interfaceDispatchState); _prof?.Mark();
        Cpp2IL.Core.Analysis.StackAnalyzer.ReleaseOutgoingStores(ControlFlowGraph!); _prof?.Mark();
        LocalVariables.ResolveTypesAndFields(this); _prof?.Mark();
        // (gap-dispatch r3b) a constrained interface call made through a stack box: the struct's own method on the local
        if (Cpp2IL.Core.Analysis.StackBoxConstrainedCallRecovery.Run(this)) LocalVariables.ResolveTypesAndFields(this); _prof?.Mark();
        if (SingleDefinitionTypeRefinement.Run(this) > 0) LocalVariables.ResolveTypesAndFields(this); _prof?.Mark();
        // (gap-typetail-b) early part (the rest runs after SelectedFieldOffsetRecovery): arrays held in locals typed IList / Object
        if (TypeTailBRecovery.RunEarly(this) > 0) LocalVariables.ResolveTypesAndFields(this); _prof?.Mark();
        // (BDSP fork) a struct written through its address (enumerator.MoveNext(&e)) redefines the stack slots inside it; read
        // them as its fields NOW, in SSA, before constant folding replaces a slot read with the zero stored before the call
        // (foreach over a struct enumerator: Current read as null, the loop body folded away)
        if (StackFieldRecovery.Run(this)) LocalVariables.ResolveTypesAndFields(this); _prof?.Mark();
        // (gap-calls r11) a stack-passed struct parameter read lane by lane from its incoming slots
        if (StackParameterLaneRecovery.Run(this) > 0) LocalVariables.ResolveTypesAndFields(this); _prof?.Mark();
        // (gap-rejects r10) [p] with p = obj + k defined once (a pre-indexed store's write-back: str x0, [x20, #0xd8]!; ldr x21,
        // [x20]) as [obj + k] already here - only loads of objects whose class header is read - so the field it loads types the receiver of the virtual calls on it before the HFA
        // return lanes are recorded and copy propagation renames them (UIManager.Awake: three _blurBg.get_color() feeding
        // new Color(r, g, b, 0f) - resolved only after SsaSimplifier, their returned lanes were the stale entry V0/V2)
        if (SsaFieldAddressRecovery.Run(this, receiversOnly: true) > 0) LocalVariables.ResolveTypesAndFields(this); _prof?.Mark();
        TraceAnalysis("typed");
        UndefinedReadTrace.Run(this, "typed"); _prof?.Mark();
        // (gap-memory r21) a phi of static field addresses where one way passes the bare static storage (the field at offset 0)
        if (StaticStorageRefArgumentRecovery.RunPhis(this) > 0) LocalVariables.ResolveTypesAndFields(this); _prof?.Mark();
        // (gap-memory r21) a read through a phi of the same reference field's addresses in several objects: that field's type
        if (StaticStorageRefArgumentRecovery.TypeFieldAddressPhiLoads(this) > 0) LocalVariables.ResolveTypesAndFields(this); _prof?.Mark();
        // (gap-dispatch r5) flag conditions whose arithmetic IL cannot hold (mixed widths, references), folded now types are known
        FlagConditionRecovery.RunTyped(this); _prof?.Mark();
        // (gap-eh round 5) float argument lanes an earlier virtual call returned (Color/Vector3 HFA, float): its result lanes
        // and (before copy propagation renames them) the native reads of such lanes (mov v11.16b, v0.16b after blr get_color)
        // (gap-classmeta) ... also the lanes of direct calls the lifter shaped by signature (no raw remap recorded them)
        DirectCallFloatLanes.Record(this);
        if ((LateHfaReturnRecovery.RepairArgumentLanes(this) | LateHfaReturnRecovery.Run(this)) > 0) LocalVariables.ResolveTypesAndFields(this); _prof?.Mark();
        // (gap-calls r3) cmp wS / lsr xS, #32 on a small struct passed in one X register: reads of its fields
        PackedStructLaneRecovery.Run(this); _prof?.Mark();
        // (gap-verify r5) a packed struct read whole from frame slots its fields were written to separately (before DCE drops them)
        if (PackedStructArgumentRecovery.RunFrameReads(this) > 0) LocalVariables.ResolveTypesAndFields(this); _prof?.Mark();
        // (gap-calls r14) and/orr updating one field of such a struct in its register: tmp = s; tmp.f = v
        if (PackedStructFieldUpdateRecovery.Run(this) > 0) LocalVariables.ResolveTypesAndFields(this); _prof?.Mark();

        if (Arm64AtomicCompareExchangeRecovery.Run(this) > 0)
            LocalVariables.ResolveTypesAndFields(this); _prof?.Mark();

        // W0 is a scalar view of a metadata-proven small aggregate return;
        // do not let a whole managed struct reach a native-width comparison.
        if (Arm64AggregateReturnLowWordRecovery.Run(this) > 0)
            LocalVariables.ResolveTypesAndFields(this); _prof?.Mark();

        // Optional full-FDE masked accessor evidence is receiver-sensitive;
        // never register these equivalent functions as global address aliases.
        NativeMaskedAccessorRecovery.Run(this); _prof?.Mark();
        NativeIntegerAccessorRecovery.Run(this); _prof?.Mark();

        // Managed signatures now type input arguments and resolved call results.
        // Revisit only the hash-proven outlined helpers while definitions are
        // still SSA; the first pass must decline those initially untyped values.
        AllocatedObjectArrayHelperRecovery.Run(this); _prof?.Mark();
        ForwardNullCheckRecovery.Run(this); _prof?.Mark();

        // Boolean Not/copy wrappers cannot safely be followed until types are resolved.
        InjectedCheckRemover.Run(this); _prof?.Mark();

        // Needs the MethodInfo* receivers typed, so runs after resolution unlike the class-init guards
        MetadataInitGuardRemover.RunRgctx(this); _prof?.Mark();

        MetadataInitGuardRemover.RewriteUnguardedInits(this); _prof?.Mark();

        // Needs type resolved for delegate locals
        DelegateInvokeRecovery.Run(this); _prof?.Mark();
        BooleanFlagSimplifier.Run(this); _prof?.Mark();
        FloatingConditionRecovery.Run(this); _prof?.Mark();
        FloatingConditionRecovery.RunValues(this); _prof?.Mark();
        DeadCodeEliminator.Run(this); _prof?.Mark();

        // Copy/constant propagation belongs in SSA, where one definition dominates all uses and phis
        // make joins explicit, so forwarding a value is an unconditional global substitution.
        // (gap-classmeta) twice at most: a class-handle phi's static storage read, then the static field read through the new phi
        for (var round = 0; round < 2 && PhiMemoryLoadRecovery.Run(this, staticOnly: round > 0) > 0; round++)
        {
            // The per-edge reads did not exist during ResolveAll. Resolve exact
            // original metadata globals before their pointer phis are removed.
            MetadataResolver.ResolveMetadataUsages(this); _prof?.Mark();
            LocalVariables.ResolveTypesAndFields(this); _prof?.Mark();
        }
        // (gap-e2e) what PhiMemoryLoadRecovery could not move onto the edges (an arm ending in a branch): a load through a phi of
        // GOT slots of different string literals / classes is the phi of their values
        if (GotSelectValueRecovery.Run(this) > 0)
        {
            LocalVariables.ResolveTypesAndFields(this); _prof?.Mark();
        }
        TypedStructZeroRecovery.Run(this); _prof?.Mark();
        SsaSimplifier.Run(this); _prof?.Mark();

        BitCastConstantRecovery.Run(this); _prof?.Mark();
        // (gap-calls r3) fmov s, w / fmov d, x of a computed integer: BitConverter reinterpretation, not a conversion
        if (BitCastValueRecovery.Run(this) > 0) LocalVariables.ResolveTypesAndFields(this); _prof?.Mark();
        var classInitFolded = ClassInitFlagConstants.Run(this) > 0;
        if (classInitFolded) SsaSimplifier.Run(this); _prof?.Mark();
        // Folding a constant exposes more to propagate
        for (var i = 0; i < 8 && ConstantFolder.Run(this); i++)
            SsaSimplifier.Run(this); _prof?.Mark();
        // (gap-battlelogic) a class-init check shared by several classes' paths (clang merged `if (!C.cctor_finished) init(C)` of
        // BTL_STRID_STD and BTL_STRID_SET into one block: BattleStr.getTextDataModel's C.LABEL[strID]) folds to constant branches
        // only here, after the class-handle phi's static storage read had no clean phi to move onto the edges: drop the folded
        // edges (phi operands with them) and give PhiMemoryLoadRecovery the now two-way class phi again
        if (classInitFolded && ControlFlowGraph!.Instructions.Any(i => i is { OpCode: OpCode.ConditionalJump, Operands: [_, Immediate] })
            && Cpp2IL.Core.Analysis.PhiMemoryLoadRecovery.HasClassStoragePhi(this))
        {
            ConstantBranchFolder.Run(this, prune: true);
            SsaSimplifier.Run(this); _prof?.Mark();
            // the class constants propagated into the phi go back into locals on the edges (PhiMemoryLoadRecovery reads phi inputs
            // as locals defined once by `Move l, typeof(C)`) - only for a phi read as [phi + 0xB8], the static storage
            Cpp2IL.Core.Analysis.PhiMemoryLoadRecovery.MaterializeClassPhiInputs(this);
            for (var round = 0; round < 2 && PhiMemoryLoadRecovery.Run(this, staticOnly: round > 0) > 0; round++)
            {
                MetadataResolver.ResolveMetadataUsages(this); _prof?.Mark();
                LocalVariables.ResolveTypesAndFields(this); _prof?.Mark();
            }
        }
        TraceAnalysis("class-init-folded");

        // A proven vector zero may become an immediate only after these copy
        // folds. Recheck the same native byte-coverage/metadata-layout proof.
        TypedStructZeroRecovery.Run(this); _prof?.Mark();
        // (gap-eh round 6) copy propagation can move a still-raw access onto a better typed base ([v101 (UIWindow) + 0x70] -> [v64
        // (RotomSelectWindow) + 0x70]): resolve it there (before this ran only when some later pass happened to re-type)
        if (MetadataResolver.ResolveFieldOffsets(this)) LocalVariables.ResolveTypesAndFields(this); _prof?.Mark();
        // (gap-battleui r4) the X0:X1 halves of a returned 9..16-byte struct taken apart into its leaves (or `Return X0` again)
        if (PairRegisterReturnRecovery.Resolve(this) > 0) LocalVariables.ResolveTypesAndFields(this); _prof?.Mark();
        // (gap-battleui) a read through a phi of field addresses whose objects meet in a parallel phi ([x9] with x9 = x22 + 0x18
        // on every way into a loop head): read through the object phi instead, for the resolver
        if (PhiAddressBaseRecovery.Run(this) > 0 && MetadataResolver.ResolveFieldOffsets(this)) LocalVariables.ResolveTypesAndFields(this); _prof?.Mark();

        if (SsaFieldAddressRecovery.Run(this) > 0)
            LocalVariables.ResolveTypesAndFields(this); _prof?.Mark();
        if (NativeScalarValueRecovery.Run(this) > 0)
            LocalVariables.ResolveTypesAndFields(this); _prof?.Mark();
        InternalCallGuardRemover.Run(this); _prof?.Mark();
        KeyFunctionRecovery.Run(this); _prof?.Mark();
        if (BoxedVirtualCallRecovery.Run(this) > 0) LocalVariables.ResolveTypesAndFields(this); _prof?.Mark();

        // Type/copy resolution can expose pure loop-carried cycles which have
        // no path to any observable use. Eliminate them while still in SSA.
        DeadCodeEliminator.Run(this); _prof?.Mark();

        // Dispatch resolution and SSA cleanup can make a previously live
        // native helper return/pointer-loading chain dead. Recheck the SAME
        // fingerprint and next-callvirt proof before destroying SSA identities.
        ForwardNullCheckRecovery.Run(this); _prof?.Mark();

        // (gap-rejects r10) the float argument lanes of virtual calls resolved since the typed stage (their raw slots remapped
        // late) are checked too: repaired from the last call's result, or refused when proven stale
        if ((LateHfaReturnRecovery.RepairArgumentLanes(this) | LateHfaReturnRecovery.Run(this)) > 0) LocalVariables.ResolveTypesAndFields(this); _prof?.Mark();
        // (gap-rejects r11) a null-tested reference register passed on the zero edge where an integer / bool is wanted: 0
        NullEdgePhiConstant.RunCallArguments(this); _prof?.Mark();
        if (PairBitsRecovery.Run(this) > 0) LocalVariables.ResolveTypesAndFields(this); _prof?.Mark();
        // (BDSP fork) narrower native copies still standing for whole structs: refused, not emitted as whole copies
        PartialWholeCopyRefusal.Run(this); _prof?.Mark();
        // (gap-classmeta r7) whole frame-slot aggregate arguments (pair halves, HFA lanes) read a local of the argument's type, else refused
        FrameSlotAggregateArgument.Check(this); _prof?.Mark();
        // (gap-verify r5) report only (CPP2IL_FLOAT_RETURN_REPORT=1): a call through a register returning float/double whose result
        // nothing reads - the V0 reads after it may name a value from before the call (LevelUp's tween)
        MetadataResolver.ReportUnusedFloatResults(this);
        SsaForm.Remove(this); _prof?.Mark();
        TraceAnalysis("ssa-removed"); _prof?.Mark();

        // Phi removal leaves a copy per merged version, most of which can share one local
        CopyCoalescer.Run(this); _prof?.Mark();
        TraceAnalysis("copies-coalesced"); _prof?.Mark();
        // (gap-memory r17) fixed (char* p = s) first here too: the narrow field passes below would read p's chars as String fields
        FixedStringPointerRecovery.Run(this); _prof?.Mark();
        // (BDSP fork, fix pass) a load/store narrower than the integer field it starts at - before the simplifier folds the load
        // into its user (get_camp_friendship: Return this._bitsC) and the width is gone; again late for fields resolved after this
        NarrowFieldLoadRecovery.Run(this); _prof?.Mark();

        // Now out of SSA: clean up the per-edge copies that phi removal introduced (a local can have
        // several definitions merging at a join here, so this pass propagates conservatively), then
        // drop dead locals.
        Simplifier.Simplify(this); _prof?.Mark();

        // (BDSP) Unity 2019.4 class-init guards (has_cctor +0x12F bit 1, cctor_finished +0xE0, initialized +0x12E bit 0) whose two
        // sides each got a copy of the code after them - from the BDSP Cpp2IL fork, ClassInitGuardFolder
        ConstantBranchFolder.Run(this, prune: true);   // (BDSP) ClassInitFlagConstants leaves constant branches the guard folders must not see
        ClassInitGuardFolder.Run(this); _prof?.Mark();
        // (gap-battlelogic r2) class-init flag loads the guard folder left (a has_cctor test carried as a boolean around a loop)
        ClassInitFlagConstants.Run(this, relaxed: true); _prof?.Mark();
        TraceAnalysis("post-ssa-simplified"); _prof?.Mark();
        MethodInitFlagRecovery.Run(this); _prof?.Mark();
        // (gap-e2e) a flag test kept as a value that only the constant reaches now: its branch folded
        if (ConstantConditionLocalFold.Run(this) > 0) DeadCodeEliminator.Run(this); _prof?.Mark();
        LateMetadataAllocationRecovery.Run(this); _prof?.Mark();

        // Fix float literals
        ReadOnlyScalarRecovery.Run(this); _prof?.Mark();
        // Split the complete native write before converting its low lane into
        // a floating literal. Otherwise a float-first packed store loses the
        // upper fields and no longer matches the bit-preserving splitter.
        // (gap-dispatch r11) a stored local defined once as <immediate> +/- <immediate> is that constant at the store
        StoredConstantSumFold.Run(this); _prof?.Mark();
        PackedScalarConstantStoreRecovery.Run(this); _prof?.Mark();
        FloatLiteralRecovery.Run(this); _prof?.Mark();
        PackedConstantFieldStoreRecovery.Run(this); _prof?.Mark();

        // (gap-memory r22) a load through a typed pointer folded into its store: split again, one memory side each for the array passes
        PointerAccessRecovery.SplitPointerSourceCopies(this); _prof?.Mark();
        // (gap-battleui r2) an array local typed after an interface it is passed as (ICollection<T>): T[] for the array passes
        var arraysRetyped = ArrayDefinitionRetype.Run(this) > 0; _prof?.Mark();
        // Runs late so the array type and length reach the allocation call as operands after copy propagation has inlined them
        ArrayRecovery.Run(this); _prof?.Mark();
        if (arraysRetyped)
        {
            MetadataResolver.ResolveFieldOffsets(this);
            LocalVariables.ResolveTypesAndFields(this); _prof?.Mark();
        }
        // (BDSP fork) `ref T` values that are a struct array's element address: &array[i]
        ArrayElementAddressValueRecovery.Run(this); _prof?.Mark();
        // (gap-memory r23) a block two arms share whose access goes through an address each arm computed its own way (and no merge
        // above took it): one copy per arm, for the induction / split-access passes below
        JoinedAddressBlockSplit.Run(this); _prof?.Mark();
        // (gap-memory r20) elements and bounds lengths of multi-dimensional arrays: A.Get(i, j) / A.Set(i, j, v) / A.GetLength(k)
        MultiDimArrayAccessRecovery.Run(this); _prof?.Mark();

        LocalVariables.TypeAddressedLocals(this); _prof?.Mark();
        LocalVariables.TypeStringLiteralLocals(this); _prof?.Mark();

        NativeWord32LoopRecovery.Run(this); _prof?.Mark();

        NativeAggregateReturnRecovery.Run(this); _prof?.Mark();
        NativeLocalZeroInitializationRecovery.Run(this); _prof?.Mark();
        NativeByRefAggregateCopyRecovery.Run(this); _prof?.Mark();

        // Copy/stack recovery can expose &DateTime (or another exact value
        // receiver) only now. Keep the identical FDE/type/accessor proof.
        NativeMaskedAccessorRecovery.Run(this); _prof?.Mark();
        NativeIntegerAccessorRecovery.Run(this); _prof?.Mark();

        ConstantBranchFolder.Run(this); _prof?.Mark();

        // Near-last, as it depends on the final block layout
        EqualityBranchInverter.Run(this); _prof?.Mark();

        // Every call that was going to resolve now has. Any argument registers it ended up
        // not using are just keeping their definitions alive, so drop them.
        CallArgumentTrimmer.Run(this); _prof?.Mark();
        NativeMemoryBarrierRecovery.Run(this); _prof?.Mark();
        VirtualDelegateRecovery.Run(this); _prof?.Mark();
        HiddenBufferConstructorReturnRecovery.Run(this); _prof?.Mark();
        // Native receivers still contain pointer copies during the early type
        // fixpoint. Copy propagation exposes &stack storage only later; recover
        // its independently named scalar reads before they become default IL
        // locals and before inlined constructor matching consumes those reads.
        // (gap-typetail) a frame slot reused for structs of different types is split into its webs here too, before the late
        // stack-field reads and the induction rewrite: a Vector2 built in a slot that held a Vector3 (ProceduralPlane) is then
        // one Vector2 local whose constructor writes the y slot read later, and a pointer-loop store copies from it
        StructReturnSlotSplit.Run(this); _prof?.Mark();
        // (gap-typetail r5b) slots used as pointers that became reference leaves: their arrays' Length / element reads
        if (StackFieldRecovery.Run(this, out var slotPointerLeaves) && slotPointerLeaves > 0) ArrayRecovery.RecoverSplitAccesses(this);
        _prof?.Mark();
        StackFieldZeroRecovery.Run(this); _prof?.Mark();
        PartialStructSlotRecovery.Run(this); _prof?.Mark();
        // (gap-memory r15) struct slots used as pointers: their first reference leaf (TV_DATA.UseRecord.int_data)
        if (PartialStructSlotRecovery.RunPointerLeaves(this) > 0) ArrayRecovery.RecoverSplitAccesses(this);
        _prof?.Mark();
        NativeIndirectValueArgumentRecovery.Run(this); _prof?.Mark();
        DeadCodeEliminator.Run(this); _prof?.Mark();

        // Native argument padding and unused flags must be gone before proving
        // that the cast lookup/exception path has no escaping definitions.
        LateClassInitRecovery.Run(this); _prof?.Mark();
        EquivalentEdgeCopyRecovery.Run(this); _prof?.Mark();
        InlineClassCastRecovery.Run(this); _prof?.Mark();
        RuntimeCheckedCastRecovery.Run(this); _prof?.Mark();
        NullBypassRuntimeCastRecovery.Run(this); _prof?.Mark();
          DominatedRuntimeCastRecovery.Run(this); _prof?.Mark();
        SealedClassCastRecovery.Run(this); _prof?.Mark();
        // (gap-eh round 8) depth tests of one `x as T` on several ways into a shared hierarchy-slot block: one depth block
        SharedDepthTestMerge.Run(this); _prof?.Mark();
        // (gap-battleui r4) the same class test of the same object twice in a row (two inlined casting getters): the second goes
        RepeatedClassTestFold.Run(this); _prof?.Mark();
        SelectClassTestRecovery.Run(this); _prof?.Mark();
        InlineClassTestRecovery.Run(this); _prof?.Mark();
        UncheckedDepthClassTestRecovery.Run(this); _prof?.Mark();
        SharedClassTestRecovery.Run(this); _prof?.Mark();
        // (BDSP gap-classmeta) unbox of a value type with IL2CPP's inlined element_class test
        InlineUnboxCheckRecovery.Run(this); _prof?.Mark();
        // (gap-memory r23 / gap-battleui r4) the class tests still standing: loads clang scheduled inside their blocks move after the
        // test, and the select / inline test recoveries look again (tests already recovered are never touched)
        if (ClassTestKernelSinking.Run(this) > 0)
        {
            SelectClassTestRecovery.Run(this); _prof?.Mark();
            InlineClassTestRecovery.Run(this); _prof?.Mark();
        }
        // (gap-battleui r4) a null bypass's dead copy into a class test's result; the result then has the tested type
        OverwrittenCopyRetype.Run(this); _prof?.Mark();
        TraceAnalysis("class-tests"); _prof?.Mark();
        NullEdgeValueRecovery.Run(this); _prof?.Mark();
        MetadataResolver.ResolveLateFieldVirtualCalls(this); _prof?.Mark();
        // (BDSP gap-classmeta) inlined virtual calls whose class read was typed before the receiver (array elements)
        LateReceiverVirtualCallRecovery.Run(this); _prof?.Mark();
        CovariantArrayStoreRecovery.Run(this); _prof?.Mark();
        AllocatedArrayElementClassRecovery.Run(this); _prof?.Mark();
        EmptyRuntimeGuardRecovery.Run(this); _prof?.Mark();
        ArrayRecovery.RecoverLateSplitLoads(this); _prof?.Mark();
        // (gap-misc r2) a struct copied through a frame buffer (memmove in, pieces out): whole n-byte moves for the induction pass
        FrameBufferPieceCopyRecovery.Run(this); _prof?.Mark();
        // (gap-verify r6) the same copy read through the buffer's address, destination pieces partly named as element fields
        FrameBufferPieceCopyRecovery.RunAddressed(this); _prof?.Mark();
        // (gap-memory r18) split array accesses again, over arrays the class-test passes typed only now: `(asset as T).Data` walked
        // as [arr + 0x20 + i*8] (DataManager.<>c.<Load>b__34_0; LateFieldLoadTyping runs inside InlineClassTestRecovery)
        // (the address arithmetic a rewritten access no longer reads goes too: Lotto's (i - 1) << 3 chain)
        if (ArrayRecovery.RecoverSplitAccesses(this)) DeadCodeEliminator.Run(this);
        _prof?.Mark();
        // (gap-boot r3) a struct-element array walked with a stepping element pointer beside the counter: &arr[i] at each use,
        // and a whole element written from a `ref` in raw pieces as *E = *R (Setup.player_balldeco)
        if (ElementPointerInductionRecovery.Run(this) > 0) DeadCodeEliminator.Run(this);
        _prof?.Mark();
        // (BDSP fork) a covariant store whose element address was an induction offset is an ArrayAccess only now
        if (InductionArrayAccessRecovery.Run(this) > 0)
        {
            CovariantArrayStoreRecovery.Run(this);
            // (gap-typetail r5) class elements loaded into locals typed only now: the fields read through them (a chain)
            InductionArrayAccessRecovery.ResolveThroughTypedElements(this);
            // (gap-memory r18) virtual calls on receivers those fields typed only now (_ranking[i]._pokemonIcon._imageMonsIcon.material = m)
            MetadataResolver.ResolveLateFieldVirtualCalls(this);
            LateReceiverVirtualCallRecovery.Run(this);
            // (gap-typetail) an array loaded from an induction element's field is typed only now: its Length / element reads
            ArrayRecovery.RecoverSplitAccesses(this);
            // (gap-memory r23) a small struct element loaded whole into a register, typed only now, then masked / shifted to one
            // field (ContestDataModel.CreateNPCBallInfo: `tst w12, #0xffff` of an AffixSealData element = its SealId)
            PackedStructLaneRecovery.Run(this);
        }
        // (gap-memory r22) class references the split array accesses typed only now (a struct element's reference field read
        // after the type fixpoint: EvDataManager.PlaySe's _se_datas[i].AudioInstance): the fields read through them
        InductionArrayAccessRecovery.ResolveThroughTypedElements(this);
        _prof?.Mark();
        // (gap-dispatch) constant-offset element / Length accesses of arrays typed after ArrayRecovery.Run (late field loads,
        // arrays read out of induction elements: pointer_element.tokusei[0..3])
        // (gap-memory r23) a local widened by a use to an interface its value implements (IEnumerable<T> holding a T[] / List<T>)
        // takes the value's type back where it is read raw: the reads resolve against it
        // (a field read through it types its own destination, whose field reads resolve next - as after NarrowAsResults)
        if (WidenedLocalNarrowing.Run(this) > 0)
            for (var level = 0; level < 3; level++)
            {
                MetadataResolver.ResolveFieldOffsets(this);
                LateFieldLoadTyping.Run(this);
            }
        // (gap-battleui r3) an array local only a late field resolution named (all its writes T[], the local still untyped): T[]
        if (ArrayDefinitionRetype.Run(this) > 0) LocalVariables.ResolveTypesAndFields(this); _prof?.Mark();
        ArrayRecovery.RecoverLateConstantAccesses(this); _prof?.Mark();
        // (gap-g1) references loaded from late-named elements / fields: the offsets read through them
        LateLoadedReferenceRoots.Run(this); _prof?.Mark();
        // (BDSP gap-classmeta) the element type checks whose success path the shape-based proof above does not follow
        ElementClassStoreCheckRecovery.Run(this); _prof?.Mark();
        TraceAnalysis("covariant-stores");
        AggregateMemoryReturnRecovery.Run(this); _prof?.Mark();
        SubFieldLoadRecovery.Run(this); _prof?.Mark();
        if (SsaFieldAddressRecovery.Run(this) > 0)
        {
            MetadataResolver.ResolveFieldOffsets(this); _prof?.Mark();
            DeadCodeEliminator.Run(this); _prof?.Mark();
        }
        // (BDSP gap-classmeta) static struct fields zeroed piecewise, static field addresses returned by ref
        StaticFieldStorageRecovery.Run(this); _prof?.Mark();
        // (gap-e2e) the storage pointer itself passed to a ref/out parameter: &the static field at offset 0
        StaticStorageRefArgumentRecovery.Run(this); _prof?.Mark();
        FieldAddressValueRecovery.Run(this); _prof?.Mark();
        // (gap-memory r22) a tail shared by class-test arms that reads a same-offset field each class declares itself: one copy per arm
        ClassTestTailDuplication.Run(this); _prof?.Mark();
        // (gap-classmeta) Mono's private Nullable<T> fields read inline: the public members (.NET has other field names)
        // (gap-classmeta r5) a struct field copied to another object's field in register-sized pieces: one field copy
        SplitFieldCopyRecovery.Run(this); _prof?.Mark();
        NullableFieldReadRecovery.Run(this); _prof?.Mark();
        // (gap-classmeta) another assembly's non-public field read inline: the public getter its native code proves (List`1._size -> Count)
        ForeignFieldReadRecovery.Run(this); _prof?.Mark();
        // (gap-classmeta) dead class-metadata loads a coalesced local kept alive (a resolved virtual call's MethodInfo)
        DeadClassMetadataReadRemoval.Run(this); _prof?.Mark();
        ZeroStructFieldRecovery.Run(this); _prof?.Mark();
        // (gap-dispatch r11) adds xN, xArr, #0x20 (fixed + null test in one): array + 0x20 and its Z test
        FlagSettingArrayDataAddress.Run(this); _prof?.Mark();
        FixedArrayPointerRecovery.Run(this); _prof?.Mark();
        // (gap-dispatch r11) fixed (char* p = s): p = s, + OffsetToStringData when not null -> pinned char*
        FixedStringPointerRecovery.Run(this); _prof?.Mark();
        MultiDimensionalArrayRecovery.Run(this); _prof?.Mark();
        RodataTableRecovery.Run(this); _prof?.Mark();
        StructElementReceiverRecovery.Run(this); _prof?.Mark();
        StructArrayFieldRecovery.Run(this); _prof?.Mark();
        CounterTypeRecovery.Run(this); _prof?.Mark();
        WholeStructStoreRecovery.Run(this); _prof?.Mark();
        BitCastConstantRecovery.Run(this); _prof?.Mark();
        SmallStructMaskRecovery.Run(this); _prof?.Mark();
        NativeScalarStorageRecovery.Run(this); _prof?.Mark();
        SharedEnumDefaultReturnRecovery.Run(this); _prof?.Mark();

        // Only now have class-init guards and unused native argument padding
        // disappeared. The complete-copy proof must see the final live graph;
        // it must never ignore unclassified instructions to force a match.
        if (GenericUnboxFieldCopyRecovery.Run(this))
            DeadCodeEliminator.Run(this); _prof?.Mark();
        if (GenericUnboxArrayCopyRecovery.Run(this))
            DeadCodeEliminator.Run(this); _prof?.Mark();

        // Late field/copy and exact call binding can expose the immediate
        // managed dereference only now. Recheck NULL proofs only; do not
        // generalize bounds predicates or erase arbitrary application guards.
        SharedGenericFieldGetterRecovery.Run(this); _prof?.Mark();
        SharedGenericFieldSetterRecovery.Run(this); _prof?.Mark();
        InjectedCheckRemover.RunNullOnly(this); _prof?.Mark();
        NativeArrayBoundsRecovery.Run(this); _prof?.Mark();
        PrimitiveByRefStorageRecovery.Run(this); _prof?.Mark();
        PackedPrimitiveFieldCopyRecovery.Run(this); _prof?.Mark();
        PackedScalarConstantStoreRecovery.Run(this); _prof?.Mark();
        NativePublicFieldAccessorRecovery.Run(this); _prof?.Mark();
        ValueGetterFieldRecovery.Run(this); _prof?.Mark();
        SingleDefinitionTypeRefinement.RunLate(this); _prof?.Mark();
        // (gap-memory r14) the selected field's value is a typed object now: offsets read through it (EggGenerator.DecideEggParam_*:
        // `(cond ? parents.father : parents.mother).m_accessor` stayed [v + 0x20]) resolve like any other
        if (SelectedFieldOffsetRecovery.Run(this) > 0) MetadataResolver.ResolveFieldOffsets(this);
        _prof?.Mark();
        // (gap-memory r14) struct pieces crossing padding copied into a field of the same struct type: leaf copies
        StructPieceFieldCopyRecovery.Run(this); _prof?.Mark();
        // (gap-typetail-b) ---- the gap-typetail-b passes (Analysis/TypeTailBRecovery.cs) all run from this one spot ----
        TypeTailBRecovery.Run(this); _prof?.Mark();
        // (BDSP fork) what is still a typed-pointer access becomes ldind/stind
        PointerAccessRecovery.Run(this); _prof?.Mark();
        // (BDSP fork, fix pass) narrow field accesses resolved since the first run
        NarrowFieldLoadRecovery.Run(this); _prof?.Mark();
        // (BDSP fork) zero-extending loads of signed small storage keep the unsigned value
        UnsignedSmallLoadRecovery.Run(this); _prof?.Mark();
        // (BDSP fork) a one-scalar-field struct as an integer operand is its field
        SingleFieldStructOperandRecovery.Run(this); _prof?.Mark();
        // (gap-rejects r9) a small struct in general registers passed where the callee reads its offset-0 field
        LowLaneStructArgumentRecovery.Run(this); _prof?.Mark();
        // (gap-rejects r9) one instantiation's direct call on a T-typed receiver: constrained. T callvirt on the interface method
        GenericReceiverConstrainedCallRecovery.Run(this); _prof?.Mark();
        // (gap-rejects r9) a struct local that holds a scalar on some paths and is only read as its offset-0 field
        ScalarStructLocalSplit.Run(this); _prof?.Mark();
        PackedStructArgumentRecovery.Run(this); _prof?.Mark();
        // (gap-verify) the same packing stored into a field of the struct's type with one store of its size
        PackedStructArgumentRecovery.RunStores(this); _prof?.Mark();
        // (gap-e2e) a one-field struct argument lifted as its field's value: a temp of the struct with the field set
        SingleFieldStructArgumentRecovery.Run(this); _prof?.Mark();
        // (BDSP fork) an inlined delegate constructor (stores of method / method_ptr / m_target) is the constructor call
        DelegateConstructionRecovery.Run(this); _prof?.Mark();
        // (gap-battleui r2) `cond ? obj._a : obj._b` read through a selected field offset ([obj + I], I one of two constants)
        if (FieldSelectLoadSplit.Run(this) > 0) LocalVariables.ResolveTypesAndFields(this); _prof?.Mark();
        TraceAnalysis("pre-struct-copy");
        // (gap-misc r2) whole-T memcpy copies and RGCTX calls taking T in a generic definition whose body is a value instantiation
        GenericValueCopyRecovery.Run(this); _prof?.Mark();
        NativeStructCopyRecovery.Run(this); _prof?.Mark();
        // (gap-e2e) memset over whole struct fields of an object; a register-pair struct stored into a field in pieces
        HeapFieldAggregateRecovery.Run(this); _prof?.Mark();
        PackedFieldConstantSplit.Run(this); _prof?.Mark();
        // (gap-typetail) the constant stores it could not split: padding, partial fields, struct array elements, struct pointers
        ConstantStoreLaneRecovery.Run(this); _prof?.Mark();
        NativeValuePropertyRecovery.Run(this); _prof?.Mark();
        NativeAggregateFieldAccessorRecovery.Run(this); _prof?.Mark();
        NativeSelectorCloneRecovery.Run(this); _prof?.Mark();
        // (gap-eh verify r3) the whole value read through a > 16-byte struct parameter's register (the caller's copy): the parameter
        IndirectStructParameterRead.Run(this); _prof?.Mark();
        // (gap-eh verify r3) a local holding unrelated values of different kinds (an int constant and later an object): one per web
        MixedValueLocalSplit.Run(this); _prof?.Mark();
        // (gap-eh verify r3) the first-8-bytes register piece of a struct copy whose rest is copied field by field: the whole copy
        StructPieceCopyTyping.Run(this); _prof?.Mark();
        // (gap-battlelogic r4) a small struct local set from one packed integer constant: default(T) + one store per non-zero leaf
        PackedConstantStructLocal.Run(this); _prof?.Mark();
        PackedConstantStructLocal.PointerFromInteger(this); _prof?.Mark();
        // (gap-battlelogic r4) a raw read inside an object's struct field covering several of its leaves: rebuilt from the fields
        PackedFieldStructRead.Run(this); _prof?.Mark();
        if (LateScalarTypeRecovery.Run(this) > 0)
            NativeArrayBoundsRecovery.Run(this); _prof?.Mark();
        IntegerGroupTypeRecovery.Run(this); _prof?.Mark();
        // (gap-dispatch) X-register logic chains typed 32-bit with a 64-bit operand are 64-bit
        IntegerGroupTypeRecovery.WidenWideLogic(this); _prof?.Mark();
        IntegerGroupTypeRecovery.WidenWideConstants(this); _prof?.Mark();
        // (gap-battlelogic r3) raw accesses through a typed pointer whose other side the local split / late typing typed only now
        // (Net.Client.GetReceivedCmdData: *ppDest = cmd.body through a void**, the stored register split off an object local)
        if (ControlFlowGraph!.Instructions.Any(i => i.Operands.Any(o => o is MemoryOperand { Base: LocalVariable { Type: PointerTypeAnalysisContext } }
                || o is MemoryOperand { Index: LocalVariable { Type: PointerTypeAnalysisContext } })))
            PointerAccessRecovery.Run(this); _prof?.Mark();
        // (gap-dispatch) element addresses whose index terms are typed only by the late scalar typing (&hits[i] with a 64-bit
        // counter, the receiver of RaycastHit.get_transform)
        ArrayElementAddressValueRecovery.Run(this); _prof?.Mark();
        // Field/property and literal recovery may establish floating operands
        // only after the early SSA proof. Reapply the identical four-outcome
        // proof, retaining unique writes, dominance and escape rejection even
        // though SSA has been removed. Discard only newly dead flag producers.
        var lateFloatingBranches = FloatingConditionRecovery.Run(this); _prof?.Mark();
        if (FloatingConditionRecovery.RunValues(this) > 0 || lateFloatingBranches > 0)
            DeadCodeEliminator.Run(this); _prof?.Mark();
        SignedConstantDivisionRecovery.Run(this); _prof?.Mark();
        FrameworkInternalStaticRecovery.Run(this); _prof?.Mark();
        StaleCallArgumentTrim.Run(this); _prof?.Mark();
        // (gap-classmeta r4) an argument the callee never reads, left unset by the native call site: its default
        if (DeadArgumentDefaulting.Run(this) > 0) DeadCodeEliminator.Run(this); _prof?.Mark();
        // (gap-eh r4) a phi input that is a callee-saved register's entry value (the caller's): the type's zero
        CalleeSavedEntryCopyDefaulting.Run(this); _prof?.Mark();
        // (BDSP fork) a frame slot that is the hidden return buffer of calls returning different structs: one local per web
        // (gap-calls r9) slots the split gave their own struct type: their narrower first-field reads again
        if (StructReturnSlotSplit.Run(this) > 0 && PartialStructSlotRecovery.Run(this) > 0) LateScalarTypeRecovery.Run(this);
        LateScalarTypeRecovery.FloatArithmetic(this); _prof?.Mark();
        ObjectFieldAddressRecovery.Run(this);
        ConstantAddressLocalPropagation.Run(this); _prof?.Mark();
        // (BDSP fork) arr[k] = s written in pieces (raw first bytes, s.f, the barriered reference field): one element store
        ArrayElementPiecewiseCopyRecovery.Run(this); _prof?.Mark();
        // (gap-e2e) a struct's kept bytes copied between two references in raw pieces (cutting fields, carrying padding): leaf copies
        RefPieceCopyRecovery.Run(this); _prof?.Mark();
        // (BDSP fork) a switch lowered to a .rodata lookup table, its index range proven: a local array of the entries
        ConstantTableLookupRecovery.Run(this); _prof?.Mark();
        // (gap-verify r3) a stale X0 the return no longer carries gets its own (call) type back there; values computed from it
        // (`b & 1` of op_Equality's bool, typed as the struct return until now) were left untyped - object locals compared with
        // ldnull (StartupSettings.get_preloadMethod): the late scalar typing again
        if (HiddenBufferReturnRecovery.Run(this) > 0) LateScalarTypeRecovery.Run(this);
        _prof?.Mark();
        // (BDSP fork) a local typed more derived than what it is assigned, then class-tested: retyped or refused
        UncheckedDowncastLocalRecovery.Run(this); _prof?.Mark();
        // (gap-eh verify) a read/write at a constant address in the null page: the folded null-object field access, which throws
        // (gap-eh verify r3) the faulting read it removes was often a second definition of a local (the null array's Length read
        // into the register Length also lives in): with one definition left, the late scalar typing can type it now
        if (NullPageAccessRecovery.Run(this) > 0)
        {
            DeadCodeEliminator.Run(this);
            LateScalarTypeRecovery.Run(this);
            IntegerGroupTypeRecovery.Run(this);
        }
        _prof?.Mark();
        // (gap-classmeta) List<T>._items element loads -> list[i]; Int32.m_value & co. through a ref / on the value: the storage itself
        ForeignFieldReadRecovery.RunLate(this); _prof?.Mark();
        // (gap-rejects r10) a local holding the address of one of several same-typed struct locals by path: ref T
        StructAddressLocalRecovery.Run(this); _prof?.Mark();
        // (gap-rejects r9) one zero store of a whole struct field the passes above left as an integer 0: the field set to default
        WholeZeroStructStoreRecovery.Run(this); _prof?.Mark();
        // (gap-memory r10) a struct local zeroed leaf by leaf (non-public engine/BCL fields): local = default(T)
        WholeZeroLeafStoreRecovery.Run(this); _prof?.Mark();
        // (gap-dispatch r11) a local that is an array on one path and array + (i << log2 size) on another, read as P[k]: P[row + k]
        MergedRowArrayIndex.Run(this); _prof?.Mark();
        // (gap-dispatch r11) an int field's bits copied into a float with no conversion: Int32BitsToSingle
        BitCastValueRecovery.IntegerFieldBitsToFloat(this); _prof?.Mark();
        // (gap-verify r6) a two-4-byte-field struct (Vector2) joined by a phi in one X register, taken apart with fmov / lsr #32: the
        // register is the struct, its halves the fields (EvDataManager.CanContact2)
        PackedFloatPairWebRecovery.Run(this); _prof?.Mark();
        // (gap-verify r7) an untyped slot only passed as T& and only zeroed otherwise (an `out float` the prologue clears): T
        ByRefOnlyLocalTyping.Run(this); _prof?.Mark();
        // (gap-dispatch r5) integers written into / read from a local of a one-integer-field struct: its field
        SingleFieldStructIntegerRecovery.Run(this); _prof?.Mark();
        // (gap-misc) an argument register the method never wrote, handed to a callee that ignores it: the type's zero
        UndefinedArgumentRecovery.Run(this); _prof?.Mark();
        // (gap-misc r2, F16) a narrow-typed register local that a register copy gives a full 32-bit value: Int32
        NarrowRegisterLocalWidening.Run(this); _prof?.Mark();
        // (gap-misc r2, F15) a W-result passed on to a 64-bit integer parameter arrives zero-extended: (ulong)(uint)
        WordResultZeroExtension.Run(this); _prof?.Mark();
        // (gap-memory r17) a raw store of a register packed from field-sized lanes (a frame struct copied out in one 8-byte piece):
        // the field stores (last: a lane's own type - a generic call's int result - settles only in the late typing passes)
        // (gap-memory r29) piece stores beside a whole struct copy, dropped BEFORE the packed-lane split turns them into lane stores: a
        // frame root rewritten to [root + k] by EscapedRootSlots keeps its copy-in pieces (IlcaNetSession.GameState_JoinProcessAll's
        // Result = PiaPlugin.ProgrammingErrorResult: [root + 8] = [static + 0x24] next to root = ProgrammingErrorResult)
        WholeCopyRedundantPieces.RunLocals(this); _prof?.Mark();
        PackedLaneFieldStoreRecovery.Run(this); _prof?.Mark();
        // (gap-verify r9) one wide load of neighbouring byte[] / short[] elements (bounds proven) into a struct of element-wide lanes:
        // a lane store per element
        WideArrayLaneRead.Run(this); _prof?.Mark();
        // (gap-verify r8) a pair argument rebuilt field by field from two register halves both read from one struct local of its
        // type, untouched until the call: that local, whole
        PairArgumentWholeLocal.Run(this); _prof?.Mark();
        // (gap-verify r8) a <= 8-byte struct where a narrower integer is wanted: the low bytes = its offset-0 field when exactly that wide
        HeadLaneScalarRead.Run(this); _prof?.Mark();
        // (gap-verify r9) a <= 8-byte struct returned as the integer register holding its packed fields: a temp unpacked from it
        PackedStructArgumentRecovery.RunReturns(this); _prof?.Mark();
        // (gap-verify r8) an untyped local holding one reference type or the null the compiler knew: that type
        // (gap-verify r9) a small packed struct read whole into a register, used whole and lane by lane (narrowings, shifts): the struct
        PackedStructRegisterTyping.Run(this); _prof?.Mark();
        LateReferenceWebTyping.Run(this); _prof?.Mark();
        // (gap-verify r8) once more: by-value struct arguments (> 16 bytes, passed through a copy's address) whose local got its type
        // only in the late passes
        NativeIndirectValueArgumentRecovery.Run(this); _prof?.Mark();
        // (gap-memory r18) piece stores next to a whole struct copy that write the same bytes of the same field (a switch over
        // struct fields returned through the hidden buffer: EmissionColorChanger.get_Item)
        WholeCopyRedundantPieces.Run(this); _prof?.Mark();
        // (gap-memory r21) padding bytes of a struct copied piecewise (read and stored raw, no field there): no copy at all
        // (gap-verify r5) [obj + k] through an address register whose object was typed only after SSA: obj's field
        if (LateFieldAddressFold.Run(this) > 0) LocalVariables.ResolveTypesAndFields(this); _prof?.Mark();
        // (gap-verify r10) a struct read whole through the address of its offset-0 leaf: that struct's value
        Cpp2IL.Core.Analysis.WholePrefixByRefRead.Run(this); _prof?.Mark();
        // (gap-verify r10) arrays typed only by the late passes above: their Length / element accesses as everywhere else
        ArrayRecovery.RecoverAccesses(this); _prof?.Mark();
        // (gap-verify r5) a frame slot boxed as different value types: a box of an integer computation stored just before it
        BoxedSlotSplit.Run(this); _prof?.Mark();
        PaddingCopyRemoval.Run(this); _prof?.Mark();
        // (gap-enginefields) the non-public engine/BCL fields left (inlined accessors IL2CPP stripped): the player's public accessor
        // whose IL is exactly that access (EngineFieldAccessors.tsv); runs last so no later pass makes another one
        EngineFieldAccessorRecovery.Run(this); _prof?.Mark();
        // (gap-battleui r4) copies of an allocation made before its constructor call (the IL's newobj fuses the two): the allocation
        PreConstructionCopyForwarding.Run(this); _prof?.Mark();
        // (gap-battleui r4) FP-register locals typed Int32 that only ever hold Singles
        FloatRegisterIntegerRetype.Run(this); _prof?.Mark();
        // (gap-g1) untyped locals that only carry a struct between struct locals / to a by-value argument: that struct, and the
        // by-value arguments they now type passed as values
        if (StructCopyChainTyping.Run(this) > 0) NativeIndirectValueArgumentRecovery.Run(this);
        _prof?.Mark();
        LocalVariables.RemoveUnused(this); _prof?.Mark();
        // (gap-classmeta r7) once more after every late typing pass: a 64-bit constant never lands in a 32-bit local
        IntegerGroupTypeRecovery.WidenWideConstants(this); _prof?.Mark();
        // (gap-battleui) an open generic body lifted from closed code whose parameter / return registers are not the open
        // signature's (and could not be adopted): refused, never a body reading the wrong registers
        if (AppContext.InstructionSet.CallingConventionResolver is Cpp2IL.Core.Utils.Arm64CallingConventionResolver arm64Abi
            && arm64Abi.OpenAbiMismatch(this) is { } abiMismatch
            && (ControlFlowGraph.EntryBlock.Successors.FirstOrDefault(b => b != ControlFlowGraph.ExitBlock && b.Instructions.Count > 0)
                ?? ControlFlowGraph.Blocks.FirstOrDefault(b => b != ControlFlowGraph.EntryBlock && b != ControlFlowGraph.ExitBlock && b.Instructions.Count > 0)) is { } firstBlock)
            firstBlock.Instructions.Insert(0, new Instruction(ControlFlowGraph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1,
                OpCode.NotImplemented, new StringLiteral("Open generic body lifted from closed code with other registers: " + abiMismatch)));
        TraceAnalysis("final");
        UndefinedReadTrace.Run(this, "final");
        _prof?.Finish();
    }

    public void AddWarning(string warning) => AnalysisWarnings.Add(warning);

    public void ReleaseAnalysisData()
    {
        ConvertedIsil = null;
        ControlFlowGraph = null;
        DominatorInfo = null;
    }

    /// <summary>(BDSP 2026-12-02) After the method's own body is generated: its locals, parameter operands and warnings are not
    /// read again (other methods use constructor templates extracted before the method stage), and over all methods they held
    /// ~420 MB of the live heap until the output was written.</summary>
    public void ReleaseGeneratedMethodData()
    {
        ReleaseAnalysisData();
        Locals = [];
        ParameterOperands = [];
        ParameterLocals = [];
        AnalysisWarnings = [];
        NativeTryRegions = null;
    }

    public ConcreteGenericMethodAnalysisContext MakeGenericInstanceMethod(params IEnumerable<TypeAnalysisContext> methodGenericParameters)
    {
        if (this is ConcreteGenericMethodAnalysisContext methodOnGenericInstanceType)
        {
            return new ConcreteGenericMethodAnalysisContext(methodOnGenericInstanceType.BaseMethodContext, methodOnGenericInstanceType.TypeGenericParameters, methodGenericParameters);
        }
        else
        {
            return new ConcreteGenericMethodAnalysisContext(this, [], methodGenericParameters);
        }
    }

    public ConcreteGenericMethodAnalysisContext MakeConcreteGenericMethod(IEnumerable<TypeAnalysisContext> typeGenericParameters, IEnumerable<TypeAnalysisContext> methodGenericParameters)
    {
        if (this is ConcreteGenericMethodAnalysisContext)
        {
            throw new InvalidOperationException($"Attempted to make a {nameof(ConcreteGenericMethodAnalysisContext)} concrete: {this}");
        }
        else
        {
            return new ConcreteGenericMethodAnalysisContext(this, typeGenericParameters, methodGenericParameters);
        }
    }

    public override string ToString() => $"Method: {FullName}";

    #region StableNameDot implementation

    ITypeInfoProvider IMethodInfoProvider.ReturnType =>
        Definition!.RawReturnType!.ThisOrElementIsGenericParam()
            ? new GenericParameterTypeInfoProviderWrapper(Definition.RawReturnType!.GetGenericParamName())
            : TypeAnalysisContext.GetSndnProviderForType(AppContext, Definition!.RawReturnType);

    IEnumerable<IParameterInfoProvider> IMethodInfoProvider.ParameterInfoProviders => Parameters;

    string IMethodInfoProvider.MethodName => Name;

    MethodAttributes IMethodInfoProvider.MethodAttributes => Attributes;

    MethodSemantics IMethodInfoProvider.MethodSemantics
    {
        get
        {
            if (DeclaringType != null)
            {
                //This one is a bit trickier, as il2cpp doesn't use semantics.
                foreach (var prop in DeclaringType.Properties)
                {
                    if (prop.Getter == this)
                        return MethodSemantics.Getter;
                    if (prop.Setter == this)
                        return MethodSemantics.Setter;
                }

                foreach (var evt in DeclaringType.Events)
                {
                    if (evt.Adder == this)
                        return MethodSemantics.AddOn;
                    if (evt.Remover == this)
                        return MethodSemantics.RemoveOn;
                    if (evt.Invoker == this)
                        return MethodSemantics.Fire;
                }
            }

            return 0;
        }
    }

    #endregion
}
