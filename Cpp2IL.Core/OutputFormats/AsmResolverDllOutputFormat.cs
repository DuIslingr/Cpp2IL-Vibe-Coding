// #define VERBOSE_LOGGING

using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Threading.Tasks;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Builder;
using AsmResolver.PE.Builder;
using AsmResolver.PE.DotNet.Metadata.Tables;
using AssetRipper.CIL;
using Cpp2IL.Core.Api;
using Cpp2IL.Core.Logging;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;
using LibCpp2IL.Metadata;

namespace Cpp2IL.Core.OutputFormats;

public abstract class AsmResolverDllOutputFormat : Cpp2IlOutputFormat
{
    private AssemblyDefinition? MostRecentCorLib { get; set; }
    protected int TotalMethodCount;
    protected int SuccessfulMethodCount;

    private readonly ConcurrentDictionary<ModuleDefinition, object> _stubLocks = new();
    private ConcurrentQueue<Exception>? _bigFailures;

    //TODO revert this once AsmResolver.CIL stops calling AsmResolver's Importer
    protected void FillMethodBodyWithStub(MethodDefinition methodDefinition)
    {
        if (methodDefinition.DeclaringModule is not { } module)
        {
            methodDefinition.ReplaceMethodBodyWithMinimalImplementation();
            return;
        }

        var gate = _stubLocks.GetOrAdd(module, _ => new object());
        LibCpp2IL.LockProfiler.Enter(gate, "StubBody(module)");
        try { methodDefinition.ReplaceMethodBodyWithMinimalImplementation(); }
        finally { System.Threading.Monitor.Exit(gate); }
    }

    // (BDSP fork) the #GUID heap's first entry is the module's Mvid (the Module table's only row points at index 1)
    internal static void DeterministicMvid(string path)
    {
        var bytes = File.ReadAllBytes(path);
        // the COFF TimeDateStamp: AsmResolver's default image time is the Unix epoch on CoreCLR (0) but default(DateTime) on
        // Mono (Android), which wraps to 0x886E0900 - always 0, as the PC output already has
        if (bytes.Length > 0x40 && BitConverter.ToInt32(bytes, 0x3C) is var pe and > 0 && pe + 12 <= bytes.Length
            && bytes[pe] == (byte)'P' && bytes[pe + 1] == (byte)'E')
            Array.Clear(bytes, pe + 8, 4);
        var root = bytes.AsSpan().IndexOf("BSJB"u8);
        if (root < 0) return;
        var versionLength = BitConverter.ToInt32(bytes, root + 12);
        var o = root + 16 + versionLength + 2;
        int streams = BitConverter.ToUInt16(bytes, o); o += 2;
        for (var n = 0; n < streams; n++)
        {
            var offset = BitConverter.ToInt32(bytes, o); var size = BitConverter.ToInt32(bytes, o + 4); o += 8;
            var end = Array.IndexOf(bytes, (byte)0, o);
            var streamName = System.Text.Encoding.ASCII.GetString(bytes, o, end - o);
            o = (end + 4) & ~3;
            if (streamName != "#GUID" || size < 16) continue;
            var at = root + offset;
            Array.Clear(bytes, at, 16);
            var hash = Cpp2IL.Core.Utils.ManagedSha256.HashData(bytes);
            hash[7] = (byte)((hash[7] & 0x0F) | 0x40); hash[8] = (byte)((hash[8] & 0x3F) | 0x80); // a valid version-4 layout
            Array.Copy(hash, 0, bytes, at, 16);
            File.WriteAllBytes(path, bytes);
            return;
        }
    }

    public sealed override void DoOutput(ApplicationAnalysisContext context, string outputRoot)
    {
        try { WriteOutput(context, outputRoot); }
        finally { ReleaseRunState(); }
    }

    // (gen-mem 2026-12-12) per-method thread statics the passes set and clear themselves, cleared once more after every method of
    // the method stage: an exception can skip a pass's own reset, and a pool thread outlives the run (with these, the model)
    private static void ResetThreadState()
    {
        Analysis.AnalysisProfiler.ResetThread();
        Analysis.DeadCodeEliminator.ResetThread();
        Utils.ClosedGenericArgumentSize.Current = null;
    }

    // (gen-mem 2026-12-12) the format is a registry singleton: the corlib stub (its RuntimeContext reaches every generated
    // assembly) and the per-module stub locks kept the whole output, and through it the model, alive after the run
    private void ReleaseRunState()
    {
        MostRecentCorLib = null;
        _stubLocks.Clear();
        _bigFailures = null;
    }

    private void WriteOutput(ApplicationAnalysisContext context, string outputRoot)
    {
        var ret = BuildAssemblies(context);

        var start = DateTime.Now;
        Logger.Verbose("Generating PE images...", "DllOutput");

        if (!Directory.Exists(outputRoot))
            Directory.CreateDirectory(outputRoot);

        // (BDSP fork) CPP2IL_ADDRESS_MAP=<file>: every generated method's AsmResolver full name and native address (RVA), for the
        // native cross-check (work/native_check/callflow). A side file: the DLLs are unchanged.
        if (Environment.GetEnvironmentVariable("CPP2IL_ADDRESS_MAP") is { Length: > 0 } mapPath)
        {
            using var map = new StreamWriter(mapPath);
            foreach (var assembly in context.Assemblies)
            foreach (var type in assembly.Types)
            foreach (var method in type.Methods)
            {
                if (method.GetExtraData<MethodDefinition>("AsmResolverMethod") is not { } def) continue;
                ulong pointer;
                try { pointer = method.UnderlyingPointer; } catch (Exception) { continue; }
                if (pointer == 0) continue;
                map.WriteLine($"{def.FullName}\t{method.Rva:X}\t{assembly.CleanAssemblyName}");
            }
            // concrete generic instances (GetInput<Playable> has its own code): the base method's name, the instance's address
            foreach (var generic in context.ConcreteGenericMethodsByRef.Values)
            {
                if (generic.BaseMethodContext.GetExtraData<MethodDefinition>("AsmResolverMethod") is not { } def) continue;
                ulong pointer;
                try { pointer = generic.UnderlyingPointer; } catch (Exception) { continue; }
                if (pointer == 0) continue;
                map.WriteLine($"{def.FullName}\t{generic.Rva:X}\tgeneric-instance");
            }
            // and every instance field's native offset (F <tab> field full name <tab> offset)
            foreach (var assembly in context.Assemblies)
            foreach (var type in assembly.Types)
            foreach (var field in type.Fields)
            {
                if (field.IsStatic || field.Offset < 0 || field.GetExtraData<FieldDefinition>("AsmResolverField") is not { } fdef) continue;
                map.WriteLine($"F\t{fdef.FullName}\t{field.Offset:X}");
            }
        }

        //Convert assembly definitions to PE files
        var peImagesToWrite = ret
            .AsParallel()
            .Select(a => (image: a.ManifestModule!.ToPEImage(new ManagedPEImageBuilder()), name: a.ManifestModule.Name!))
            .ToList();

        Logger.VerboseNewline($"{(DateTime.Now - start).TotalMilliseconds:F1}ms", "DllOutput");

        start = DateTime.Now;
        Logger.Verbose("Building and writing managed PE files to disk...", "DllOutput");

        //Save them
        var fileBuilder = new ManagedPEFileBuilder();
        foreach (var (image, name) in peImagesToWrite)
        {
            var dllPath = Path.Combine(outputRoot, name);
            fileBuilder.CreateFile(image).Write(dllPath);
            // (BDSP fork) deterministic output: the module version id is a hash of the file with that id zeroed (as Roslyn's
            // /deterministic), so the same inputs always give byte-identical DLLs and one SHA-256 can verify a user's output
            DeterministicMvid(dllPath);
        }

        Logger.VerboseNewline($"{(DateTime.Now - start).TotalMilliseconds:F1}ms", "DllOutput");

        if (TotalMethodCount != 0)
        {
            var percent = Math.Round((SuccessfulMethodCount / (float)TotalMethodCount) * 100);
            Logger.InfoNewline($"{percent}% of methods successfully decompiled ({SuccessfulMethodCount} / {TotalMethodCount})", "DllOutput");
        }
    }

    public virtual List<AssemblyDefinition> BuildAssemblies(ApplicationAnalysisContext context)
    {
#if VERBOSE_LOGGING
        var asmCount = context.Assemblies.Count;
        var typeCount = context.AllTypes.Count();
        var methodCount = context.AllTypes.SelectMany(t => t.Methods).Count();
        var fieldCount = context.AllTypes.SelectMany(t => t.Fields).Count();
        var propertyCount = context.AllTypes.SelectMany(t => t.Properties).Count();
        var eventCount = context.AllTypes.SelectMany(t => t.Events).Count();
#endif

        //Build the stub assemblies
        var start = DateTime.Now;
#if VERBOSE_LOGGING
        Logger.Verbose($"Building stub assemblies ({asmCount} assemblies, {typeCount} types)...", "DllOutput");
#else
        Logger.Verbose($"Building stub assemblies...", "DllOutput");
#endif
        StageClock.Mark("before stubs");
        List<AssemblyDefinition> ret = BuildStubAssemblies(context);
        Logger.VerboseNewline($"{(DateTime.Now - start).TotalMilliseconds:F1}ms", "DllOutput");
        StageClock.Mark("stub assemblies");

        start = DateTime.Now;
        Logger.Verbose("Configuring inheritance and generics...", "DllOutput");

        Parallel.ForEach(context.Assemblies, AsmResolverAssemblyPopulator.ConfigureHierarchy);

        Logger.VerboseNewline($"{(DateTime.Now - start).TotalMilliseconds:F1}ms", "DllOutput");

        //Populate them
        start = DateTime.Now;

#if VERBOSE_LOGGING
        Logger.Verbose($"Adding {fieldCount} fields, {methodCount} methods, {propertyCount} properties, and {eventCount} events (in parallel)...", "DllOutput");
#else
        Logger.Verbose($"Adding fields, methods, properties, and events (in parallel)...", "DllOutput");
#endif

        MiscUtils.ExecuteParallel(context.Assemblies, AsmResolverAssemblyPopulator.CopyDataFromIl2CppToManaged);
        MiscUtils.ExecuteParallel(context.Assemblies, AsmResolverAssemblyPopulator.AddExplicitInterfaceImplementations);

        Logger.VerboseNewline($"{(DateTime.Now - start).TotalMilliseconds:F1}ms", "DllOutput");

        //Populate custom attributes
        start = DateTime.Now;
        Logger.Verbose("Adding custom attributes to all of the above...", "DllOutput");
        MiscUtils.ExecuteParallel(context.Assemblies, AsmResolverAssemblyPopulator.PopulateCustomAttributes);
        StageClock.Mark("hierarchy, members, attributes");

        Logger.VerboseNewline($"{(DateTime.Now - start).TotalMilliseconds:F1}ms", "DllOutput");

        //Fill method bodies - this should always be done last
        start = DateTime.Now;
        Logger.Verbose($"Filling method bodies (in parallel)...", "DllOutput");
        PrepareMethodBodies(context);
        StageClock.Mark("prepare method bodies");
        FillAllMethodBodies(context);
        StageClock.Mark("method bodies");
        // (diagnostic, CPP2IL_STAGE_DROP_ANALYSIS=1) how much of the live heap is per-method analysis leftovers
        if (Environment.GetEnvironmentVariable("CPP2IL_STAGE_DROP_ANALYSIS") == "1")
        {
            foreach (var method in context.AllTypes.SelectMany(t => t.Methods))
            {
                method.Locals = [];
                method.ParameterOperands = [];
                method.ParameterLocals = [];
                method.AnalysisWarnings = [];
                method.NativeTryRegions = null;
            }
            StageClock.Mark("(diagnostic) analysis leftovers dropped");
        }

        Logger.VerboseNewline($"{(DateTime.Now - start).TotalMilliseconds:F1}ms", "DllOutput");

        return ret;
    }

    protected abstract void FillMethodBody(MethodDefinition methodDefinition, MethodAnalysisContext methodContext);

    protected virtual void PrepareMethodBodies(ApplicationAnalysisContext context) { }
    
    private void FillAllMethodBodies(ApplicationAnalysisContext context)
    {
        var work = new List<(TypeAnalysisContext Type, MethodAnalysisContext Method)>();

        foreach (var assembly in context.Assemblies)
        {
            foreach (var typeContext in assembly.Types)
            {
                if (AsmResolverAssemblyPopulator.IsTypeContextModule(typeContext))
                    continue;

                foreach (var methodCtx in typeContext.Methods)
                    work.Add((typeContext, methodCtx));
            }
        }

        void FillOne((TypeAnalysisContext Type, MethodAnalysisContext Method) pair)
        {
            var (typeContext, methodCtx) = pair;

#if !DEBUG
            try
#endif
            {
                var managedMethod = methodCtx.GetExtraData<MethodDefinition>("AsmResolverMethod") ?? throw new($"AsmResolver method not found in method analysis context for {typeContext.FullName}.{methodCtx.Name}");

                FillMethodBody(managedMethod, methodCtx);
            }
#if !DEBUG
            catch (System.Exception e)
            {
                var managedType = typeContext.GetExtraData<TypeDefinition>("AsmResolverType") ?? throw new($"AsmResolver type not found in type analysis context for {typeContext.FullName}");
                throw new($"Failed to process method {methodCtx.Name} of type {managedType.FullName} (module {managedType.DeclaringModule?.Name}, declaring type {managedType.DeclaringType?.FullName}) in {typeContext.DeclaringAssembly.Name}", e);
            }
#endif
        }

#if DEBUG
        if (System.Diagnostics.Debugger.IsAttached)
        {
            work.ForEach(FillOne);
            return;
        }
#endif

        // (BDSP fork) CPP2IL_WORKERS caps the workers. Methods over CPP2IL_ALONE_METHOD_BYTES (16 KB) run on dedicated threads with
        // a 256 MB stack (a recursive walk over a straight-line method of tens of thousands of blocks must not overflow a pool
        // thread's 1.5 MB and take the process down), largest first so the longest one does not start last:
        //  - default: beside the parallel stage, on a quarter of the workers' count of such threads (at least one);
        //  - budget mode (CPP2IL_METHOD_MEMORY_BUDGET_MB, phones): after the parallel stage, one at a time, each alone in the heap
        //    and under the budget (Analysis.MethodBudget); over budget it becomes a marker body and generation goes on.
        var threshold = Analysis.MethodBudget.AloneBytes;
        var big = work.Where(p => p.Method.RawBytes.Length > threshold).OrderByDescending(p => p.Method.RawBytes.Length).ToList();
        if (big.Count > 0)
            work = work.Where(p => p.Method.RawBytes.Length <= threshold).ToList();
        var budgetMode = Analysis.MethodBudget.Enabled;

        void FillMeasured((TypeAnalysisContext Type, MethodAnalysisContext Method) pair, bool runAlone)
        {
            try
            {
                if (!runAlone && !Analysis.MethodBudget.Reporting)
                {
                    FillOne(pair);
                    return;
                }
                var allocated = GC.GetAllocatedBytesForCurrentThread();
                var timer = System.Diagnostics.Stopwatch.StartNew();
                long peak = 0;
                if (runAlone) peak = Analysis.MethodBudget.RunAlone(() => FillOne(pair));
                else FillOne(pair);
                if (Analysis.MethodBudget.Reporting)
                    Analysis.MethodBudget.Record(pair.Method, GC.GetAllocatedBytesForCurrentThread() - allocated, timer.Elapsed.TotalMilliseconds, peak,
                        runAlone ? Analysis.MethodBudget.LastPeakLive : 0);
            }
            finally { ResetThreadState(); }
        }

        // big methods on big-stack threads; an exception there is rethrown here (FillOne already turns analysis failures into
        // marker bodies, so this is only what would have failed the parallel loop too)
        List<System.Threading.Thread> StartBigThreads(int count, bool alone)
        {
            var queue = new ConcurrentQueue<(TypeAnalysisContext Type, MethodAnalysisContext Method)>(big);
            var failures = new ConcurrentQueue<Exception>();
            var threads = new List<System.Threading.Thread>();
            for (var n = 0; n < count; n++)
            {
                var thread = new System.Threading.Thread(() =>
                {
                    try { while (queue.TryDequeue(out var pair)) FillMeasured(pair, alone); }
                    catch (Exception e) { failures.Enqueue(e); }
                }, 256 * 1024 * 1024) { Name = "Cpp2IL big method " + n, IsBackground = true };
                thread.Start();
                threads.Add(thread);
            }
            _bigFailures = failures;
            return threads;
        }

        var workers = Analysis.MethodBudget.Workers;
        var cores = workers > 0 ? workers : Environment.ProcessorCount;
        Logger.VerboseNewline($"Method stage: {work.Count} methods on {cores} workers, {big.Count} over {threshold} bytes"
                              + (budgetMode ? " alone afterwards" : " beside them"), "DllOutput");
        var bigThreads = !budgetMode && big.Count > 0 ? StartBigThreads(Math.Min(big.Count, Math.Max(1, cores / 4)), false) : [];
        Parallel.ForEach(Partitioner.Create(work, true), new ParallelOptions { MaxDegreeOfParallelism = workers }, pair => FillMeasured(pair, false));
        if (budgetMode && big.Count > 0)
        {
            bigThreads = StartBigThreads(1, true);
            Logger.InfoNewline($"Budget mode: {big.Count} methods over {threshold} bytes run alone (budget {Analysis.MethodBudget.BudgetMb} MB)", "DllOutput");
        }
        foreach (var thread in bigThreads) thread.Join();
        if (_bigFailures is { IsEmpty: false } bigFailures) throw new AggregateException(bigFailures);
        if (budgetMode && big.Count > 0)
        {
            GC.Collect();
            Logger.InfoNewline($"Budget mode: {Analysis.MethodBudget.ValveCollections} collections forced by the budget watchdog", "DllOutput");
        }
        Analysis.MethodBudget.WriteReport();
    }

    private List<AssemblyDefinition> BuildStubAssemblies(ApplicationAnalysisContext context)
    {
        var corlib = context.Assemblies.First(a => a.Name == "mscorlib");
        MostRecentCorLib = BuildStubAssembly(corlib, null, null);

        // The runtime info is irrelevant because we're creating our own corlib, but AsmResolver still requires that we specify one.
        var runtimeContext = new RuntimeContext(DotNetRuntimeInfo.NetCoreApp(9, 0), (bool?)null, MostRecentCorLib);
        runtimeContext.AddAssembly(MostRecentCorLib);

        context.PutExtraData("AsmResolverRuntimeContext", runtimeContext);

        var ret = context.Assemblies
            // .AsParallel()
            .Where(a => a.Name != "mscorlib")
            .Select(a => BuildStubAssembly(a, MostRecentCorLib, runtimeContext))
            .ToList();

        ret.Add(MostRecentCorLib);
        return ret;
    }

    // (BDSP fork) AsmResolver computes a definition's public key token with System.Security.Cryptography.SHA1 (the platform's
    // OpenSSL; absent for an Android shell process) and caches it in _publicKeyToken: fill that cache with the managed SHA-1
    // result (the same bytes), for the SHA-1 / default algorithm the stub assemblies use.
    private static readonly System.Reflection.FieldInfo? PublicKeyTokenCache =
        typeof(AssemblyDefinition).GetField("_publicKeyToken", System.Reflection.BindingFlags.Instance | System.Reflection.BindingFlags.NonPublic);

    private static void PrefillPublicKeyToken(AssemblyDefinition assembly)
    {
        if (assembly.PublicKey is not { Length: > 0 } key || !assembly.HasPublicKey || PublicKeyTokenCache == null) return;
        if (assembly.HashAlgorithm is not (AssemblyHashAlgorithm.None or AssemblyHashAlgorithm.Sha1)) return;
        PublicKeyTokenCache.SetValue(assembly, Cpp2IL.Core.Utils.ManagedSha1.PublicKeyToken(key));
    }

    private static AssemblyDefinition BuildStubAssembly(AssemblyAnalysisContext assemblyContext, AssemblyDefinition? corLib, RuntimeContext? runtimeContext)
    {
        //Get the name of the assembly (= the name of the DLL without the file extension)
        //Build an AsmResolver assembly from this definition
        var ourAssembly = new AssemblyDefinition(assemblyContext.Name, assemblyContext.Version)
        {
            HashAlgorithm = (AssemblyHashAlgorithm)assemblyContext.HashAlgorithm,
            Attributes = (AssemblyAttributes)assemblyContext.Flags,
            Culture = assemblyContext.Culture,
            PublicKey = assemblyContext.PublicKey,
        };
        PrefillPublicKeyToken(ourAssembly);

        //Setting the corlib module allows element types in references to that assembly to be set correctly without us having to manually set them.
        var moduleName = assemblyContext.CleanAssemblyName + ".dll";

        //Use either ourself as corlib, if we are corlib, otherwise the provided one
        var managedModule = new ModuleDefinition(moduleName, corLib is not null ? new(corLib) : null);
        ourAssembly.Modules.Add(managedModule);

        runtimeContext?.AddAssembly(ourAssembly);

        foreach (var il2CppTypeDefinition in assemblyContext.TopLevelTypes)
        {
            if (il2CppTypeDefinition.Name != "<Module>")
                //We skip module because I've never come across an il2cpp assembly with any top-level functions, and it's simpler to skip it as AsmResolver adds one by default.
                managedModule.TopLevelTypes.Add(BuildStubType(il2CppTypeDefinition));
        }

        //We can get issues with consumers of the API if the base type is not set correctly for value types or enums, so we set it here (as early as possible) if we can
        var valueType = assemblyContext.AppContext.SystemTypes.SystemValueTypeType.GetExtraData<TypeDefinition>("AsmResolverType");
        var enumType = assemblyContext.AppContext.SystemTypes.EnumType.GetExtraData<TypeDefinition>("AsmResolverType");
        foreach (var assemblyContextType in assemblyContext.Types)
        {
            if (assemblyContextType.Definition is not { } def || assemblyContextType.GetExtraData<TypeDefinition>("AsmResolverType") is not { } asmResolverType)
                continue;

            if (def.IsValueType)
                asmResolverType.BaseType = valueType;
            else if (def.IsEnumType)
                asmResolverType.BaseType = enumType;
        }

        //Store the managed assembly in the context so we can use it later.
        assemblyContext.PutExtraData("AsmResolverAssembly", ourAssembly);

        return ourAssembly;
    }

    private static TypeDefinition BuildStubType(TypeAnalysisContext typeContext)
    {
        var typeDef = typeContext.Definition;

        //Initialize an empty type definition
        var ret = new TypeDefinition(typeContext.Namespace, typeContext.Name, (TypeAttributes)typeContext.Attributes);

        //Set up its layout
        if (typeDef != null)
            ConfigureTypeSize(typeDef, ret);

        //Create nested types
        foreach (var cppNestedType in typeContext.NestedTypes)
            ret.NestedTypes.Add(BuildStubType(cppNestedType));

        //Associate this asm resolve td with the type context
        typeContext.PutExtraData("AsmResolverType", ret);

        return ret;
    }

    private static void ConfigureTypeSize(Il2CppTypeDefinition il2CppDefinition, TypeDefinition asmResolverDefinition)
    {
        if (!il2CppDefinition.IsValueType || il2CppDefinition.IsEnumType)
            return; // Only structs can have their layout changed

        ushort packingSize = 0;
        var classSize = 0U;
        if (!il2CppDefinition.PackingSizeIsDefault)
            packingSize = (ushort)il2CppDefinition.PackingSize;

        // (BDSP fork, gap-classmeta 2026-12-03) ClassSizeIsDefault false only says the type HAD a ClassLayout row (IL2CPP's
        // converter takes Cecil's ClassSize, 0 when only Pack was given): it is no proof of a declared .size, and native_size (what
        // was emitted here) is the MARSHALED size - PlayerWork.SaveData got .size 979108, a ~1 MB managed struct, and 95 more
        // types a .size uDPR's managed layout does not have. A declared .size shows only where it changed the managed layout: the
        // instance size IL2CPP computed (unboxed) exceeds the fields' natural extent (offsets + sizes, rounded to their natural
        // alignment) - fixed buffers, __StaticArrayInitTypeSize=N, padded structs. Then that instance size is the .size.
        if (!il2CppDefinition.ClassSizeIsDefault)
        {
            if (DeclaredClassSize(il2CppDefinition) is { } declared)
                classSize = declared;
        }

        if (packingSize != 0 || classSize != 0)
            asmResolverDefinition.ClassLayout = new(packingSize, classSize);
    }

    private static uint? DeclaredClassSize(Il2CppTypeDefinition definition)
    {
        try
        {
            var instance = (long)definition.RawSizes.instance_size - 16;   // 64-bit object header (pointer sizes below are 8 as well)
            if (instance <= 0 || instance > 1 << 30) return null;
            if (NaturalLayout(definition, 0) is not { } natural) return (uint)instance;   // a field of unknown size: keep the instance size (the managed layout either way)
            return instance > natural.Size ? (uint)instance : null;
        }
        catch (Exception)
        {
            return null;
        }
    }

    // the fields' extent rounded to their natural alignment: the managed size the layout has without a declared .size
    private static (long Size, int Align)? NaturalLayout(Il2CppTypeDefinition definition, int depth)
    {
        if (depth > 8 || definition.FieldInfos is not { } fields) return null;
        // IL2CPP's managed layout rounds a struct to its fields' natural alignment whatever Pack says (PLAYER_NETWORK_DATA, Pack = 4,
        // fields ending at 34: instance size 40; TV_STR_DATA, Pack = 1: 16) - Pack only shows in the native (marshaled) layout
        long end = 0; var align = 1;
        foreach (var field in fields)
        {
            if ((field.Attributes & System.Reflection.FieldAttributes.Static) != 0 || (field.Attributes & System.Reflection.FieldAttributes.Literal) != 0) continue;
            if (FieldLayout(field.Field.RawFieldType, depth) is not { } layout || field.FieldOffset < 0) return null;
            end = Math.Max(end, field.FieldOffset + layout.Size);
            align = Math.Max(align, layout.Align);
        }
        return ((end + align - 1) / align * align, align);
    }

    private static (long Size, int Align)? FieldLayout(LibCpp2IL.BinaryStructures.Il2CppType? type, int depth)
    {
        if (type == null) return null;
        switch (type.Type)
        {
            case LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_BOOLEAN:
            case LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_I1:
            case LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_U1: return (1, 1);
            case LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_CHAR:
            case LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_I2:
            case LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_U2: return (2, 2);
            case LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_I4:
            case LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_U4:
            case LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_R4: return (4, 4);
            case LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_I8:
            case LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_U8:
            case LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_R8:
            case LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_I:
            case LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_U:
            case LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_PTR:
            case LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_FNPTR:
            case LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_STRING:
            case LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_CLASS:
            case LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_OBJECT:
            case LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_SZARRAY:
            case LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_ARRAY: return (8, 8);
            case LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_VALUETYPE:
            {
                var nested = type.AsClass();
                if (nested.IsEnumType)
                    return nested.FieldInfos?.FirstOrDefault(f => (f.Attributes & System.Reflection.FieldAttributes.Static) == 0) is { } value
                        ? FieldLayout(value.Field.RawFieldType, depth + 1) : null;
                // a nested struct takes its instance size (a declared .size included) and its fields' alignment
                if (NaturalLayout(nested, depth + 1) is not { } layout) return null;
                var size = (long)nested.RawSizes.instance_size - 16;
                return (Math.Max(size, layout.Size), layout.Align);
            }
            default:
                return null;   // generic instances, generic parameters: unknown
        }
    }
}
