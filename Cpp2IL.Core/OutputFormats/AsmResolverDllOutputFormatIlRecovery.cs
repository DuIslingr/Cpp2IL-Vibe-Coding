using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text;
using System.Threading;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AssetRipper.CIL;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.Logging;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.OutputFormats;

public class AsmResolverDllOutputFormatIlRecovery : AsmResolverDllOutputFormat
{
    public override string OutputFormatId => "dll_il_recovery";

    public override string OutputFormatName => "DLL files with IL Recovery";

    public override List<AssemblyDefinition> BuildAssemblies(ApplicationAnalysisContext context)
    {
        //We're going to need key function addresses, so grab them. This way the logging is more consistent
        Logger.InfoNewline("Finding key function addresses...");
        var start = DateTime.Now;
        _ = context.GetOrCreateKeyFunctionAddresses();
        Logger.InfoNewline($"Key function addresses found in {DateTime.Now.Subtract(start).TotalMilliseconds}ms");

        IlGenerator.InjectHelpersType(context);
        BitCastValueRecovery.InjectPlayerCorlibMembers(context);
        // (gap-enginefields) public accessors of non-public engine/BCL fields the dump stripped (Keyframe.get_outWeight, Vector3Int.set_z)
        EngineFieldAccessorRecovery.PrepareAssemblies(context);

        var assemblies = base.BuildAssemblies(context);
        // (gap-inline) CPP2IL_INLINE_TARGETS=<keys>: inlined copies of the edit layer's targets back to calls, once every body exists
        if (InlinedCallLift.TargetsFromEnvironment() is { } targets)
        {
            var found = InlinedCallLift.Run(assemblies.Select(a => a.ManifestModule!).Where(m => m != null), targets,
                Environment.GetEnvironmentVariable("CPP2IL_INLINE_LIFT_WHOLE") == "1", message => Logger.InfoNewline(message));
            if (Environment.GetEnvironmentVariable("CPP2IL_INLINE_LIFT_REPORT") is { Length: > 0 } report) InlinedCallLift.WriteReport(report, found);
        }
        return assemblies;
    }

    protected override void PrepareMethodBodies(ApplicationAnalysisContext context)
    {
        var fieldMethodCount = InlinedFieldMethodRecovery.Prepare(context, method =>
            SkipAssemblyRecovery(method.DeclaringType!.DeclaringAssembly.Name + ".dll", method.UnderlyingPointer,
                Environment.GetEnvironmentVariable("CPP2IL_RECOVERY_INCLUDE_FRAMEWORKS") == "1"));
        Logger.InfoNewline($"Prepared {fieldMethodCount} native-derived inline field method templates.");
        var trivialCount = TrivialConstructorRecovery.Prepare(context, ctor =>
            SkipAssemblyRecovery(ctor.DeclaringType!.DeclaringAssembly.Name + ".dll", ctor.UnderlyingPointer,
                Environment.GetEnvironmentVariable("CPP2IL_RECOVERY_INCLUDE_FRAMEWORKS") == "1"));
        Logger.InfoNewline($"Prepared {trivialCount} native-proven trivial constructor templates.");
        // Build immutable templates before parallel emission, which mutates/releases
        // method graphs. Never analyze a constructor concurrently from a caller.
        var count = 0;
        foreach (var type in context.Assemblies.SelectMany(a => a.Types))
        {
            var templates = new List<InlinedConstructorRecovery.Template>();
            var structural = new List<StructuralConstructorRecovery.Template>();
            var baseInitializers = new List<ParameterizedBaseInitializerRecovery.Template>();
            if (type.IsValueType || type.BaseType==null || type.HasAnyGenericParameters()) continue;
            foreach (var ctor in type.Methods.Where(m => m.Name == ".ctor" && !m.IsStatic
                && m.UnderlyingPointer != 0 && m.Parameters.Count <= 8))
            {
                if (SkipAssemblyRecovery(type.DeclaringAssembly.Name + ".dll", ctor.UnderlyingPointer,
                    Environment.GetEnvironmentVariable("CPP2IL_RECOVERY_INCLUDE_FRAMEWORKS") == "1")) continue;
                try
                {
                    ctor.EnsureRawBytes();
                    if (ctor.RawBytes.Length > 512) continue;
                    ctor.Analyze();
                    if (InlinedConstructorRecovery.Extract(ctor) is { } template) templates.Add(template);
                    // Constant-only parameterless templates use the same complete
                    // native base-call/store proof. Other template families keep
                    // their existing nonempty-parameter input contract.
                    if (ctor.Parameters.Count > 0)
                    {
                        if (StructuralConstructorRecovery.Extract(ctor) is { } shape) structural.Add(shape);
                        if (ParameterizedBaseInitializerRecovery.Extract(ctor) is { } initializer) baseInitializers.Add(initializer);
                    }
                }
                catch { /* Unproved constructors remain unmodified and diagnostic. */ }
                finally { ctor.ReleaseAnalysisData(); }
            }
            type.PutExtraData(InlinedConstructorRecovery.CacheKey, templates.ToArray());
            type.PutExtraData(StructuralConstructorRecovery.CacheKey, structural.ToArray());
            type.PutExtraData(ParameterizedBaseInitializerRecovery.CacheKey, baseInitializers.ToArray());
            count += templates.Count;
        }
        Logger.InfoNewline($"Prepared {count} pure field-initialization constructor templates.");
    }

    private static readonly Lazy<HashSet<ulong>?> OnlyRvas = new(() =>
        Environment.GetEnvironmentVariable("CPP2IL_ONLY_RVAS") is { Length: > 0 } path
            ? File.ReadLines(path).Select(l => l.Split('\t')[0].Trim()).Where(f => f.Length > 0)
                .Select(f => ulong.TryParse(f.StartsWith("0x") ? f[2..] : f, System.Globalization.NumberStyles.HexNumber, null, out var v) ? v : ulong.MaxValue)
                .Where(v => v != ulong.MaxValue).ToHashSet()
            : null);

    protected override void FillMethodBody(MethodDefinition methodDefinition, MethodAnalysisContext methodContext)
    {
        var module = methodDefinition.DeclaringModule!;
        var moduleName = module.Name!.ToString();
        var shouldSkip = SkipAssemblyRecovery(moduleName, methodContext.UnderlyingPointer,
            Environment.GetEnvironmentVariable("CPP2IL_RECOVERY_INCLUDE_FRAMEWORKS") == "1");

        if (!methodDefinition.IsManagedMethodWithBody())
            return;

        methodDefinition.CilMethodBody = new();
        var instructions = methodDefinition.CilMethodBody.Instructions;

        // (BDSP fork) CPP2IL_ONLY_RVAS=<file>: recover only the methods at these RVAs (hex, first column - an address map or a
        // callflow candidates.tsv works), every other body a stub. For checking a fix on the methods it is meant to change in
        // seconds instead of a full generation; preparation (templates, key functions) still sees the whole program.
        if (shouldSkip || (OnlyRvas.Value is { } only && !only.Contains(methodContext.Rva)))
        {
            FillMethodBodyWithStub(methodDefinition);
            return;
        }

        try
        {
            Interlocked.Increment(ref TotalMethodCount);

            // (BDSP fork) try/catch/finally live in native landing pads the recovered flow never reaches: refuse, do not
            // emit a body that silently drops them (CPP2IL_RECOVER_NATIVE_EH=1 recovers them anyway, handlers lost)
            // (2026-11-30) unless NativeTryRegions recovers them (CPP2IL_EH_HELPERS set): it refuses every shape it does not prove
            if (!NativeExceptionHandlers.Disabled && !NativeTryRegions.Enabled && NativeExceptionHandlers.HasLandingPads(methodContext))
                throw new DecompilerException("Native exception handlers (try/catch/finally landing pads) are not recovered");

            var _prof = Cpp2IL.Core.Analysis.AnalysisProfiler.Start(methodContext, "post");
            // (gap-calls r11) a by-value copy refused at a late-resolved call: analyse again with that call's target known
            for (var attempt = 0; ; attempt++)
            {
                try
                {
                    GenerateOnce(methodContext, methodDefinition, _prof);
                    break;
                }
                catch (ByValueCopyException copy) when (attempt < 4 && copy.CallSite != 0
                    && (methodContext.ByValueCallHints == null || !methodContext.ByValueCallHints.ContainsKey(copy.CallSite)))
                {
                    var hints = methodContext.ByValueCallHints ?? new Dictionary<ulong, MethodAnalysisContext>();
                    hints[copy.CallSite] = copy.Target;
                    // every other resolved call taking a > 16-byte struct by value too (BoxWindow..cctor: 33 List<ValueTuple`5>.Add),
                    // so one more attempt covers them all
                    if (methodContext.ControlFlowGraph is { } failedGraph)
                        foreach (var other in failedGraph.Instructions)
                            // (and every other resolved call, so the byte simulation knows which argument registers it takes: a stale
                            // frame address in X3 of an interface call no longer clears the frame - SetPfxParam's PfxParam copies)
                            if (other.IsCall && other.NativeAddress != 0 && other.Operands.Count > 0 && other.Operands[0] is MethodAnalysisContext resolvedTarget)
                                hints.TryAdd(other.NativeAddress, resolvedTarget);
                    methodContext.ReleaseGeneratedMethodData();
                    methodContext.ByValueCallHints = hints;
                    methodDefinition.CilMethodBody = new();
                }
            }
            _prof?.Finish();

            //WriteControlFlowGraph(methodContext, Path.Combine(Environment.CurrentDirectory, "Cpp2IL", "bin", "Debug", "net9.0", "cpp2il_out", "cfg"));

            Interlocked.Increment(ref SuccessfulMethodCount);
        }
        catch (Exception e)
        {
            HandleFailure(e);
        }

        methodContext.ReleaseGeneratedMethodData();
        methodContext.ByValueCallHints = null;
        return;

        void HandleFailure(Exception e)
        {
            // Known analysis limitations (DecompilerException) get a one-line warning; anything
            // else is an unexpected bug and keeps its (collapsed) stack trace.
            var detail = e is DecompilerException ? e.Message : e.ToCollapsedString();

            if (detail.Length > 1000) // unbounded ldstrs can overflow the 24 bit #US heap offset space
                detail = detail[..1000] + "…";

            if (e is DecompilerException)
                Logger.WarnNewline($"Skipping {methodContext.FullName}: {e.Message}");
            else
                Logger.ErrorNewline($"Decompiling {methodContext.FullName} failed: {detail}");

            methodDefinition.CilMethodBody = new();
            var failed = methodDefinition.CilMethodBody.Instructions;

            var factory = module.CorLibTypeFactory;
            var exceptionCtor = factory.CorLibScope
                .CreateTypeReference("System", "Exception")
                .CreateMemberReference(".ctor", MethodSignature.CreateInstance(factory.Void, [factory.String]));

            failed.Add(CilOpCodes.Ldstr, "Cpp2IL recovery failure: " + detail);
            failed.Add(CilOpCodes.Newobj, exceptionCtor);
            failed.Add(CilOpCodes.Throw);
        }
    }

    private static void GenerateOnce(MethodAnalysisContext methodContext, MethodDefinition methodDefinition, Cpp2IL.Core.Analysis.AnalysisProfiler? _prof)
    {
            methodContext.Analyze(); _prof?.Mark();
            UnusedInstanceReceiverRecovery.Run(methodContext); _prof?.Mark();

            InlinedConstructorRecovery.Run(methodContext); _prof?.Mark();
            StructuralConstructorRecovery.Run(methodContext); _prof?.Mark();
            TrivialConstructorRecovery.Run(methodContext); _prof?.Mark();
            ForwardedConstructorRecovery.Run(methodContext); _prof?.Mark();
            MergedAllocationRecovery.Run(methodContext); _prof?.Mark();
            ArgumentForwardingConstructorRecovery.Run(methodContext); _prof?.Mark();
            ConstantFieldConstructorRecovery.Run(methodContext); _prof?.Mark();
            ParameterizedBaseInitializerRecovery.Run(methodContext); _prof?.Mark();
            EmptyObjectBaseConstructorRecovery.Run(methodContext); _prof?.Mark();
            ConstructorPrologueRecovery.Run(methodContext); _prof?.Mark();
            ZeroStateConstructorRecovery.Run(methodContext); _prof?.Mark();
            // Constructor reconstruction consumes allocation-adjacent stores;
            // do not hide those stores behind setters before it has run.
            InlinedFieldMethodRecovery.Run(methodContext); _prof?.Mark();

            if (methodContext.ConvertedIsil.Count == 0)
                throw new DecompilerException("No native instructions were recovered.");
            else
                IlGenerator.GenerateIl(methodContext, methodDefinition); _prof?.Mark();
    }

    // Explicit opt-in for native-backed framework methods only. A method
    // without an original entry must remain a stub rather than fabricate IL.
    internal static bool SkipAssemblyRecovery(string moduleName, ulong originalPointer, bool includeFrameworks)
    {
        var framework = moduleName.StartsWith("UnityEngine.") || moduleName.StartsWith("Unity.")
            || moduleName.StartsWith("System.") || moduleName == "System" || moduleName.StartsWith("mscorlib");
        return framework && !(includeFrameworks && originalPointer != 0);
    }

    public static void WriteControlFlowGraph(MethodAnalysisContext method, string outputPath)
    {
        var graph = method.ControlFlowGraph;

        var sb = new StringBuilder();
        var edges = new List<(int, int)>();

        sb.AppendLine("digraph ControlFlowGraph {");
        sb.AppendLine("    \"label\"=\"Control flow graph\"");

        // no instructions
        graph ??= new ISILControlFlowGraph([]);

        var methodText = $@"{CsFileUtils.GetKeyWordsForMethod(method)} {method.FullNameWithSignature}
parameter locals: {string.Join(", ", method.ParameterLocals)}
parameter operands: {string.Join(", ", method.ParameterOperands)}";

        foreach (var block in graph.Blocks)
        {
            if (block == graph.EntryBlock || block == graph.ExitBlock)
            {
                var isEntry = block == graph.EntryBlock;
                sb.AppendLine($"""
                               	{block.ID} [
                               		"color"="{(isEntry ? "green" : "red")}"
                               		"label"="{(isEntry ? $"Entry ({block.ID})\n{methodText}" : $"Exit ({block.ID})")}"
                               	]
                               """);
            }
            else
            {
                sb.AppendLine($"""
                               	{block.ID} [
                               		"shape"="box"
                               		"label"="{block.ToString().EscapeString().Replace("\\r", "")}"
                               	]
                               """);
            }

            edges.AddRange(block.Successors.Select(b => (block.ID, b.ID)));
        }

        foreach (var edge in edges)
            sb.AppendLine($"    {edge.Item1} -> {edge.Item2}");

        sb.AppendLine("}");

        var type = method.DeclaringType!;
        var assemblyName = MiscUtils.CleanPathElement(type.DeclaringAssembly.CleanAssemblyName);
        var typePath = Path.Combine(type.FullName.Split('.').Select(MiscUtils.CleanPathElement).ToArray());
        var directoryPath = Path.Combine(outputPath, assemblyName, typePath);

        var methodName = MiscUtils.CleanPathElement(method.Name + "_" + string.Join("_",
            method.Parameters.Select(p => MiscUtils.CleanPathElement(p.ParameterType.Name))));
        var path = Path.Combine(directoryPath, methodName) + ".dot";

        if (path.Length > 260)
        {
            path = path[..250];
            path += ".dot";
        }

        var directory = Path.GetDirectoryName(path)!;
        if (!Directory.Exists(directory))
            Directory.CreateDirectory(directory);

        File.WriteAllText(path, sb.ToString());
    }
}
