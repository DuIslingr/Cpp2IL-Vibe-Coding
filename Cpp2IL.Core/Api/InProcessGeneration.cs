using System;
using System.Collections.Generic;
using System.IO;
using AssetRipper.Primitives;
using Cpp2IL.Core.Logging;

namespace Cpp2IL.Core.Api;

// (BDSP fork) The game profile the BDSP passes read: key functions, PLT imports and native exception-handling helpers of one
// game binary. Set by InProcessGeneration; when null the passes read the CPP2IL_* environment variables (command line).
public static class GeneratorProfile
{
    public static string? KeyFunctionsPath;   // CPP2IL_KEY_FUNCTIONS
    public static string? NativeImportsPath;  // CPP2IL_NATIVE_IMPORTS
    public static string? EhHelpers;          // CPP2IL_EH_HELPERS
    public static int? Workers;               // CPP2IL_WORKERS (Analysis.MethodBudget)
    public static int? MethodMemoryBudgetMb;  // CPP2IL_METHOD_MEMORY_BUDGET_MB (Analysis.MethodBudget)

    internal static string? KeyFunctions => KeyFunctionsPath ?? Environment.GetEnvironmentVariable("CPP2IL_KEY_FUNCTIONS");
    internal static string? NativeImports => NativeImportsPath ?? Environment.GetEnvironmentVariable("CPP2IL_NATIVE_IMPORTS");
    internal static string? Eh => EhHelpers ?? Environment.GetEnvironmentVariable("CPP2IL_EH_HELPERS");
}

// (BDSP fork) Runs one generation inside a host process (the player's first-run conversion): what `Cpp2IL --force-binary-path
// <main> --force-metadata-path <metadata> --force-unity-version <v> --use-processor attributeanalyzer --output-as
// dll_il_recovery --output-to <dir>` does, without a console, without Environment.Exit (a failure throws) and with the
// profile passed in. One run at a time per process (Cpp2IL keeps static state; it is reset before and after).
public static class InProcessGeneration
{
    public sealed class Options
    {
        public string BinaryPath = null!;        // exefs/main (NSO)
        public string MetadataPath = null!;      // romfs/Data/Managed/Metadata/global-metadata.dat
        public string OutputDirectory = null!;
        public string KeyFunctionsPath = null!;
        public string NativeImportsPath = null!;
        public string EhHelpers = null!;
        public string UnityVersion = "2019.4.27f1";
        public int? Workers;                     // method-stage workers (null: CPP2IL_WORKERS, else every core / 2 on a phone)
        public int? MethodMemoryBudgetMb;        // null: CPP2IL_METHOD_MEMORY_BUDGET_MB, else off / 512 on a phone; 0 = off
        public Action<string, string>? Log;      // (level, message)
    }

    private static readonly object Gate = new();
    private static bool _initialized;

    public static void Run(Options options)
    {
        lock (Gate)
        {
            Logger.LogEvent info = (m, s) => options.Log?.Invoke("info", $"[{s}] {m.TrimEnd()}");
            Logger.LogEvent warn = (m, s) => options.Log?.Invoke("warn", $"[{s}] {m.TrimEnd()}");
            Logger.LogEvent error = (m, s) => options.Log?.Invoke("error", $"[{s}] {m.TrimEnd()}");
            Logger.InfoLog += info; Logger.WarningLog += warn; Logger.ErrorLog += error;
            GeneratorProfile.KeyFunctionsPath = options.KeyFunctionsPath;
            GeneratorProfile.NativeImportsPath = options.NativeImportsPath;
            GeneratorProfile.EhHelpers = options.EhHelpers;
            GeneratorProfile.Workers = options.Workers;
            GeneratorProfile.MethodMemoryBudgetMb = options.MethodMemoryBudgetMb;
            try
            {
                if (!_initialized)
                {
                    Cpp2IlPluginManager.LoadFromDirectory(Path.Combine(AppContext.BaseDirectory, "Cpp2IL-Plugins"));
                    Cpp2IlPluginManager.InitAll();
                    _initialized = true;
                }
                Cpp2IlApi.ResetInternalState();
                Cpp2IlApi.ConfigureLib(false);
                var layer = ProcessingLayerRegistry.GetById("attributeanalyzer");
                var format = OutputFormatRegistry.GetFormat("dll_il_recovery");
                var args = new Cpp2IlRuntimeArgs
                {
                    Valid = true,
                    UnityVersion = UnityVersion.Parse(options.UnityVersion),
                    PathToAssembly = options.BinaryPath,
                    PathToMetadata = options.MetadataPath,
                    ProcessingLayersToRun = new List<Cpp2IlProcessingLayer> { layer },
                    OutputFormats = new[] { format },
                    OutputRootDirectory = options.OutputDirectory,
                };
                Cpp2IlApi.RuntimeOptions = args;
                format.OnOutputFormatSelected();
                Cpp2IlApi.InitializeLibCpp2Il(args.PathToAssembly, args.PathToMetadata, args.UnityVersion);
                var layers = new List<Cpp2IlProcessingLayer>(args.ProcessingLayersToRun);
                foreach (var l in args.ProcessingLayersToRun) l.PreProcess(Cpp2IlApi.CurrentAppContext, layers);
                foreach (var l in layers) l.Process(Cpp2IlApi.CurrentAppContext);
                Directory.CreateDirectory(options.OutputDirectory);
                format.DoOutput(Cpp2IlApi.CurrentAppContext, options.OutputDirectory);
            }
            finally
            {
                try { Cpp2IlApi.ResetInternalState(); } catch (Exception) { }
                Cpp2IlApi.RuntimeOptions = null;   // (gen-mem) it names the output format, which held the generated modules
                GeneratorProfile.KeyFunctionsPath = GeneratorProfile.NativeImportsPath = GeneratorProfile.EhHelpers = null;
                GeneratorProfile.Workers = GeneratorProfile.MethodMemoryBudgetMb = null;
                Logger.InfoLog -= info; Logger.WarningLog -= warn; Logger.ErrorLog -= error;
            }
        }
    }
}
