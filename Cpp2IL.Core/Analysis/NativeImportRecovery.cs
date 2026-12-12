using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Logging;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) Calls into the C library through the PLT. IL2CPP compiles Math.Sin / Mathf.Sqrt / a float `%` into calls to libc's
// sin / sqrtf / fmodf, which no metadata names, so they stayed "Method not found" markers. The import table (PLT stub address ->
// imported symbol) is a fact about the binary, supplied like the key functions: env CPP2IL_NATIVE_IMPORTS = a file of
// "0xADDRESS<TAB>symbol" lines (work/cpp2il_probe/plt_imports.py writes it from the ELF's JMPREL relocations).
// Each known math import becomes System.Math.<Name>(double...) - for the float forms (sinf, sqrtf, ...) over widened arguments
// and narrowed back, which is exactly UnityEngine.Mathf.<Name>'s own body ((float)Math.X(f)) - and fmod/fmodf a float Modulo
// (CIL rem on floats IS fmod). Anything else (memcpy, the SDK) is left as it was.
public static class NativeImportRecovery
{
    private static Dictionary<ulong, string>? _imports;
    private static readonly object Gate = new();
    // (gen-mem) per application, weakly: a strong static keyed by the context kept the whole model alive after a run
    private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<ApplicationAnalysisContext, ConcurrentDictionary<string, MethodAnalysisContext?>> Methods = new();

    // (gen-mem) the table is the profile's (one game binary): read again for the next run, which may be another game
    internal static void ResetRunState()
    {
        lock (Gate) _imports = null;
    }

    private static readonly Dictionary<string, (string Type, string Name, int Arity, bool Single)> Map = new()
    {
        ["sin"] = ("System.Math", "Sin", 1, false), ["cos"] = ("System.Math", "Cos", 1, false), ["tan"] = ("System.Math", "Tan", 1, false),
        ["asin"] = ("System.Math", "Asin", 1, false), ["acos"] = ("System.Math", "Acos", 1, false), ["atan"] = ("System.Math", "Atan", 1, false),
        ["atan2"] = ("System.Math", "Atan2", 2, false), ["sinh"] = ("System.Math", "Sinh", 1, false), ["cosh"] = ("System.Math", "Cosh", 1, false),
        ["tanh"] = ("System.Math", "Tanh", 1, false), ["sqrt"] = ("System.Math", "Sqrt", 1, false), ["exp"] = ("System.Math", "Exp", 1, false),
        ["log"] = ("System.Math", "Log", 1, false), ["log10"] = ("System.Math", "Log10", 1, false), ["pow"] = ("System.Math", "Pow", 2, false),
        ["floor"] = ("System.Math", "Floor", 1, false), ["ceil"] = ("System.Math", "Ceiling", 1, false), ["trunc"] = ("System.Math", "Truncate", 1, false),
        ["sinf"] = ("System.Math", "Sin", 1, true), ["cosf"] = ("System.Math", "Cos", 1, true), ["tanf"] = ("System.Math", "Tan", 1, true),
        ["asinf"] = ("System.Math", "Asin", 1, true), ["acosf"] = ("System.Math", "Acos", 1, true), ["atanf"] = ("System.Math", "Atan", 1, true),
        ["atan2f"] = ("System.Math", "Atan2", 2, true), ["sqrtf"] = ("System.Math", "Sqrt", 1, true), ["expf"] = ("System.Math", "Exp", 1, true),
        ["logf"] = ("System.Math", "Log", 1, true), ["log10f"] = ("System.Math", "Log10", 1, true), ["powf"] = ("System.Math", "Pow", 2, true),
        ["floorf"] = ("System.Math", "Floor", 1, true), ["ceilf"] = ("System.Math", "Ceiling", 1, true),
    };

    public static string? ImportAt(ulong address)
        => Imports().TryGetValue(address, out var name) ? name : null;

    // the PLT stubs of these imported functions
    public static IEnumerable<ulong> AddressesNamed(params string[] names)
        => Imports().Where(p => names.Contains(p.Value)).Select(p => p.Key);

    // (gen-mem) one read of the field: ResetRunState may empty it between a check and a use
    private static Dictionary<ulong, string> Imports()
    {
        var imports = _imports;
        if (imports == null)
            lock (Gate)
                imports = _imports ??= Load();
        return imports;
    }

    private static Dictionary<ulong, string> Load()
    {
        var result = new Dictionary<ulong, string>();
        var path = Cpp2IL.Core.Api.GeneratorProfile.NativeImports;
        if (string.IsNullOrEmpty(path) || !File.Exists(path)) return result;
        foreach (var line in File.ReadAllLines(path))
        {
            var f = line.Split('\t');
            if (f.Length < 2 || !f[0].StartsWith("0x", StringComparison.OrdinalIgnoreCase)) continue;
            result[Convert.ToUInt64(f[0][2..], 16)] = f[1].Trim();
        }
        Logger.InfoNewline($"Native imports: {result.Count} PLT stubs named", "Imports");
        return result;
    }

    // What the lift emits for a BL to an import: the managed method the call stands for, or (fmod / fmodf) a float Modulo whose
    // registers follow a two-argument proxy of that precision (Math.Pow / Mathf.Pow: V0, V1 -> V0); null = not a known import.
    // (gap-calls r3) SplitFraction: modf(x, &whole) - whole = Math.Truncate(x) stored through X0, x - whole returned in V0 (Mono's
    // Math.Round inlined into Mathf.RoundToInt callers calls it). For an infinite x modf returns 0 where x - whole is NaN; both
    // differ from every finite fraction it is compared with.
    public sealed record Lowering(MethodAnalysisContext? Managed, MethodAnalysisContext? ModuloProxy, bool Single, bool SplitFraction = false);

    public static Lowering? For(ApplicationAnalysisContext app, ulong target)
    {
        if (ImportAt(target) is not { } name) return null;
        if (name == "modf")
            return Resolve(app, "trunc") is { } truncate ? new Lowering(truncate, null, false, SplitFraction: true) : null;
        if (name is "fmod" or "fmodf")
            return Resolve(app, "pow") is { } proxy ? new Lowering(null, proxy, name == "fmodf") : null;
        return Map.ContainsKey(name) && Resolve(app, name) is { } managed ? new Lowering(managed, null, Map[name].Single) : null;
    }

    private static MethodAnalysisContext? Resolve(ApplicationAnalysisContext app, string name)
    {
        var m = Map[name];
        return Methods.GetValue(app, _ => new()).GetOrAdd(name, _ =>
        {
            var want = app.SystemTypes.SystemDoubleType;   // float imports: Math.X over the widened value, as Mathf.X itself does
            var type = app.Assemblies.Select(x => x.GetTypeByFullName(m.Type)).FirstOrDefault(t => t != null);
            return type?.Methods.FirstOrDefault(x => x.IsStatic && x.Name == m.Name && x.Parameters.Count == m.Arity
                && x.Parameters.All(p => ReferenceEquals(p.ParameterType, want)) && ReferenceEquals(x.ReturnType, want));
        });
    }
}
