namespace Cpp2IL.Core;

public class DecompilerException : System.Exception
{
    public DecompilerException() { }
    public DecompilerException(string message) : base("Decompilation failed: " + message) { }
    public DecompilerException(string message, System.Exception inner) : base("Decompilation failed: " + message, inner) { }
}

// (gap-calls r11) a by-value struct argument whose caller copy was not rebuilt, at a call that was resolved only after the copy
// assembly ran (a virtual call, a shared generic address): the native call site and the method it resolved to, so the method can
// be analysed again with that target known before SSA
public class ByValueCopyException : DecompilerException
{
    public ulong CallSite { get; }
    public Cpp2IL.Core.Model.Contexts.MethodAnalysisContext Target { get; }
    public ByValueCopyException(string message, ulong callSite, Cpp2IL.Core.Model.Contexts.MethodAnalysisContext target) : base(message)
    { CallSite = callSite; Target = target; }
}
