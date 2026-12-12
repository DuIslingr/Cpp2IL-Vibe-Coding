using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;
using Disarm;
using Disarm.InternalDisassembly;
using Cpp2IL.Core.Utils;
using LibCpp2IL.Elf;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork 2026-12-02) A call to a core-library method the generated assembly cannot bind - an internal type or a non-public
// member (IL2CPP's mscorlib System.ThrowHelper.ThrowArgumentOutOfRangeException(), inlined into every List<T> indexer: 933
// references that fail TypeLoad on CoreCLR) - whose native body only raises a new exception, is that throw: `throw new T()`.
// The proof is the native code itself: the body never returns (no RET), allocates exactly one System.Exception-derived class
// (its Il2CppClass* metadata usage) and ends in a positively identified raiser call; or it only forwards (one call, no RET)
// to another such method. Anything else (a return path, two exception classes, other calls after the raise) stays a call.
public static class ManagedThrowHelperRecovery
{
    // (gen-mem) weak on the method: a strong static keyed by contexts kept the whole model alive after a run
    private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<MethodAnalysisContext, System.Runtime.CompilerServices.StrongBox<TypeAnalysisContext?>> Cache = new();

    public static TypeAnalysisContext? ThrownBy(MethodAnalysisContext callee)
    {
        if (callee.AppContext.InstructionSet is not NewArmV8InstructionSet || callee.UnderlyingPointer == 0
            || callee.DeclaringType is not { } owner || !Unbindable(callee, owner)) return null;
        return Cache.GetValue(callee, c => new(Resolve(c, 0))).Value;
    }

    // a core-library member user code cannot reference (CoreCLR's public surface has no IL2CPP mscorlib internals)
    private static bool Unbindable(MethodAnalysisContext callee, TypeAnalysisContext owner)
    {
        if (!ReferenceEquals(owner.DeclaringAssembly, callee.AppContext.SystemTypes.SystemObjectType.DeclaringAssembly)
            || owner.GenericParameters.Count != 0 || callee.GenericParameters.Count != 0) return false;
        for (var type = owner; type != null; type = type.DeclaringType)
        {
            var visibility = type.Attributes & TypeAttributes.VisibilityMask;
            if (visibility is not (TypeAttributes.Public or TypeAttributes.NestedPublic)) return true;
        }
        return (callee.Attributes & MethodAttributes.MemberAccessMask) is not MethodAttributes.Public;
    }

    private static TypeAnalysisContext? Resolve(MethodAnalysisContext method, int depth)
    {
        if (depth > 3) return null;
        var app = method.AppContext;
        var slice = app.InstructionSet.GetRawBytesForMethod(method, false);
        if (slice.Length < 8 || slice.Length > 4096) return null;
        List<Arm64Instruction> body;
        try { body = Disassembler.Disassemble(slice.ToArray(), method.UnderlyingPointer, new Disassembler.Options(true, true, false)).ToList(); }
        catch { return null; }
        if (body.Any(i => i.Mnemonic is Arm64Mnemonic.RET or Arm64Mnemonic.RETAA or Arm64Mnemonic.RETAB or Arm64Mnemonic.BR
                or Arm64Mnemonic.INVALID)) return null;
        var calls = body.Where(i => i.Mnemonic == Arm64Mnemonic.BL).Select(i => i.BranchTarget).ToList();
        if (calls.Count == 0) return null;
        // a pure forwarder: one call to another managed method of the same library
        if (calls.Count == 1 && app.MethodsByAddress.TryGetValue(calls[0], out var targets) && targets is [{ } forwarded]
            && ReferenceEquals(forwarded.DeclaringType?.DeclaringAssembly, method.DeclaringType?.DeclaringAssembly))
            return Cache.GetValue(forwarded, f => new(Resolve(f, depth + 1))).Value;
        var keys = app.GetOrCreateKeyFunctionAddresses();
        var allocators = new HashSet<ulong> { keys.il2cpp_codegen_object_new, keys.il2cpp_vm_object_new, keys.il2cpp_object_new };
        allocators.Remove(0);
        if (!calls.Any(allocators.Contains) || !ThrowHelperRecovery.IsExceptionRaiser(app, calls[^1])) return null;
        // the exception classes whose Il2CppClass* the body loads (adrp page; ldr x, [page, #slot])
        var pages = new Dictionary<Arm64Register, ulong>();
        var thrown = new HashSet<TypeAnalysisContext>();
        foreach (var insn in body)
        {
            if (insn.Mnemonic == Arm64Mnemonic.ADRP) { pages[insn.Op0Reg] = (ulong)((long)(insn.Address & ~0xFFFUL) + insn.Op1Imm); continue; }
            if (insn.Mnemonic == Arm64Mnemonic.LDR && insn.MemBase is var baseRegister && pages.TryGetValue(baseRegister, out var page)
                && ReadGot(app, page + (ulong)insn.MemOffset) is { } usage
                && app.LibCpp2IlContext.GetTypeGlobalByAddress(usage) is { } global
                && method.DeclaringType!.AppContext.ResolveIl2CppType(global) is { } type && IsException(type))
                thrown.Add(type);
            if (insn.Op0Kind == Arm64OperandKind.Register) pages.Remove(insn.Op0Reg);
        }
        return thrown.Count == 1 && thrown.Single().Methods.Any(m => m.Name == ".ctor" && m.Parameters.Count == 0
            && (m.Attributes & MethodAttributes.MemberAccessMask) == MethodAttributes.Public) ? thrown.Single() : null;
    }

    private static bool IsException(TypeAnalysisContext type)
    {
        for (var current = type; current != null; current = current.BaseType)
            if (current.FullName == "System.Exception") return true;
        return false;
    }

    private static ulong? ReadGot(ApplicationAnalysisContext app, ulong slot)
    {
        var binary = app.Binary;
        if (binary is ElfFile elf)
            return elf.IsGlobalOffsetTableEntry(slot) ? elf.ReadPointerAtVirtualAddress(slot) : null;
        if (!binary.TryMapVirtualAddressToRaw(slot, out _)) return null;
        var pointer = binary.ReadPointerAtVirtualAddress(slot);
        return pointer != 0 && app.LibCpp2IlContext.GetAnyGlobalByAddress(pointer) != null ? pointer : null;
    }
}
