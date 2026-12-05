using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Utils;

// integer args in X0-X7, fp args in V0-V7 (independent counters), rest on the stack.
// Oversized struct returns go via a pointer in X8, which is not an argument register.
public class Arm64CallingConventionResolver : BaseCallingConventionResolver
{
    private const int PtrSize = 8;

    private static readonly string[] IntegerRegisters = ["X0", "X1", "X2", "X3", "X4", "X5", "X6", "X7"];
    private static readonly string[] FloatRegisters = ["V0", "V1", "V2", "V3", "V4", "V5", "V6", "V7"];

    public override Register ReturnRegister(MethodAnalysisContext ctx)
        => new(null, IsFloatingPoint(ctx.ReturnType) || Arm64HfaLayout.Fields(ctx.ReturnType)!=null ? "V0" : "X0");

    public override Register? HiddenReturnBufferRegister(MethodAnalysisContext ctx)
        => ReturnsViaHiddenBuffer(ctx) ? new Register(null, "X8") : null;

    // (BDSP 2026-12-02) a method's return storage never changes once the model is built (its return type is fixed): remember the
    // answers per method instead of resolving the return type's layout again at every call site of every caller (~20 GB of
    // allocations per generation in HiddenStructReturnRecovery alone)
    private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<MethodAnalysisContext, System.Runtime.CompilerServices.StrongBox<bool>> HiddenBufferCache = new();
    private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<MethodAnalysisContext, System.Runtime.CompilerServices.StrongBox<long>> StorageSizeCache = new();

    public override bool ReturnsViaHiddenBuffer(MethodAnalysisContext ctx)
    {
        if (HiddenBufferCache.TryGetValue(ctx, out var known)) return known.Value;
        var result = ComputeReturnsViaHiddenBuffer(ctx);
        if (ctx.AppContext.HasFinishedInitializing) HiddenBufferCache.AddOrUpdate(ctx, new(result));   // the address table is complete
        return result;
    }

    private bool ComputeReturnsViaHiddenBuffer(MethodAnalysisContext ctx)
    {
        if (ctx.IsVoid)
            return false;

        var returnType = ctx.ReturnType;
        if (!returnType.IsValueType || IsFloatingPoint(returnType) || Arm64HfaLayout.Fields(returnType)!=null)
            return false;

        var size = ReturnStorageSize(ctx);
        if (size == 0)
            return false; // unknown size (e.g. generic), assume a register return

        return size > 16;
    }

    public long ReturnStorageSize(MethodAnalysisContext method)
    {
        if (StorageSizeCache.TryGetValue(method, out var known)) return known.Value;
        var size=TypeSizes.UnboxedSize(method.ReturnType,PtrSize);
        var result = size>0?size:SharedGenericReturnLayout.TryGet(method)?.Size??0;
        if (method.AppContext.HasFinishedInitializing) StorageSizeCache.AddOrUpdate(method, new(result));
        return result;
    }

    protected override (string[] Integer, string[] Float) RawRegisters(ApplicationAnalysisContext app)
        => (IntegerRegisters, FloatRegisters);

    protected override bool HiddenBufferConsumesArgumentSlot => false;

    public override IOperand[] ResolveForManaged(MethodAnalysisContext ctx) => Resolve(ctx, false);

    // (gap-e2e) the method's OWN incoming parameters: closed generic pairs too (PairSize generic). Call sites keep the old
    // resolution - their argument assembly does not project generic pairs (27 accepted callers lost when it was global).
    public IOperand[] ResolveForOwnParameters(MethodAnalysisContext ctx)
    {
        var closed = ClosedInstanceRegisters(ctx, out var why);
        if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_CLOSEDABI") == "1" && why != null)
        {
            var own = string.Join(",", Resolve(ctx, true).Select(o => o.ToString()));
            var used = closed == null ? null : string.Join(",", closed.Select(o => o.ToString()));
            if (used != own) System.Console.Error.WriteLine($"CLOSEDABI\t{ctx.UnderlyingPointer:X}\t{ctx.FullName}\t{why}\t{own}\t{used}");
        }
        return closed ?? Resolve(ctx, true);
    }

    public IOperand[]? ClosedInstanceRegisters(MethodAnalysisContext ctx) => ClosedInstanceRegisters(ctx, out _);

    // (gap-battleui) an open body whose closed code at its address takes its parameters or returns its value elsewhere than
    // the open signature's own resolution says, when that code's registers could not be adopted (an HFA / pair T, a struct
    // return, instantiations that disagree): the lifted body reads the wrong registers - the reason, else null. The method's
    // body is then refused (TaskValueControl<Vector3>-like code lifted as if T were a pointer).
    public string? OpenAbiMismatch(MethodAnalysisContext ctx)
    {
        if (ClosedInstanceRegisters(ctx, out var why) != null || why == null || why == "refused:open-alias") return null;
        var own = string.Join(",", Resolve(ctx, true).Select(o => o.ToString())) + "|" + ReturnKind(ctx);
        foreach (var alias in ctx.AppContext.MethodsByAddress[ctx.UnderlyingPointer].OfType<ConcreteGenericMethodAnalysisContext>().Distinct())
        {
            if (!ReferenceEquals(alias.BaseMethodContext, ctx)) continue;
            var closed = string.Join(",", Resolve(alias, true).Select(o => o.ToString())) + "|" + ReturnKind(alias);
            if (closed != own) return $"{why}; open {own}, closed {alias.DeclaringType?.FullName} {closed}";
        }
        return null;
    }

    private string ReturnKind(MethodAnalysisContext method)
    {
        if (method.IsVoid) return "void";
        if (ReturnsViaHiddenBuffer(method)) return "X8";
        var type = method.ReturnType;
        if (Arm64HfaLayout.Fields(type) is { } hfa) return "V0x" + hfa.Length;
        if (type.IsValueType && !type.HasAnyGenericParameters() && !TypeSizes.IsScalarValueType(type) && !IsFloatingPoint(type)
            && (TypeSizes.UnboxedSize(type, PtrSize) is var size and > 0 ? size : ClosedGenericValueLayout.TryGet(type, PtrSize)?.Size ?? 0) is > 8 and <= 16)
            return "X0X1";
        return ReturnRegister(method).Name;
    }

    // (gap-battleui) an open generic definition has no code of its own: its body is the code of the closed instantiations
    // registered at its address (TaskValueControl`1..ctor is TaskValueControl<float>..ctor). Its T-typed parameters were given
    // integer registers (from/to in X1/X2, onUpdate in X3), but that code takes a float T in V registers (from/to in S0/S1,
    // onUpdate in X1). When every such instantiation at the address resolves its parameters to the same plain registers (X/V
    // or stack - no HFA / pair aggregates, whose projection needs the closed type) and agrees on the return register and on
    // the hidden return buffer, the open body's parameters live where that code has them. Shared (__Canon) bodies have no
    // closed instantiation at their address and keep their own resolution.
    // why: null when no closed instantiation of ctx is at its address, else "adopted" or the refusal (with the first closed ABI)
    private IOperand[]? ClosedInstanceRegisters(MethodAnalysisContext ctx, out string? why)
    {
        why = null;
        if (ctx is ConcreteGenericMethodAnalysisContext || ctx.UnderlyingPointer == 0
            || !(ctx.ReturnType.HasAnyGenericParameters() || ctx.Parameters.Any(p => p.ParameterType.HasAnyGenericParameters()))
            || !ctx.AppContext.MethodsByAddress.TryGetValue(ctx.UnderlyingPointer, out var aliases)) return null;
        string? agreed = null;
        IOperand[]? chosen = null;
        foreach (var alias in aliases.OfType<ConcreteGenericMethodAnalysisContext>().Distinct())
        {
            if (!ReferenceEquals(alias.BaseMethodContext, ctx)) continue;
            if (alias.ReturnType.HasAnyGenericParameters() || alias.Parameters.Any(p => p.ParameterType.HasAnyGenericParameters())
                || alias.Parameters.Count != ctx.Parameters.Count || alias.IsStatic != ctx.IsStatic) { why = "refused:open-alias"; return null; }
            var resolved = Resolve(alias, true);
            var key = string.Join(",", resolved.Select(o => o.ToString())) + "|" + ReturnRegister(alias).Name;
            if (resolved.Any(o => o is Register { Name: var name } && !(name.Length == 2 && name[0] is 'X' or 'V' && char.IsDigit(name[1]))
                    || o is not (Register or StackOffset))) { why = "refused:aggregate " + key; return null; }
            if (!alias.IsVoid && alias.ReturnType.IsValueType && !IsFloatingPoint(alias.ReturnType) && !TypeSizes.IsScalarValueType(alias.ReturnType))
            { why = "refused:struct-return " + key; return null; }   // a struct return (pair / HFA / hidden buffer) needs the closed type
            if (agreed != null && agreed != key) { why = "refused:disagree " + key; return null; }
            agreed = key;
            chosen = resolved;
        }
        if (chosen == null) return null;
        // the open return register must be the closed one too (an open T return is X0 by its own resolution)
        if (!ctx.IsVoid && agreed!.Split('|')[1] != ReturnRegister(ctx).Name) { why = "refused:return-register " + agreed; return null; }
        why = "adopted " + agreed;
        return chosen;
    }

    private IOperand[] Resolve(MethodAnalysisContext ctx, bool genericPairs)
    {
        var args = new List<IOperand>();

        var integer = 0;
        var floating = 0;
        var stack = 0;

        void AddParameter(ParameterAnalysisContext? par)
        {
            if(par!=null && Arm64HfaLayout.Fields(par.ParameterType) is { } fields)
            {
                if(floating+fields.Length<=FloatRegisters.Length)
                {
                    args.Add(new Register(null,"hfa_arg_"+par.ParameterIndex));
                    floating+=fields.Length;
                }
                else
                {
                    floating=FloatRegisters.Length;
                    args.Add(new StackOffset(stack));
                    stack+=(fields.Length*(fields[0].FieldType==ctx.AppContext.SystemTypes.SystemSingleType?4:8)+7)&~7;
                }
                return;
            }
            // (BDSP 2026-12-01) AAPCS64: a 9..16-byte non-HFA struct takes two consecutive X registers (NGRN+2 <= 8), else
            // the stack (and NGRN = 8). One synthetic operand stands for the pair; Arm64HfaRecovery projects its halves.
            if (par != null && PairSize(par.ParameterType, genericPairs) > 0)
            {
                if (integer + 2 <= IntegerRegisters.Length)
                {
                    args.Add(new Register(null, "pair_arg_" + par.ParameterIndex));
                    integer += 2;
                }
                else
                {
                    integer = IntegerRegisters.Length;
                    args.Add(new StackOffset(stack));
                    stack += 16;
                }
                return;
            }
            // (gap-verify r4) a closed generic 9..16-byte non-HFA struct (Nullable<Vector2>, ValueTuple<..>) not projected as a pair
            // above (call sites; an own parameter whose halves are not plain scalars) is the first register taken as the whole value
            // (as before), but it OCCUPIES both (AAPCS64): the parameters after it come
            // from x[n+2].. (MsgWindow.SetupWindowLayout: SetupLayout(pos, sortingOrder, isNetwork) passed pos.HasValue (x2) as
            // sortingOrder and sortingOrder (x3) as isNetwork)
            if (par != null && GenericCallSitePair(par.ParameterType))
            {
                if (integer + 2 <= IntegerRegisters.Length)
                {
                    args.Add(new Register(null, IntegerRegisters[integer]));
                    integer += 2;
                }
                else
                {
                    integer = IntegerRegisters.Length;
                    args.Add(new StackOffset(stack));
                    stack += 16;
                }
                return;
            }
            if (par != null && IsFloatingPoint(par))
            {
                if (floating < FloatRegisters.Length)
                {
                    args.Add(new Register(null, FloatRegisters[floating++]));
                    return;
                }
            }
            else if (integer < IntegerRegisters.Length)
            {
                args.Add(new Register(null, IntegerRegisters[integer++]));
                return;
            }

            args.Add(new StackOffset(stack));
            stack += PtrSize;
        }

        if (!ctx.IsStatic)
            AddParameter(null);

        foreach (var par in ctx.Parameters)
            AddParameter(par);

        AddParameter(null); // The MethodInfo argument

        return args.ToArray();
    }

    // (gap-verify r4) a closed generic struct that AAPCS64 passes in two X registers: 9..16 bytes by its per-instantiation layout,
    // not an HFA
    public static bool GenericCallSitePair(TypeAnalysisContext type)
        => type is GenericInstanceTypeAnalysisContext { IsValueType: true, IsEnumType: false } && !type.HasAnyGenericParameters()
           && Arm64HfaLayout.Fields(type) == null && ClosedGenericValueLayout.TryGet(type, PtrSize) is { Size: >= 9 and <= 16 };

    // A struct passed in two X registers: not an HFA, a known non-generic size of 9..16 bytes; 0 otherwise.
    public static long PairSize(TypeAnalysisContext type, bool generic = false)
    {
        // (gap-e2e) a closed generic struct of 9..16 bytes too (ValueTuple`2<int, TickCallback> in x1:x2 of a lambda: before, x2
        // was taken for the MethodInfo), when its per-instantiation layout projects onto the two halves
        if (generic && type is GenericInstanceTypeAnalysisContext && !type.HasAnyGenericParameters())
            // (gap-calls r15) also one with nested struct fields (KeyValuePair<TypeAndSize, int>), projected from its leaves
            return (Cpp2IL.Core.Analysis.Arm64HfaRecovery.GenericReturnPairFields(type, structHalves: true) != null || Cpp2IL.Core.Analysis.Arm64HfaRecovery.NestedPairLeaves(type) != null)
                && ClosedGenericValueLayout.TryGet(type, PtrSize) is { Size: var genericSize and >= 9 and <= 16 } ? genericSize : 0;
        if (!type.IsValueType || type.IsEnumType || IsFloatingPoint(type) || TypeSizes.IsScalarValueType(type)
            || type is GenericInstanceTypeAnalysisContext || type.HasAnyGenericParameters() || Arm64HfaLayout.Fields(type) != null) return 0;
        var size = TypeSizes.UnboxedSize(type, PtrSize);
        return size is >= 9 and <= 16 ? size : 0;
    }
}
