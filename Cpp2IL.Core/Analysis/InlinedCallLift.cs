using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Collections;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// (BDSP gap-inline 2026-12-05) IL2CPP's C++ compiler inlined small methods into their callers, so the generated callers carry
/// the callee's code and no call - an edit-layer hook on the callee (uDPR's unlocked-FPS Mathe.FrameToSecond, SequenceSystem
/// StepFrame) never runs there. For an explicit target list (CPP2IL_INLINE_TARGETS=&lt;file&gt;, graft method keys in column 1;
/// without it this pass does nothing), this post-emission pass finds copies of each target's GENERATED body inside every other
/// generated body and replaces the copy with `call Target(args)`.
///
/// Equivalence is structural and exact: the copy must be the target's statements (expression trees built from the IL's stack
/// effects) in the same order, opcodes and member operands equal, with only these freedoms: the target's locals map one-to-one
/// to caller locals (alpha renaming); a by-value parameter maps to one caller register-like leaf (ldloc / ldarg / constant) used
/// consistently; a by-ref parameter read or written through (ldobj / stobj of ldarg p) maps to one caller l-value (local, argument,
/// field of a leaf object, static field, or a constant for a read-only ref) whose address is passed. A one-block target matches a
/// contiguous statement run of one caller block; a multi-block target matches a single-entry caller region whose blocks are
/// isomorphic to the target's (statement for statement, successor for successor), the target's returns becoming jumps to one
/// continuation block (a value return: the same caller local stored on every return path). Every caller local the copy defines,
/// except the result, must be used nowhere else; the region has no exception-handler boundaries. Anything else is refused and
/// reported - a copy the compiler reordered, specialised (constant arguments folded) or fused with the caller's branches stays as
/// it is. Larger targets match first, so a copy of a target that itself contains an inlined smaller target is lifted whole.
/// A match covering a caller's ENTIRE body (wrapper or twin - the binary cannot tell) is only reported unless
/// CPP2IL_INLINE_LIFT_WHOLE=1. CPP2IL_INLINE_LIFT_REPORT=&lt;file&gt; writes one row per lifted or refused copy.
///
/// (gap-inline2 2026-12-05) Differences that are only layout / register allocation / tail shape are accepted: a conditional branch
/// on a single-use `x == 0` temporary is compared as a branch on x with the arms swapped; layout trampolines (blocks that only `br`
/// on) are followed on both sides and removed with the copy when only it reaches them; a `br` to the very next instruction is no
/// block boundary; a bool/int return that feeds the caller's branch directly (constant returns jumping straight into an arm) becomes
/// `call; brtrue T; br F` when the caller really tests it (T != F); an argument the callee's body never reads may differ (dead-argument
/// elimination); a target that never reads `this` takes the caller's `this` inside its own type. Templates: virtual targets (their own
/// body, called non-virtually: the devirtualized copy), 1-statement bodies only where a twin is impossible (a private member of the
/// target's type, caller outside it), pure-arithmetic bodies from 8 statements. Debug: CPP2IL_INLINE_LIFT_TRACE=&lt;caller key part&gt;,
/// CPP2IL_INLINE_LIFT_MINDEPTH=&lt;n&gt; (report shallower partial copies).
/// </summary>
public static class InlinedCallLift
{
    public sealed class Node
    {
        public required CilInstruction I;
        public required Node[] Kids;
        public CilCode? Op;   // a canonical conditional branch: brtrue semantics on Kids[0], whatever I's opcode is
        public IEnumerable<CilInstruction> All() => Kids.SelectMany(k => k.All()).Append(I);
    }

    public sealed class Block
    {
        public int Index;
        public readonly List<CilInstruction> Instrs = [];
        public readonly List<Node> Stmts = [];
        public readonly List<Block> Succ = [];
        public readonly List<Block> Pred = [];
        public Node? Last => Stmts.Count > 0 ? Stmts[^1] : null;
        public bool IsReturn => Last?.I.OpCode.Code == CilCode.Ret;
        // (gap-inline2) the canonical view region matching uses: a conditional branch on a single-use `x == 0` temporary (or a copy
        // of one) tests x with the arms swapped - the same flow, written by another register allocation / block layout
        public List<Node> CStmts = [];
        public List<Block> CSucc = [];
        // a block that only jumps on (a layout trampoline: `br` and nothing else)
        public bool IsTrampoline => CStmts is [{ } only] && only.I.OpCode.FlowControl == CilFlowControl.Branch && Succ.Count == 1;
    }

    public sealed class Body
    {
        public required MethodDefinition Method;
        public required CilMethodBody Cil;          // the live body (callers) - for a template, the original's
        public required IList<CilInstruction> Instrs; // the live instructions, or a template's private snapshot
        public required IList<CilLocalVariable> Locals;
        public readonly List<Block> Blocks = [];
        public readonly Dictionary<CilInstruction, Block> BlockOf = new(ReferenceEqualityComparer.Instance);
        public int StatementCount => Blocks.Sum(b => b.Stmts.Count);
    }

    public sealed record Template(MethodDefinition Method, string Key, Body Body, int Size, HashSet<string> Members)
    {
        // the one block a straight-line target's code sits in: its only block, or the return block its entry trampoline leads to
        public Block? Straight => Body.Blocks.Count == 1 ? Body.Blocks[0] : Resolve(Body.Blocks[0]) is { IsReturn: true } r ? r : null;
        public bool NoTwinOutside;   // references a private member of its own type: a copy outside that type can only be inlined
        public bool TwinRisk;        // so small that a hand-written twin is likely: lifted only where NoTwinOutside rules a twin out
        public string TwinWhy = "";
        public bool Virtual => Method.IsVirtual && !Method.IsFinal && !Method.DeclaringType!.IsSealed;
    }

    // ---------- parsing ----------

    static bool IsTerminator(CilInstruction i) => i.OpCode.FlowControl is CilFlowControl.Branch or CilFlowControl.ConditionalBranch
        or CilFlowControl.Return or CilFlowControl.Throw;

    static IEnumerable<CilInstruction> Targets(CilInstruction i) => i.Operand switch
    {
        CilInstructionLabel l when l.Instruction != null => [l.Instruction],
        IList<ICilLabel> labels => labels.OfType<CilInstructionLabel>().Where(l => l.Instruction != null).Select(l => l.Instruction!),
        _ => [],
    };

    public static Body? Parse(MethodDefinition method, bool snapshot = false)
    {
        if (method.CilMethodBody is not { } cil || cil.Instructions.Count == 0) return null;
        IList<CilInstruction> instrs = cil.Instructions;
        if (snapshot)
        {
            // a template must not see later rewrites of its own method's body: private copies, labels re-pointed
            var copy = instrs.Select(i => new CilInstruction(i.Offset, i.OpCode, i.Operand)).ToList();
            var of = new Dictionary<CilInstruction, CilInstruction>(ReferenceEqualityComparer.Instance);
            for (var n = 0; n < instrs.Count; n++) of[instrs[n]] = copy[n];
            ICilLabel Re(ICilLabel l) => l is CilInstructionLabel { Instruction: { } x } && of.TryGetValue(x, out var y) ? new CilInstructionLabel(y) : l;
            foreach (var i in copy)
                i.Operand = i.Operand switch { ICilLabel l => Re(l), IList<ICilLabel> ls => ls.Select(Re).ToList(), var o => o };
            instrs = copy;
        }
        var body = new Body { Method = method, Cil = cil, Instrs = instrs, Locals = cil.LocalVariables.ToList() };
        // (gap-inline2) `br` to the very next instruction, which nothing else names, is layout only (a straight run the emitter split):
        // it is dropped from the statements and the run stays one block, so a copy split that way still matches a one-block target
        var referrers = new Dictionary<CilInstruction, int>(ReferenceEqualityComparer.Instance);
        foreach (var i in instrs) foreach (var t in Targets(i)) referrers[t] = referrers.GetValueOrDefault(t) + 1;
        if (!snapshot)
            foreach (var eh in cil.ExceptionHandlers)
                foreach (var l in new[] { eh.TryStart, eh.TryEnd, eh.HandlerStart, eh.HandlerEnd, eh.FilterStart })
                    if (l is CilInstructionLabel { Instruction: { } x }) referrers[x] = referrers.GetValueOrDefault(x) + 2;
        var layoutBr = new HashSet<CilInstruction>(ReferenceEqualityComparer.Instance);
        for (var n = 0; n + 1 < instrs.Count; n++)
            if (Norm(instrs[n].OpCode.Code) == CilCode.Br && Targets(instrs[n]).FirstOrDefault() is { } bt && ReferenceEquals(bt, instrs[n + 1])
                && referrers.GetValueOrDefault(bt) == 1)
                layoutBr.Add(instrs[n]);
        var leaders = new HashSet<CilInstruction>(ReferenceEqualityComparer.Instance) { instrs[0] };
        for (var n = 0; n < instrs.Count; n++)
        {
            var i = instrs[n];
            if (layoutBr.Contains(i)) continue;
            if (i.OpCode.FlowControl is CilFlowControl.Branch or CilFlowControl.ConditionalBranch)
                foreach (var t in Targets(i)) leaders.Add(t);
            if (IsTerminator(i) && n + 1 < instrs.Count) leaders.Add(instrs[n + 1]);
        }
        if (!snapshot)
            foreach (var eh in cil.ExceptionHandlers)
                foreach (var l in new[] { eh.TryStart, eh.TryEnd, eh.HandlerStart, eh.HandlerEnd, eh.FilterStart })
                    if (l is CilInstructionLabel { Instruction: { } x }) leaders.Add(x);
        Block? current = null;
        foreach (var i in instrs)
        {
            if (current == null || leaders.Contains(i))
            {
                current = new Block { Index = body.Blocks.Count };
                body.Blocks.Add(current);
            }
            current.Instrs.Add(i);
            body.BlockOf[i] = current;
        }
        foreach (var block in body.Blocks)
        {
            var stack = new Stack<Node>();
            foreach (var i in block.Instrs)
            {
                if (i.OpCode.Code == CilCode.Nop || layoutBr.Contains(i)) continue;
                int pop, push;
                try { pop = i.GetStackPopCount(!method.Signature!.ReturnsValue); push = i.GetStackPushCount(); }
                catch { return null; }
                if (pop < 0 || push > 1 || stack.Count < pop || i.OpCode.Code == CilCode.Dup) return null;
                var kids = new Node[pop];
                for (var k = pop - 1; k >= 0; k--) kids[k] = stack.Pop();
                var node = new Node { I = i, Kids = kids };
                if (push == 1) stack.Push(node);
                else
                {
                    if (stack.Count != 0) return null;
                    block.Stmts.Add(node);
                }
            }
            if (stack.Count != 0) return null;
        }
        for (var b = 0; b < body.Blocks.Count; b++)
        {
            var block = body.Blocks[b];
            var last = block.Instrs.LastOrDefault(i => i.OpCode.Code != CilCode.Nop && !layoutBr.Contains(i));
            var next = b + 1 < body.Blocks.Count ? body.Blocks[b + 1] : null;
            var succ = new List<Block>();
            if (last == null) { if (next != null) succ.Add(next); }
            else if (last.OpCode.FlowControl == CilFlowControl.Branch) succ.AddRange(Targets(last).Select(t => body.BlockOf[t]));
            else if (last.OpCode.FlowControl == CilFlowControl.ConditionalBranch)
            {
                succ.AddRange(Targets(last).Select(t => body.BlockOf[t]));
                if (next == null) return null;
                succ.Add(next);
            }
            else if (last.OpCode.FlowControl is CilFlowControl.Return or CilFlowControl.Throw) { }
            else if (next != null) succ.Add(next);
            block.Succ.AddRange(succ);
            foreach (var s in succ) s.Pred.Add(block);
        }
        Canonicalize(body);
        return body;
    }

    static bool IsZero(Node n) => n.Kids.Length == 0 && Norm(n.I.OpCode.Code) == CilCode.Ldc_I4 && LdcI4(n.I) == 0;

    // the condition a value / branch really tests: `x == 0` flips the polarity, a single-use temporary defined by the statement just
    // before (a negation or a plain copy) is looked through, its statement dropped. Returns the remaining statements' count.
    public static (Node Cond, bool Positive, int Keep) StripCondition(Body body, List<Node> stmts, int keep, Node cond, bool positive, Dictionary<CilLocalVariable, int> uses)
    {
        for (var guard = 0; guard < 64; guard++)
        {
            if (Norm(cond.I.OpCode.Code) == CilCode.Ceq && cond.Kids.Length == 2 && IsZero(cond.Kids[1])) { cond = cond.Kids[0]; positive = !positive; continue; }
            if (Norm(cond.I.OpCode.Code) == CilCode.Ldloc && cond.Kids.Length == 0 && keep > 0 && Local(body, cond.I) is { } v
                && stmts[keep - 1] is { } def && Norm(def.I.OpCode.Code) == CilCode.Stloc && def.Kids.Length == 1 && ReferenceEquals(Local(body, def.I), v)
                && uses.GetValueOrDefault(v) == 1
                && (Norm(def.Kids[0].I.OpCode.Code) == CilCode.Ceq && def.Kids[0].Kids.Length == 2 && IsZero(def.Kids[0].Kids[1])
                    || Norm(def.Kids[0].I.OpCode.Code) == CilCode.Ldloc && def.Kids[0].Kids.Length == 0))
            { cond = def.Kids[0]; keep--; continue; }
            break;
        }
        return (cond, positive, keep);
    }

    public static Dictionary<CilLocalVariable, int> LocalUses(Body body)
    {
        var uses = new Dictionary<CilLocalVariable, int>(ReferenceEqualityComparer.Instance);
        foreach (var i in body.Instrs)
            if (Norm(i.OpCode.Code) is CilCode.Ldloc or CilCode.Ldloca && Local(body, i) is { } l) uses[l] = uses.GetValueOrDefault(l) + 1;
        return uses;
    }

    static void Canonicalize(Body body)
    {
        Dictionary<CilLocalVariable, int>? uses = null;
        foreach (var block in body.Blocks)
        {
            block.CStmts = block.Stmts.ToList();
            block.CSucc = block.Succ.ToList();
            if (block.Last is not { } last || Norm(last.I.OpCode.Code) is not (CilCode.Brtrue or CilCode.Brfalse) || last.Kids.Length != 1 || block.Succ.Count != 2) continue;
            uses ??= LocalUses(body);
            var (cond, positive, keep) = StripCondition(body, block.Stmts, block.Stmts.Count - 1, last.Kids[0], Norm(last.I.OpCode.Code) == CilCode.Brtrue, uses);
            block.CStmts = block.Stmts.Take(keep).Append(new Node { I = last.I, Kids = [cond], Op = CilCode.Brtrue }).ToList();
            if (!positive) block.CSucc = [block.Succ[1], block.Succ[0]];
        }
    }

    // follow layout trampolines (blocks that only `br` on); the skipped blocks are collected when asked
    static Block Resolve(Block b, List<Block>? skipped = null)
    {
        for (var n = 0; n < 16 && b.IsTrampoline; n++) { skipped?.Add(b); b = b.CSucc[0]; }
        return b;
    }

    // ---------- keys (graft's Keys.Of, non-generic subset) ----------

    public static string KeyOf(MethodDefinition method)
    {
        var types = new List<string>();
        for (var type = method.DeclaringType; type != null; type = type.DeclaringType) types.Insert(0, type.Name!);
        var outer = method.DeclaringType!;
        while (outer.DeclaringType != null) outer = outer.DeclaringType;
        var ns = outer.Namespace?.ToString();
        var prefix = string.IsNullOrEmpty(ns) ? "" : ns + ".";
        string name = method.Name!.ToString().Replace("global::", "");
        if (method.GenericParameters.Count > 0) name += "`" + method.GenericParameters.Count;
        var accessor = method.IsSpecialName && (name.StartsWith("get_") || name.StartsWith("set_") || name.StartsWith("add_") || name.StartsWith("remove_"));
        var parameters = method.Signature!.ParameterTypes.Select(Last).ToList();
        string signature;
        if (accessor && name.EndsWith("_Item"))
            signature = "(" + string.Join(",", name.StartsWith("set_") ? parameters.SkipLast(1) : parameters) + ")";
        else signature = accessor ? "" : "(" + string.Join(",", parameters) + ")";
        return prefix + string.Join(".", types) + "::" + name + signature;

        static string Last(TypeSignature s) => s switch
        {
            CorLibTypeSignature c => c.Name!,
            GenericInstanceTypeSignature g => g.GenericType.Name!,
            SzArrayTypeSignature a => Last(a.BaseType) + "[]",
            ArrayTypeSignature a => Last(a.BaseType) + "[]",
            ByReferenceTypeSignature r => Last(r.BaseType) + "&",
            PointerTypeSignature p => Last(p.BaseType) + "*",
            CustomModifierTypeSignature m => Last(m.BaseType),
            GenericParameterSignature gp => (gp.ParameterType == GenericParameterType.Method ? "!!" : "!") + gp.Index,
            TypeDefOrRefSignature t => t.Type.Name!,
            _ => s.Name!,
        };
    }

    // ---------- templates ----------

        static bool IsFailureStub(Body body) => body.Instrs.Any(i => i.OpCode.Code == CilCode.Throw)
        && body.Instrs.Any(i => i.Operand is string s && (s.StartsWith("Cpp2IL recovery failure") || s.Contains("Method body not")))
        || body.Instrs.Count <= 3 && body.Instrs.Any(i => i.Operand is string s && s.Contains("Cpp2IL"));

    static IEnumerable<string> MembersOf(Body body) => body.Instrs
        .Select(i => i.Operand).Where(o => o is IMethodDescriptor or IFieldDescriptor).Cast<IMemberDescriptor>().Select(m => m.FullName);

    public static (Template? Template, string Why) MakeTemplate(MethodDefinition method)
    {
        if (method.GenericParameters.Count > 0 || method.DeclaringType!.GenericParameters.Count > 0) return (null, "generic");
        // (gap-inline2) a virtual target is matched as its own body: a copy of it is that implementation devirtualized and inlined,
        // lifted as a non-virtual call (exactly that body; the receiver's static type must fit, CheckPlan)
        if (method.DeclaringType.IsInterface || method.IsAbstract) return (null, "abstract / interface");
        if (method.IsConstructor) return (null, "constructor");
        // a compiler-generated member's name (<M>g__Local|0, <>c__DisplayClass) is the compiler's, not a contract: a call to it
        // cannot be mapped onto another compile of the source (graft plan: "no match for the compiler-generated ...")
        for (var t = method.DeclaringType; t != null; t = t.DeclaringType)
            if (t.Name!.ToString().Contains('<')) return (null, "compiler-generated owner (name not stable)");
        if (method.Name!.ToString().Contains('<')) return (null, "compiler-generated member (name not stable)");
        if (Parse(method, true) is not { } body) return (null, "unparsable body");
        if (IsFailureStub(body)) return (null, "no generated body");
        if (body.Cil.ExceptionHandlers.Count > 0) return (null, "exception handlers");
        if (body.Blocks.Any(b => b.Last?.I.OpCode.Code is CilCode.Leave or CilCode.Leave_S or CilCode.Endfinally or CilCode.Rethrow))
            return (null, "leave/endfinally");
        var significant = body.Blocks.Sum(b => b.Stmts.Count(s => s.I.OpCode.FlowControl is not (CilFlowControl.Branch or CilFlowControl.Return)));
        var members = MembersOf(body).ToHashSet();
        // (gap-inline2) a 1-statement body is matched only where a hand-written twin is impossible: it touches a private member of its
        // own type and the caller is outside that type; a pure-arithmetic body (no member reference) only from PureMinimum statements
        if (significant < 1) return (null, "trivial body (" + significant + " statements)");
        if (members.Count == 0 && significant < PureMinimum) return (null, "no member reference (pure arithmetic, " + significant + " statements)");
        var privateOwn = body.Instrs.Select(i => i.Operand).Any(o => o is FieldDefinition { IsPrivate: true } f && ReferenceEquals(f.DeclaringType, method.DeclaringType)
            || o is MethodDefinition { IsPrivate: true } pm && ReferenceEquals(pm.DeclaringType, method.DeclaringType));
        return (new Template(method, KeyOf(method), body, body.Instrs.Count, members)
        {
            NoTwinOutside = privateOwn, TwinRisk = significant < 2, TwinWhy = significant < 2 ? "1 statement" : "",
        }, "");
    }

    const int PureMinimum = 8;
    static readonly string? Trace = Environment.GetEnvironmentVariable("CPP2IL_INLINE_LIFT_TRACE") is { Length: > 0 } tr ? tr : null;
    static readonly int? MinDepth = int.TryParse(Environment.GetEnvironmentVariable("CPP2IL_INLINE_LIFT_MINDEPTH"), out var md) ? md : null;

    // ---------- matching ----------

    static CilCode Norm(CilCode c) => c switch
    {
        CilCode.Ldloc_0 or CilCode.Ldloc_1 or CilCode.Ldloc_2 or CilCode.Ldloc_3 or CilCode.Ldloc_S => CilCode.Ldloc,
        CilCode.Stloc_0 or CilCode.Stloc_1 or CilCode.Stloc_2 or CilCode.Stloc_3 or CilCode.Stloc_S => CilCode.Stloc,
        CilCode.Ldarg_0 or CilCode.Ldarg_1 or CilCode.Ldarg_2 or CilCode.Ldarg_3 or CilCode.Ldarg_S => CilCode.Ldarg,
        CilCode.Ldloca_S => CilCode.Ldloca,
        CilCode.Ldarga_S => CilCode.Ldarga,
        CilCode.Starg_S => CilCode.Starg,
        CilCode.Ldc_I4_M1 or CilCode.Ldc_I4_0 or CilCode.Ldc_I4_1 or CilCode.Ldc_I4_2 or CilCode.Ldc_I4_3 or CilCode.Ldc_I4_4
            or CilCode.Ldc_I4_5 or CilCode.Ldc_I4_6 or CilCode.Ldc_I4_7 or CilCode.Ldc_I4_8 or CilCode.Ldc_I4_S => CilCode.Ldc_I4,
        CilCode.Br_S => CilCode.Br,
        CilCode.Brtrue_S => CilCode.Brtrue,
        CilCode.Brfalse_S => CilCode.Brfalse,
        CilCode.Beq_S => CilCode.Beq, CilCode.Bne_Un_S => CilCode.Bne_Un,
        CilCode.Bge_S => CilCode.Bge, CilCode.Bge_Un_S => CilCode.Bge_Un, CilCode.Bgt_S => CilCode.Bgt, CilCode.Bgt_Un_S => CilCode.Bgt_Un,
        CilCode.Ble_S => CilCode.Ble, CilCode.Ble_Un_S => CilCode.Ble_Un, CilCode.Blt_S => CilCode.Blt, CilCode.Blt_Un_S => CilCode.Blt_Un,
        CilCode.Leave_S => CilCode.Leave,
        _ => c,
    };

    static int LdcI4(CilInstruction i) => i.OpCode.Code switch
    {
        CilCode.Ldc_I4_M1 => -1, CilCode.Ldc_I4_0 => 0, CilCode.Ldc_I4_1 => 1, CilCode.Ldc_I4_2 => 2, CilCode.Ldc_I4_3 => 3,
        CilCode.Ldc_I4_4 => 4, CilCode.Ldc_I4_5 => 5, CilCode.Ldc_I4_6 => 6, CilCode.Ldc_I4_7 => 7, CilCode.Ldc_I4_8 => 8,
        CilCode.Ldc_I4_S => Convert.ToInt32(i.Operand), _ => Convert.ToInt32(i.Operand),
    };

    static bool IsConstant(CilCode c) => c is CilCode.Ldc_I4 or CilCode.Ldc_I8 or CilCode.Ldc_R4 or CilCode.Ldc_R8 or CilCode.Ldnull or CilCode.Ldstr;

    // a leaf whose value cannot change inside the copy unless the copy writes it (checked separately)
    static bool IsValueLeaf(Node n) => n.Kids.Length == 0 && Norm(n.I.OpCode.Code) is CilCode.Ldloc or CilCode.Ldarg
        || n.Kids.Length == 0 && IsConstant(Norm(n.I.OpCode.Code));

    // an object/address expression whose value cannot change inside the copy: a register-like leaf, or field addresses of one
    static bool StablePath(Node n) => IsValueLeaf(n) && !IsConstant(Norm(n.I.OpCode.Code))
        || Norm(n.I.OpCode.Code) == CilCode.Ldflda && n.Kids.Length == 1 && StablePath(n.Kids[0])
        || Norm(n.I.OpCode.Code) == CilCode.Ldsflda && n.Kids.Length == 0
        || Norm(n.I.OpCode.Code) is CilCode.Ldloca or CilCode.Ldarga && n.Kids.Length == 0;

    static bool SameTree(Body cb, Node a, Node b) => a.Kids.Length == 0 ? SameLeaf(cb, a, b)
        : Norm(a.I.OpCode.Code) == Norm(b.I.OpCode.Code) && a.Kids.Length == b.Kids.Length && OperandEq(a.I.Operand, b.I.Operand)
          && a.Kids.Zip(b.Kids).All(z => SameTree(cb, z.First, z.Second));

    static bool SameLeaf(Body cb, Node a, Node b)
    {
        var ca = Norm(a.I.OpCode.Code);
        if (ca != Norm(b.I.OpCode.Code) || a.Kids.Length != 0 || b.Kids.Length != 0) return false;
        return ca switch
        {
            CilCode.Ldloc or CilCode.Ldloca => ReferenceEquals(Local(cb, a.I), Local(cb, b.I)),
            CilCode.Ldarg or CilCode.Ldarga => ReferenceEquals(Param(cb, a.I), Param(cb, b.I)),
            CilCode.Ldc_I4 => LdcI4(a.I) == LdcI4(b.I),
            _ => OperandEq(a.I.Operand, b.I.Operand),
        };
    }

    static CilLocalVariable? Local(Body b, CilInstruction i) { try { return i.GetLocalVariable(b.Locals); } catch { return null; } }
    static Parameter? Param(Body b, CilInstruction i) { try { return i.GetParameter(b.Method.Parameters); } catch { return null; } }

    static bool OperandEq(object? a, object? b) => (a, b) switch
    {
        (null, null) => true,
        (IMemberDescriptor x, IMemberDescriptor y) => x.FullName == y.FullName,
        (float x, float y) => BitConverter.SingleToInt32Bits(x) == BitConverter.SingleToInt32Bits(y),
        (double x, double y) => BitConverter.DoubleToInt64Bits(x) == BitConverter.DoubleToInt64Bits(y),
        (string x, string y) => x == y,
        (sbyte x, sbyte y) => x == y,
        (int x, int y) => x == y,
        (long x, long y) => x == y,
        _ => false,
    };

    enum LKind { Local, Arg, Field, Static, Const }
    sealed record LValue(LKind Kind, object? Key, Node? Leaf);

    sealed class Match
    {
        public readonly Dictionary<CilLocalVariable, CilLocalVariable> T2C = new(ReferenceEqualityComparer.Instance);
        public readonly Dictionary<CilLocalVariable, CilLocalVariable> C2T = new(ReferenceEqualityComparer.Instance);
        public readonly Dictionary<Parameter, Node> Values = new(ReferenceEqualityComparer.Instance);
        public readonly Dictionary<Parameter, LValue> Refs = new(ReferenceEqualityComparer.Instance);
        public string Why = "";
        public int Depth;
        public int TAt = -1, CAt = -1;   // the last statement pair compared (template / caller IL offsets) - where a partial copy stopped
        public Match Clone()
        {
            var m = new Match { Why = Why, Depth = Depth, TAt = TAt, CAt = CAt };
            foreach (var kv in T2C) m.T2C[kv.Key] = kv.Value;
            foreach (var kv in C2T) m.C2T[kv.Key] = kv.Value;
            foreach (var kv in Values) m.Values[kv.Key] = kv.Value;
            foreach (var kv in Refs) m.Refs[kv.Key] = kv.Value;
            return m;
        }
        public void CopyFrom(Match m)
        {
            T2C.Clear(); C2T.Clear(); Values.Clear(); Refs.Clear();
            foreach (var kv in m.T2C) T2C[kv.Key] = kv.Value;
            foreach (var kv in m.C2T) C2T[kv.Key] = kv.Value;
            foreach (var kv in m.Values) Values[kv.Key] = kv.Value;
            foreach (var kv in m.Refs) Refs[kv.Key] = kv.Value;
        }
    }

    sealed class Ctx(Body t, Body c)
    {
        public readonly Body T = t, C = c;
        public Match M = new();
        public bool Fail(string why) { M.Why = why; return false; }

        bool BindLocal(CilLocalVariable? tl, CilLocalVariable? cl)
        {
            if (tl == null || cl == null) return Fail("unknown local");
            if (M.T2C.TryGetValue(tl, out var had)) return ReferenceEquals(had, cl) || Fail("local renaming not one-to-one");
            if (M.C2T.ContainsKey(cl)) return Fail("local renaming not one-to-one");
            if (M.Values.Values.Any(v => Norm(v.I.OpCode.Code) == CilCode.Ldloc && ReferenceEquals(Local(C, v.I), cl))
                || M.Refs.Values.Any(r => r.Kind == LKind.Local && ReferenceEquals(r.Key, cl)))
                return Fail("a parameter's caller local is also a copy temporary");
            M.T2C[tl] = cl; M.C2T[cl] = tl;
            return true;
        }

        bool BindRef(Parameter p, LValue lv)
        {
            if (M.Refs.TryGetValue(p, out var had))
                return had.Kind == lv.Kind && Equals(had.Key, lv.Key)
                    && (had.Leaf == null ? lv.Leaf == null : lv.Leaf != null && SameTree(C, had.Leaf, lv.Leaf)) || Fail("by-ref parameter bound twice");
            if (lv.Kind == LKind.Local && M.C2T.ContainsKey((CilLocalVariable)lv.Key!)) return Fail("by-ref local is a copy temporary");
            M.Refs[p] = lv;
            return true;
        }

        LValue? LValueOf(Node c, bool forRead)
        {
            var code = Norm(c.I.OpCode.Code);
            if (code == CilCode.Ldloc && c.Kids.Length == 0) return Local(C, c.I) is { } l ? new(LKind.Local, l, null) : null;
            if (code == CilCode.Ldarg && c.Kids.Length == 0) return Param(C, c.I) is { } a && a.ParameterType is not ByReferenceTypeSignature ? new(LKind.Arg, a, null) : null;
            if (code == CilCode.Ldfld && c.Kids.Length == 1 && StablePath(c.Kids[0]))
                return new(LKind.Field, ((IMemberDescriptor)c.I.Operand!).FullName, c.Kids[0]);
            if (code == CilCode.Ldsfld) return new(LKind.Static, ((IMemberDescriptor)c.I.Operand!).FullName, c);
            if (forRead && IsConstant(code)) return new(LKind.Const, null, c);
            return null;
        }

        public bool Eq(Node t, Node c)
        {
            M.Depth++;
            M.TAt = t.I.Offset; M.CAt = c.I.Offset;
            var tc = Norm(t.Op ?? t.I.OpCode.Code);
            var cc = Norm(c.Op ?? c.I.OpCode.Code);
            if (tc == CilCode.Ldarg)
            {
                var p = Param(T, t.I);
                if (p == null) return Fail("unknown parameter");
                if (p.ParameterType is ByReferenceTypeSignature)
                {
                    // the address itself passed on: the caller passes an address of the same l-value
                    var lv = cc switch
                    {
                        CilCode.Ldloca when c.Kids.Length == 0 && Local(C, c.I) is { } l => new LValue(LKind.Local, l, null),
                        CilCode.Ldarga when c.Kids.Length == 0 && Param(C, c.I) is { } a => new LValue(LKind.Arg, a, null),
                        CilCode.Ldflda when c.Kids.Length == 1 && StablePath(c.Kids[0]) => new LValue(LKind.Field, ((IMemberDescriptor)c.I.Operand!).FullName, c.Kids[0]),
                        CilCode.Ldsflda => new LValue(LKind.Static, ((IMemberDescriptor)c.I.Operand!).FullName, null),
                        _ => null,
                    };
                    return lv != null ? BindRef(p, lv) : Fail("by-ref parameter used as an address the caller does not have");
                }
                if (!IsValueLeaf(c)) return Fail("parameter bound to a non-leaf caller expression");
                if (M.Values.TryGetValue(p, out var had)) return SameLeaf(C, had, c) || Fail("parameter bound to two caller values");
                if (cc == CilCode.Ldloc && Local(C, c.I) is { } cl && M.C2T.ContainsKey(cl)) return Fail("parameter value is a copy temporary");
                M.Values[p] = c;
                return true;
            }
            if (tc == CilCode.Ldobj && t.Kids is [{ } a0] && Norm(a0.I.OpCode.Code) == CilCode.Ldarg && Param(T, a0.I) is { ParameterType: ByReferenceTypeSignature } rp)
            {
                // a read through a by-ref parameter: the caller reads the l-value itself
                if (cc == CilCode.Ldobj && c.Kids.Length == 1 && OperandEq(t.I.Operand, c.I.Operand)) return Eq(a0, c.Kids[0]);
                return LValueOf(c, true) is { } lv ? BindRef(rp, lv) : Fail("by-ref read of a caller value that is no l-value");
            }
            if (tc == CilCode.Stobj && t.Kids is [{ } s0, { } s1] && Norm(s0.I.OpCode.Code) == CilCode.Ldarg && Param(T, s0.I) is { ParameterType: ByReferenceTypeSignature } wp)
            {
                // a write through a by-ref parameter: the caller writes the l-value itself
                if (cc == CilCode.Stobj && c.Kids.Length == 2 && OperandEq(t.I.Operand, c.I.Operand)) return Eq(s0, c.Kids[0]) && Eq(s1, c.Kids[1]);
                LValue? lv = cc switch
                {
                    CilCode.Stloc when Local(C, c.I) is { } l => new(LKind.Local, l, null),
                    CilCode.Starg when Param(C, c.I) is { } a => new(LKind.Arg, a, null),
                    CilCode.Stfld when c.Kids.Length == 2 && StablePath(c.Kids[0]) => new(LKind.Field, ((IMemberDescriptor)c.I.Operand!).FullName, c.Kids[0]),
                    CilCode.Stsfld => new(LKind.Static, ((IMemberDescriptor)c.I.Operand!).FullName, null),
                    _ => null,
                };
                if (lv == null) return Fail("by-ref write to a caller target that is no l-value");
                if (lv.Kind == LKind.Local && M.C2T.ContainsKey((CilLocalVariable)lv.Key!)) return Fail("by-ref write target is a copy temporary");
                return BindRef(wp, lv) && Eq(s1, c.Kids[^1]);
            }
            if (tc != cc) return Fail($"opcode {t.I.OpCode.Mnemonic} vs {c.I.OpCode.Mnemonic}");
            switch (tc)
            {
                case CilCode.Ldloc or CilCode.Stloc or CilCode.Ldloca:
                    if (!BindLocal(Local(T, t.I), Local(C, c.I))) return false;
                    break;
                case CilCode.Starg or CilCode.Ldarga:
                    return Fail("target writes or takes the address of its own parameter");
                case CilCode.Ldc_I4:
                    if (LdcI4(t.I) != LdcI4(c.I)) return Fail("constant differs");
                    break;
                default:
                    if (t.I.OpCode.FlowControl is not (CilFlowControl.Branch or CilFlowControl.ConditionalBranch)
                        && !OperandEq(t.I.Operand, c.I.Operand)) return Fail($"operand of {t.I.OpCode.Mnemonic} differs");
                    break;
            }
            if (t.Kids.Length != c.Kids.Length) return Fail("arity");
            for (var k = 0; k < t.Kids.Length; k++)
            {
                if (tc is CilCode.Call or CilCode.Callvirt && t.Kids[k].Kids.Length == 0 && c.Kids[k].Kids.Length == 0 && IsValueLeaf(c.Kids[k])
                    && (IsValueLeaf(t.Kids[k]) || Norm(t.Kids[k].I.OpCode.Code) == CilCode.Ldarg) && IsDeadArgument(t.I.Operand, k))
                {
                    // (gap-inline2) an argument the callee's own body never reads: the compiler passes whatever its register held
                    // (dead-argument elimination) - any side-effect-free leaf is the same call
                    if (!Try(() => Eq(t.Kids[k], c.Kids[k]))) M.Why = "";
                    continue;
                }
                if (!Eq(t.Kids[k], c.Kids[k])) return false;
            }
            return true;
        }

        public bool Try(Func<bool> f)
        {
            var saved = M.Clone();
            if (f()) return true;
            var why = M.Why; var depth = M.Depth; var (ta, ca) = (M.TAt, M.CAt);
            M.CopyFrom(saved);
            M.Why = why; M.Depth = depth; M.TAt = ta; M.CAt = ca;
            return false;
        }
    }

    // (gen-mem) weak on the generated method: a strong static kept every generated module (and through it the model) alive
    static readonly System.Runtime.CompilerServices.ConditionalWeakTable<MethodDefinition, bool[]> DeadArgs = new();
    static readonly object DeadArgsGate = new();

    // argument k (this = 0 for an instance method) of a non-virtual callee whose generated body never loads, stores or takes the address
    // of that parameter
    static bool IsDeadArgument(object? operand, int k)
    {
        if (operand is not MethodDefinition m || m.IsVirtual && !m.IsFinal || m.CilMethodBody is not { } cil || cil.Instructions.Count == 0) return false;
        lock (DeadArgsGate)
        {
            if (!DeadArgs.TryGetValue(m, out var dead))
            {
                var ps = m.Parameters.ThisParameter is { } th && !m.IsStatic ? m.Parameters.Prepend(th).ToList() : m.Parameters.ToList();
                dead = new bool[ps.Count];
                var used = new HashSet<Parameter>(ReferenceEqualityComparer.Instance);
                var ok = true;
                foreach (var i in cil.Instructions)
                    if (Norm(i.OpCode.Code) is CilCode.Ldarg or CilCode.Ldarga or CilCode.Starg)
                        try { used.Add(i.GetParameter(m.Parameters)); } catch { ok = false; }
                var stub = cil.Instructions.Any(i => i.Operand is string str && (str.StartsWith("Cpp2IL recovery failure") || str.Contains("Method body not") || str.Contains("Cpp2IL")));
                for (var n = 0; ok && !stub && n < ps.Count; n++) dead[n] = !used.Contains(ps[n]) && !(n == 0 && !m.IsStatic);
                DeadArgs.AddOrUpdate(m, dead);
            }
            return k < dead.Length && dead[k];
        }
    }

    public sealed record Found(string TargetKey, string CallerKey, string Status, string Detail, int Offset);

    sealed record Plan(
        Template Template,
        List<CilInstruction> Replace,     // instructions whose effect becomes the call (first one keeps its labels)
        List<CilInstruction> Delete,      // further region instructions removed
        CilLocalVariable? Result,         // stloc target, or null
        bool Tail,                        // the call's value is returned
        Block? Continuation,              // br target after the call (multi-block)
        bool Whole,
        Match Match)
    {
        public CilInstruction? Anchor;            // the instruction replaced by the call sequence (default: Replace[0])
        public List<Node> Foreign = [];           // caller statements interleaved with a reordered copy (stay in place)
        public CilInstruction? ContinueAt;        // mid-block continuation (the target's single return block opened a caller block)
        public bool Fused;                        // the bool/int result goes straight into a branch: brtrue FusedTrue; br FusedFalse
        public Block? FusedTrue, FusedFalse;
    }

    // one-block target: its statements inside one caller block, in order or (bounded) reordered: the copy's ordered statements
    // (memory, calls, stores, anything that may throw) keep the target's order, only pure ones move; caller statements interleaved
    // with the copy ("foreign") must be pure, non-throwing and touch neither the copy's locals, its parameters' locals nor the result.
    // The call goes where the copy's LAST statement was, so foreign statements before it keep seeing the values they saw.
    const int Slack = 6;

    static bool Ordered(Node n) => n.All().Any(i => i.OpCode.Code is CilCode.Call or CilCode.Callvirt or CilCode.Newobj or CilCode.Calli
        or CilCode.Ldfld or CilCode.Ldflda or CilCode.Ldsfld or CilCode.Stfld or CilCode.Stsfld or CilCode.Ldobj or CilCode.Stobj
        or CilCode.Div or CilCode.Div_Un or CilCode.Rem or CilCode.Rem_Un or CilCode.Ldlen or CilCode.Castclass or CilCode.Unbox or CilCode.Unbox_Any
        or CilCode.Box or CilCode.Newarr or CilCode.Throw or CilCode.Ckfinite or CilCode.Localloc or CilCode.Initobj or CilCode.Cpobj
        || i.OpCode.Mnemonic.StartsWith("ldelem") || i.OpCode.Mnemonic.StartsWith("stelem") || i.OpCode.Mnemonic.StartsWith("ldind")
        || i.OpCode.Mnemonic.StartsWith("stind") || i.OpCode.Mnemonic.Contains(".ovf") || i.OpCode.FlowControl is CilFlowControl.Branch
        or CilFlowControl.ConditionalBranch or CilFlowControl.Return);

    static Plan? MatchStraight(Template tp, Body cb, Block block, int start, Ctx x)
    {
        var tstmts = tp.Straight!.Stmts;
        var ret = tstmts[^1];
        var n = tstmts.Count - 1;
        if (start + n > block.Stmts.Count) return null;
        var limit = Math.Min(block.Stmts.Count, start + n + Slack);
        var chosen = new int[n];
        var usedIdx = new HashSet<int>();
        int budget = 20000;
        bool Place(int k, int lastOrdered)
        {
            if (k == n) return true;
            if (--budget < 0) return x.Fail("reorder search budget");
            var ordered = Ordered(tstmts[k]);
            for (var c = k == 0 ? start : start + 1; c < (k == 0 ? start + 1 : limit); c++)
            {
                if (usedIdx.Contains(c) || ordered && c < lastOrdered) continue;
                if (Ordered(block.Stmts[c]) != ordered) continue;
                var saved = x.M.Clone();
                if (x.Eq(tstmts[k], block.Stmts[c]))
                {
                    usedIdx.Add(c); chosen[k] = c;
                    if (Place(k + 1, ordered ? c : lastOrdered)) return true;
                    usedIdx.Remove(c);
                }
                var why = x.M.Why; var depth = x.M.Depth; var (ta, ca) = (x.M.TAt, x.M.CAt);
                x.M.CopyFrom(saved); x.M.Why = why; x.M.Depth = Math.Max(depth, saved.Depth); x.M.TAt = ta; x.M.CAt = ca;
            }
            return false;
        }
        if (!Place(0, -1)) return null;
        var lo = chosen.Min(); var hi = chosen.Max();
        var used = chosen.OrderBy(c => c).Select(c => block.Stmts[c]).ToList();
        var foreign = Enumerable.Range(lo, hi - lo + 1).Where(c => !usedIdx.Contains(c)).Select(c => block.Stmts[c]).ToList();
        var lastStmt = block.Stmts[hi];
        CilLocalVariable? result = null; var tail = false;
        if (!tp.Method.Signature!.ReturnsValue) { }
        else if (ret.Kids is [{ } rv] && Norm(rv.I.OpCode.Code) == CilCode.Ldloc && Local(tp.Body, rv.I) is { } tl && x.M.T2C.TryGetValue(tl, out var cl))
            result = cl;
        else if (ret.Kids is [{ } rv2] && hi + 1 < block.Stmts.Count)
        {
            var c = block.Stmts[hi + 1];
            var cc = Norm(c.I.OpCode.Code);
            if (cc == CilCode.Stloc && c.Kids.Length == 1 && Local(cb, c.I) is { } dl && !x.M.C2T.ContainsKey(dl) && x.Eq(rv2, c.Kids[0])) { result = dl; used.Add(c); lastStmt = c; }
            else if (cc == CilCode.Ret && c.Kids.Length == 1 && x.Eq(rv2, c.Kids[0])) { tail = true; used.Add(c); lastStmt = c; }
            else { x.Fail("returned value not stored by the caller"); return null; }
        }
        else { x.Fail("returned value not stored by the caller"); return null; }
        var instrs = used.SelectMany(u => InstructionsOf(block, [u])).ToList();
        // layout `br`s (to the next instruction) between the copy's statements go with it
        var inCopy = new HashSet<CilInstruction>(instrs, ReferenceEqualityComparer.Instance);
        var firstAt = block.Instrs.FindIndex(inCopy.Contains); var lastAt = block.Instrs.FindLastIndex(inCopy.Contains);
        for (var bi = firstAt + 1; bi < lastAt; bi++)
            if (Norm(block.Instrs[bi].OpCode.Code) == CilCode.Br && !inCopy.Contains(block.Instrs[bi])) instrs.Add(block.Instrs[bi]);
        var lastIndex = block.Stmts.IndexOf(lastStmt);
        var before = lo > 0 || cb.Blocks.Any(b => !ReferenceEquals(b, block) && b.Stmts.Count > 0 && b.Index < block.Index);
        var afterStmts = block.Stmts.Skip(lastIndex + 1).ToList();
        var whole = !before && foreign.Count == 0 && (tail || afterStmts is [{ } r] && r.I.OpCode.Code == CilCode.Ret && (r.Kids.Length == 0 || result != null
            && r.Kids[0] is { Kids.Length: 0 } v && Norm(v.I.OpCode.Code) == CilCode.Ldloc && ReferenceEquals(Local(cb, v.I), result)))
            && cb.Blocks.All(b => ReferenceEquals(b, block) || b.Stmts.Count == 0);
        var plan = new Plan(tp, instrs, [], result, tail, null, whole, x.M) { Foreign = foreign };
        plan.Anchor = InstructionsOf(block, [lastStmt])[0];
        return plan;
    }

    static List<CilInstruction> InstructionsOf(Block block, List<Node> stmts)
    {
        var set = new HashSet<CilInstruction>(stmts.SelectMany(s => s.All()), ReferenceEqualityComparer.Instance);
        var first = block.Instrs.FindIndex(set.Contains);
        var last = block.Instrs.FindLastIndex(set.Contains);
        return block.Instrs.GetRange(first, last - first + 1);
    }

    // multi-block target: entry statements = a suffix of a caller block, then the target's blocks in lockstep. Blocks are compared in
    // their canonical view (branch polarity, layout trampolines followed on both sides).
    static Plan? MatchRegion(Template tp, Body cb, Block entry, int start, Ctx x)
    {
        var tbody = tp.Body;
        var tEntry = Resolve(tbody.Blocks[0]);
        if (entry.CStmts.Count - start != tEntry.CStmts.Count) return null;
        var map = new Dictionary<Block, Block>(ReferenceEqualityComparer.Instance);
        var region = new HashSet<Block>(ReferenceEqualityComparer.Instance);
        var tramps = new List<Block>();
        Block? cont = null; CilLocalVariable? result = null; bool? tail = null;
        // the target's only return block whose statements open a caller block that then goes on (the call continues mid-block)
        Block? partialExit = null; List<Node>? partialStmts = null; CilInstruction? continueAt = null;
        // (gap-inline2) a bool/int return fused with the caller's branch: every return path ends in the caller's test of the value (or,
        // returning a constant, jumps straight into the arm that test would take) - the call becomes `call; brtrue T; br F`
        Block? fusedT = null, fusedF = null; var fused = false;
        Dictionary<CilLocalVariable, int>? tuses = null;
        var returnBlocks = tbody.Blocks.Count(b => b.IsReturn);
        var returnsValue = tp.Method.Signature!.ReturnsValue;
        var fusable = returnsValue && StackCompatible(tp.Method.Signature.ReturnType, tp.Method.DeclaringModule!.CorLibTypeFactory.Int32);
        bool Arm(bool truth, Block arm)
        {
            if (truth) { if (fusedT != null && !ReferenceEquals(fusedT, arm)) return x.Fail("fused returns branch to different caller blocks"); fusedT = arm; }
            else { if (fusedF != null && !ReferenceEquals(fusedF, arm)) return x.Fail("fused returns branch to different caller blocks"); fusedF = arm; }
            return true;
        }
        bool TryFused(Block ts, Block cs)
        {
            if (!fusable) return false;
            var pre = ts.CStmts.Count - 1;
            tuses ??= LocalUses(tbody);
            var (cond, pos, keep) = StripCondition(tbody, ts.CStmts, pre, ts.Last!.Kids[0], true, tuses);
            if (cond.Kids.Length == 0 && Norm(cond.I.OpCode.Code) == CilCode.Ldc_I4)
            {
                // a constant return: the caller runs the return block's statements (if any) and goes to the arm the test would take
                var arm = cs;
                if (keep > 0)
                {
                    if (cs.CStmts.Count != keep + 1 || cs.CStmts[^1].I.OpCode.FlowControl != CilFlowControl.Branch) return x.Fail("return path shape");
                    for (var j = 0; j < keep; j++) if (!x.Eq(ts.CStmts[j], cs.CStmts[j])) return false;
                    if (map.TryGetValue(ts, out var had) && !ReferenceEquals(had, cs)) return x.Fail("return block maps twice");
                    map[ts] = cs; region.Add(cs);
                    arm = Resolve(cs.CSucc[0], tramps);
                }
                if (!Arm(LdcI4(cond.I) != 0 == pos, arm)) return false;
            }
            else
            {
                if (cs.CStmts.Count != keep + 1 || cs.CStmts[^1].Op != CilCode.Brtrue) return x.Fail("return path shape");
                for (var j = 0; j < keep; j++) if (!x.Eq(ts.CStmts[j], cs.CStmts[j])) return false;
                if (!x.Eq(cond, cs.CStmts[^1].Kids[0])) return false;
                if (map.TryGetValue(ts, out var had) && !ReferenceEquals(had, cs)) return x.Fail("return block maps twice");
                map[ts] = cs; region.Add(cs);
                var a0 = Resolve(cs.CSucc[0], tramps); var a1 = Resolve(cs.CSucc[1], tramps);
                if (!Arm(pos, a0) || !Arm(!pos, a1)) return false;
            }
            fused = true;
            return true;
        }
        var queue = new Queue<(Block T, Block C, int Start)>();
        queue.Enqueue((tEntry, entry, start));
        map[tEntry] = entry;
        while (queue.Count > 0)
        {
            var (tb, cblk, s0) = queue.Dequeue();
            if (!ReferenceEquals(cblk, entry)) region.Add(cblk);
            if (cblk.CStmts.Count - s0 != tb.CStmts.Count) { x.Fail("block length differs"); return null; }
            for (var k = 0; k < tb.CStmts.Count; k++)
                if (!x.Eq(tb.CStmts[k], cblk.CStmts[s0 + k])) return null;
            if (tb.CSucc.Count != cblk.CSucc.Count) { x.Fail("successor count differs"); return null; }
            for (var k = 0; k < tb.CSucc.Count; k++)
            {
                var ts = Resolve(tb.CSucc[k]); var cs = Resolve(cblk.CSucc[k], tramps);
                if (ReferenceEquals(ts, tEntry) && start > 0) { x.Fail("loop back to a copy that starts mid-block"); return null; }
                if (ts.IsReturn)
                {
                    // the target returns: the caller goes on at one continuation (a value: stored in one local first)
                    var rstmt = ts.Last!;
                    var pre = ts.CStmts.Count - 1;
                    if (returnsValue != (rstmt.Kids.Length == 1)) { x.Fail("return arity"); return null; }
                    if (fused) { if (!x.Try(() => TryFused(ts, cs))) return null; continue; }
                    if (!returnsValue && pre == 0)
                    {
                        if (cont != null && !ReferenceEquals(cont, cs)) { x.Fail("returns continue at different caller blocks"); return null; }
                        if (region.Contains(cs) || ReferenceEquals(cs, entry)) { x.Fail("continuation inside the copy"); return null; }
                        cont = cs; tail ??= false;
                        if (tail == true) { x.Fail("mixed tail returns"); return null; }
                        continue;
                    }
                    if (map.TryGetValue(ts, out var mapped)) { if (!ReferenceEquals(mapped, cs)) { x.Fail("return block maps twice"); return null; } continue; }
                    // caller block: the return block's statements, then (value) stloc V <- value, then br/fallthrough K; or ret value (tail)
                    var shapeOk = cs.CStmts.Count >= pre + 1;
                    for (var j = 0; shapeOk && j < pre; j++)
                        if (!x.Try(() => x.Eq(ts.CStmts[j], cs.CStmts[j]))) shapeOk = false;
                    var after = shapeOk ? cs.CStmts.Skip(pre).ToList() : [];
                    if (!shapeOk) { }
                    else if (returnsValue && after.Count == 1 && Norm(after[0].I.OpCode.Code) == CilCode.Ret && after[0].Kids.Length == 1)
                    {
                        if (tail == false || !x.Eq(rstmt.Kids[0], after[0].Kids[0])) { x.Fail("tail return differs"); return null; }
                        tail = true; map[ts] = cs; region.Add(cs); continue;
                    }
                    else if (returnsValue && after.Count is 1 or 2 && Norm(after[0].I.OpCode.Code) == CilCode.Stloc
                        && after[0].Kids.Length == 1 && (after.Count == 1 || Norm(after[1].I.OpCode.Code) == CilCode.Br) && cs.CSucc.Count == 1
                        // (a store of something else - the caller's own use of the value - falls through to the mid-block shape)
                        && x.Try(() => x.Eq(rstmt.Kids[0], after[0].Kids[0])))
                    {
                        var dl = Local(cb, after[0].I);
                        if (dl == null || tail == true || result != null && !ReferenceEquals(result, dl) || x.M.C2T.ContainsKey(dl) && !ReferenceEquals(x.M.C2T[dl], RetLocal(tbody, rstmt)))
                        { x.Fail("value returns stored in different caller locals"); return null; }
                        var k2 = Resolve(cs.CSucc[0], tramps);
                        if (cont != null && !ReferenceEquals(cont, k2)) { x.Fail("returns continue at different caller blocks"); return null; }
                        result = dl; cont = k2; tail = false; map[ts] = cs; region.Add(cs); continue;
                    }
                    else if (returnsValue && after.Count <= 1 && (after.Count == 0 || Norm(after[0].I.OpCode.Code) == CilCode.Br) && cs.CSucc.Count == 1
                        && RetLocal(tbody, rstmt) is { } rl && x.M.T2C.TryGetValue(rl, out var rv))
                    {
                        // the returned local already is a caller local (an iterator kickoff's state machine object)
                        if (tail == true || result != null && !ReferenceEquals(result, rv)) { x.Fail("value returns in different caller locals"); return null; }
                        var k2 = Resolve(cs.CSucc[0], tramps);
                        if (cont != null && !ReferenceEquals(cont, k2)) { x.Fail("returns continue at different caller blocks"); return null; }
                        result = rv; cont = k2; tail = false; map[ts] = cs; region.Add(cs); continue;
                    }
                    else if (!returnsValue && after.Count <= 1 && (after.Count == 0 || Norm(after[0].I.OpCode.Code) == CilCode.Br) && cs.CSucc.Count == 1)
                    {
                        var k2 = Resolve(cs.CSucc[0], tramps);
                        if (cont != null && !ReferenceEquals(cont, k2)) { x.Fail("returns continue at different caller blocks"); return null; }
                        cont = k2; tail = false; map[ts] = cs; region.Add(cs); continue;
                    }
                    else if (returnBlocks == 1 && cont == null && tail == null)
                    {
                        var k0 = 0; var partialOk = true;
                        if (returnsValue)
                        {
                            if (after.Count > 0 && Norm(after[0].I.OpCode.Code) == CilCode.Stloc && after[0].Kids.Length == 1 && Local(cb, after[0].I) is { } pl
                                && !x.M.C2T.ContainsKey(pl) && x.Try(() => x.Eq(rstmt.Kids[0], after[0].Kids[0]))) { result = pl; k0 = 1; }
                            else if (RetLocal(tbody, rstmt) is { } prl && x.M.T2C.TryGetValue(prl, out var prv)) result = prv;
                            else partialOk = false;
                        }
                        if (partialOk && k0 < after.Count)
                        {
                            partialExit = cs; partialStmts = cs.CStmts.Take(pre + k0).ToList();
                            continueAt = InstructionsOf(cs, [after[k0]])[0];
                            tail = false;
                            map[ts] = cs;
                            continue;
                        }
                        result = null;
                    }
                    // none of the stored shapes: a return fused with the caller's branch, if every return path is
                    var baseWhy = shapeOk ? "return path shape" : cs.CStmts.Count < pre + 1 ? "return path too short" : x.M.Why;
                    if (cont == null && result == null && tail == null && partialExit == null && x.Try(() => TryFused(ts, cs))) continue;
                    x.Fail(fusable && x.M.Why is { Length: > 0 } fw && fw != baseWhy ? baseWhy + " (as a fused branch: " + fw + ")" : baseWhy);
                    return null;
                }
                if (map.TryGetValue(ts, out var m2)) { if (!ReferenceEquals(m2, cs)) { x.Fail("block maps twice"); return null; } continue; }
                if (ReferenceEquals(cs, entry) || map.ContainsValue(cs)) { x.Fail("caller block maps twice"); return null; }
                map[ts] = cs;
                queue.Enqueue((ts, cs, 0));
            }
        }
        if (fused && (cont != null || result != null || tail == true || partialExit != null)) { x.Fail("fused and stored returns mixed"); return null; }
        // the caller must really test the result (two different arms): a copy whose value nobody reads cannot be told from a
        // hand-written twin of the target's code (EvCmdFirstBattleSet written out like EvCmdWildBattleSet)
        if (fused && (fusedT == null || fusedF == null || ReferenceEquals(fusedT, fusedF))) { x.Fail("result never tested by the caller (inlined call or hand-written twin)"); return null; }
        if (cont != null && region.Contains(cont)) { x.Fail("continuation inside the copy"); return null; }
        // layout trampolines the copy jumped through: removed with it when only the copy reaches them; one reached from outside stays,
        // and must not lead into the copy
        var inner = new HashSet<Block>(region, ReferenceEqualityComparer.Instance) { entry };
        if (partialExit != null) inner.Add(partialExit);
        var del = new HashSet<Block>(tramps.Where(t => !inner.Contains(t)), ReferenceEqualityComparer.Instance);
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var t in del.ToList())
                if (t.Pred.Any(p => !inner.Contains(p) && !del.Contains(p))) { del.Remove(t); changed = true; }
        }
        foreach (var t in tramps.Where(t => !inner.Contains(t) && !del.Contains(t)))
            if (Resolve(t) is var rt && (region.Contains(rt) || ReferenceEquals(rt, partialExit))) { x.Fail("copy region entered from outside"); return null; }
        foreach (var b in partialExit == null ? region : region.Append(partialExit))
            if (b.Pred.Any(p => !region.Contains(p) && !ReferenceEquals(p, entry) && !del.Contains(p))) { x.Fail("copy region entered from outside"); return null; }
        if (partialExit != null && (region.Contains(partialExit) || ReferenceEquals(partialExit, entry))) { x.Fail("continuation inside the copy"); return null; }
        foreach (var arm in new[] { fusedT, fusedF, cont })
            if (arm != null && (region.Contains(arm) || del.Contains(arm) || ReferenceEquals(arm, entry))) { x.Fail("continuation inside the copy"); return null; }
        var replace = InstructionsOf(entry, entry.CStmts.Skip(start).ToList());
        replace.AddRange(entry.Instrs.Skip(RefIndexOf(entry.Instrs, replace[^1]) + 1));
        var delete = region.Concat(del).OrderBy(b => b.Index).SelectMany(b => b.Instrs).ToList();
        if (partialExit != null && partialStmts!.Count > 0) delete.AddRange(InstructionsOf(partialExit, partialStmts));
        var rest = cb.Blocks.Where(b => !region.Contains(b) && !del.Contains(b) && !ReferenceEquals(b, entry) && b.Stmts.Count > 0).ToList();
        var whole = !fused && start == 0 && entry.Index == 0 && (rest.Count == 0 || rest.Count == 1 && ReferenceEquals(rest[0], cont) && PlainReturn(cb, cont!, result));
        if (returnsValue && result == null && tail != true && !fused) { x.Fail("value return not found"); return null; }
        if (tail != true && cont == null && continueAt == null && !fused) { x.Fail("no continuation"); return null; }
        return new Plan(tp, replace, delete, result, tail == true, cont, whole, x.M) { ContinueAt = continueAt, FusedTrue = fusedT, FusedFalse = fusedF, Fused = fused };
    }

    static int RefIndexOf(IList<CilInstruction> list, CilInstruction x)
    {
        for (var n = 0; n < list.Count; n++) if (ReferenceEquals(list[n], x)) return n;
        return -1;
    }

    // a caller block that only returns (the result local, or nothing)
    static bool PlainReturn(Body cb, Block b, CilLocalVariable? result) => b.Stmts is [{ } r] && r.I.OpCode.Code == CilCode.Ret
        && (r.Kids.Length == 0 || result != null && r.Kids[0] is { Kids.Length: 0 } v && Norm(v.I.OpCode.Code) == CilCode.Ldloc && ReferenceEquals(Local(cb, v.I), result));

    static CilLocalVariable? RetLocal(Body t, Node ret) => ret.Kids is [{ } v] && Norm(v.I.OpCode.Code) == CilCode.Ldloc ? Local(t, v.I) : null;

    // the copy's temporaries are used nowhere else; parameter leaves are not written inside the copy; no EH boundary inside
    static string? CheckPlan(Plan plan, Body cb)
    {
        var inside = new HashSet<CilInstruction>(plan.Replace.Concat(plan.Delete), ReferenceEqualityComparer.Instance);
        var temps = plan.Match.C2T.Keys.Where(l => !ReferenceEquals(l, plan.Result)).ToHashSet(ReferenceEqualityComparer.Instance);
        foreach (var i in cb.Instrs)
        {
            if (inside.Contains(i)) continue;
            var code = Norm(i.OpCode.Code);
            if (code is CilCode.Ldloc or CilCode.Stloc or CilCode.Ldloca && Local(cb, i) is { } l && temps.Contains(l))
                return "copy temporary used outside the copy";
            if (code is CilCode.Ldloca && plan.Result != null && ReferenceEquals(Local(cb, i), plan.Result))
                return "result local has its address taken";
            foreach (var t in Targets(i))
                if (inside.Contains(t) && !ReferenceEquals(t, plan.Replace[0]) && !(cb.BlockOf.TryGetValue(t, out var tb) && ReferenceEquals(tb.Instrs[0], t)
                    && plan.Delete.Count == 0)) return $"jump into the copy (IL_{i.Offset:X4} -> IL_{t.Offset:X4})";
        }
        foreach (var eh in cb.Cil.ExceptionHandlers)
            foreach (var l in new[] { eh.TryStart, eh.TryEnd, eh.HandlerStart, eh.HandlerEnd, eh.FilterStart })
                if (l is CilInstructionLabel { Instruction: { } e } && inside.Contains(e)) return "exception-handler boundary inside the copy";
        // a parameter's caller local / argument written inside the copy would change the value the call sees
        foreach (var i in inside)
        {
            var code = Norm(i.OpCode.Code);
            if (code == CilCode.Stloc && Local(cb, i) is { } l
                && plan.Match.Values.Values.Any(v => Norm(v.I.OpCode.Code) == CilCode.Ldloc && ReferenceEquals(Local(cb, v.I), l)))
                return "parameter local written inside the copy";
            if (code == CilCode.Starg) return "caller argument written inside the copy";
        }
        var leafLocals = plan.Match.Values.Values.Concat(plan.Match.Refs.Values.Select(r => r.Leaf).OfType<Node>()).SelectMany(v => v.All())
            .Where(v => Norm(v.OpCode.Code) == CilCode.Ldloc).Select(v => Local(cb, v)).OfType<CilLocalVariable>()
            .Concat(plan.Match.Refs.Values.Where(r => r.Kind == LKind.Local).Select(r => (CilLocalVariable)r.Key!))
            .ToHashSet(ReferenceEqualityComparer.Instance);
        foreach (var i in inside)
            if (Norm(i.OpCode.Code) == CilCode.Stloc && Local(cb, i) is { } wl && leafLocals.Contains(wl) && plan.Match.Refs.Values.All(r => r.Kind != LKind.Local || !ReferenceEquals(r.Key, wl)))
                return "parameter local written inside the copy";
        foreach (var f in plan.Foreign)
        {
            if (Norm(f.I.OpCode.Code) != CilCode.Stloc || f.Kids.Length != 1 || f.Kids[0].All().Any(i => !PureOp(i)))
                return "interleaved caller statement is not pure (" + f.I.OpCode.Mnemonic + ")";
            foreach (var i in f.All())
                if (Norm(i.OpCode.Code) is CilCode.Ldloc or CilCode.Stloc && Local(cb, i) is { } fl
                    && (leafLocals.Contains(fl) || ReferenceEquals(fl, plan.Result) || plan.Match.C2T.ContainsKey(fl)))
                    return "interleaved caller statement touches the copy's values";
        }
        foreach (var p in plan.Template.Method.Parameters)
            if (!plan.Match.Values.ContainsKey(p) && !plan.Match.Refs.ContainsKey(p)) return "parameter " + p.Name + " unused by the copy (value unknown)";
        var tm = plan.Template.Method;
        if (!tm.IsStatic && !plan.Match.Values.ContainsKey(tm.Parameters.ThisParameter!))
        {
            // (gap-inline2) the target's body never reads `this`, so the copy behaves the same for any instance: in an instance method
            // of the target's own type (RunEvCmd's switch calling this.EvCmdX()) the call takes the caller's `this`
            if (cb.Method.IsStatic || !Derives(cb.Method.DeclaringType, tm.DeclaringType!)) return "this unused by the copy";
            plan.Match.Values[tm.Parameters.ThisParameter!] = new Node { I = new CilInstruction(CilOpCodes.Ldarg_0), Kids = [] };
        }
        if (plan.Template.TwinRisk && !(plan.Template.NoTwinOutside && !Within(cb.Method.DeclaringType, tm.DeclaringType!)))
            return "small target (" + plan.Template.TwinWhy + "): a copy here could be a hand-written twin";
        if (tm.IsVirtual && !tm.IsStatic && !ReceiverFits(plan, cb))
            return "receiver type does not fit the devirtualized target";
        if (plan.Result != null && !StackCompatible(plan.Result.VariableType, plan.Template.Method.Signature!.ReturnType) && !NeedsCast(plan))
            return "result local type " + plan.Result.VariableType.FullName + " vs " + plan.Template.Method.Signature!.ReturnType.FullName;
        if (!Accessible(plan.Template.Method, cb.Method)) return "target not accessible from the caller";
        return null;
    }

    static bool Within(TypeDefinition? t, TypeDefinition outer) { for (; t != null; t = t.DeclaringType) if (ReferenceEquals(t, outer)) return true; return false; }

    static bool Derives(TypeDefinition? t, TypeDefinition b)
    {
        for (var n = 0; t != null && n < 64; n++)
        {
            if (t.FullName == b.FullName) return true;
            try { t = t.BaseType is { } bt && t.DeclaringModule?.RuntimeContext is { } cx && bt.TryResolve(cx, out var bd) ? bd : null; } catch { return false; }
        }
        return false;
    }

    // a devirtualized target is called non-virtually (exactly the body the copy is): the receiver's static type must be the target's
    // declaring type or derive from it
    static bool ReceiverFits(Plan plan, Body cb)
    {
        var leaf = plan.Match.Values[plan.Template.Method.Parameters.ThisParameter!];
        TypeSignature? type = Norm(leaf.I.OpCode.Code) switch
        {
            CilCode.Ldloc => Local(cb, leaf.I)?.VariableType,
            CilCode.Ldarg when leaf.I.OpCode.Code == CilCode.Ldarg_0 && !cb.Method.IsStatic => cb.Method.DeclaringType!.ToTypeSignature(),
            CilCode.Ldarg => Param(cb, leaf.I)?.ParameterType,
            _ => null,
        };
        if (type == null || type.IsValueType) return false;
        try { return type.ToTypeDefOrRef() is { } r && cb.Method.DeclaringModule?.RuntimeContext is { } cx && r.TryResolve(cx, out var d) && Derives(d, plan.Template.Method.DeclaringType!); }
        catch { return false; }
    }

    // the target returns its own local of exactly the caller local's (reference) type - an iterator kickoff returns its state machine
    // as IEnumerator: castclass to that type never fails
    static bool NeedsCast(Plan plan)
    {
        if (plan.Result is not { } result || result.VariableType.IsValueType
            || StackCompatible(result.VariableType, plan.Template.Method.Signature!.ReturnType)) return false;
        var returned = plan.Template.Body.Blocks.Where(b => b.IsReturn).Select(b => RetLocal(plan.Template.Body, b.Last!)).ToList();
        return returned.Count > 0 && returned.All(l => l != null && plan.Match.T2C.TryGetValue(l, out var c) && ReferenceEquals(c, result)
            && l.VariableType.FullName == result.VariableType.FullName);
    }

    static bool PureOp(CilInstruction i) => Norm(i.OpCode.Code) is CilCode.Ldloc or CilCode.Ldarg or CilCode.Ldc_I4 or CilCode.Ldc_I8
        or CilCode.Ldc_R4 or CilCode.Ldc_R8 or CilCode.Ldnull or CilCode.Add or CilCode.Sub or CilCode.Mul or CilCode.And or CilCode.Or
        or CilCode.Xor or CilCode.Shl or CilCode.Shr or CilCode.Shr_Un or CilCode.Neg or CilCode.Not or CilCode.Ceq or CilCode.Cgt
        or CilCode.Cgt_Un or CilCode.Clt or CilCode.Clt_Un or CilCode.Conv_I1 or CilCode.Conv_I2 or CilCode.Conv_I4 or CilCode.Conv_I8
        or CilCode.Conv_U1 or CilCode.Conv_U2 or CilCode.Conv_U4 or CilCode.Conv_U8 or CilCode.Conv_R4 or CilCode.Conv_R8 or CilCode.Conv_R_Un
        or CilCode.Conv_I or CilCode.Conv_U;

    static readonly HashSet<string> Int32Stack = ["System.Boolean", "System.Byte", "System.SByte", "System.Int16", "System.UInt16", "System.Char", "System.Int32", "System.UInt32"];

    static bool StackCompatible(TypeSignature a, TypeSignature b)
    {
        if (a.FullName == b.FullName) return true;
        string Under(TypeSignature t) => t.ContextModule?.RuntimeContext is { } cx && t.ToTypeDefOrRef().TryResolve(cx, out var e) && e.IsEnum
            && e.GetEnumUnderlyingType() is { } u ? u.FullName : t.FullName;
        try { return Int32Stack.Contains(Under(a)) && Int32Stack.Contains(Under(b)) || Under(a) == Under(b); } catch { return false; }
    }

    static bool Accessible(MethodDefinition target, MethodDefinition caller)
    {
        var tt = target.DeclaringType!; var ct = caller.DeclaringType!;
        var sameModule = ReferenceEquals(target.DeclaringModule, caller.DeclaringModule);
        // the declaring type chain must be visible
        for (var t = tt; t != null; t = t.DeclaringType)
        {
            if (Within(ct, t)) break;
            // a nested private type is visible inside its declaring type (a display class from the method that owns it)
            if (t.IsNestedPrivate && !(t.DeclaringType is { } owner && Within(ct, owner)) || (t.IsNotPublic || t.IsNestedAssembly) && !sameModule) return false;
        }
        if (target.IsPublic) return true;
        if (Within(ct, tt)) return true;
        if (target.IsPrivate) return false;
        if ((target.IsAssembly || target.IsFamilyOrAssembly) && sameModule) return true;
        if (target.IsFamily || target.IsFamilyOrAssembly) return Derives(ct, tt) && (target.IsStatic || false);
        return false;
    }

    // ---------- rewriting ----------

    static void Apply(Plan plan, Body cb)
    {
        var cil = cb.Cil;
        var module = cb.Method.DeclaringModule!;
        var target = plan.Template.Method;
        var seq = new List<CilInstruction>();
        foreach (var p in target.Parameters.ThisParameter is { } th && !target.IsStatic ? target.Parameters.Prepend(th) : target.Parameters)
        {
            if (plan.Match.Values.TryGetValue(p, out var leaf)) { seq.Add(new CilInstruction(leaf.I.OpCode, leaf.I.Operand)); continue; }
            var lv = plan.Match.Refs[p];
            switch (lv.Kind)
            {
                case LKind.Local: seq.Add(new CilInstruction(CilOpCodes.Ldloca, (CilLocalVariable)lv.Key!)); break;
                case LKind.Arg: seq.Add(new CilInstruction(CilOpCodes.Ldarga, (Parameter)lv.Key!)); break;
                case LKind.Field:
                {
                    var load = plan.Replace.Concat(plan.Delete).First(i => Norm(i.OpCode.Code) is CilCode.Ldfld or CilCode.Stfld or CilCode.Ldflda
                        && i.Operand is IMemberDescriptor f && f.FullName == (string)lv.Key!);
                    foreach (var o in lv.Leaf!.All()) seq.Add(new CilInstruction(o.OpCode, o.Operand));
                    seq.Add(new CilInstruction(CilOpCodes.Ldflda, load.Operand));
                    break;
                }
                case LKind.Static:
                {
                    var load = plan.Replace.Concat(plan.Delete).First(i => Norm(i.OpCode.Code) is CilCode.Ldsfld or CilCode.Stsfld or CilCode.Ldsflda
                        && i.Operand is IMemberDescriptor f && f.FullName == (string)lv.Key!);
                    seq.Add(new CilInstruction(CilOpCodes.Ldsflda, load.Operand));
                    break;
                }
                case LKind.Const:
                {
                    var type = ((ByReferenceTypeSignature)p.ParameterType).BaseType;
                    var temp = new CilLocalVariable(module.DefaultImporter.ImportTypeSignature(type));
                    cil.LocalVariables.Add(temp);
                    seq.Add(new CilInstruction(lv.Leaf!.I.OpCode, lv.Leaf.I.Operand));
                    seq.Add(new CilInstruction(CilOpCodes.Stloc, temp));
                    seq.Add(new CilInstruction(CilOpCodes.Ldloca, temp));
                    break;
                }
            }
        }
        seq.Add(new CilInstruction(CilOpCodes.Call, (object)module.DefaultImporter.ImportMethod((IMethodDefOrRef)target)));
        if (plan.Fused)
        {
            if (plan.FusedTrue != null && plan.FusedFalse != null && !ReferenceEquals(plan.FusedTrue, plan.FusedFalse))
            {
                seq.Add(new CilInstruction(CilOpCodes.Brtrue, plan.FusedTrue.Instrs[0].CreateLabel()));
                seq.Add(new CilInstruction(CilOpCodes.Br, plan.FusedFalse.Instrs[0].CreateLabel()));
            }
            else
            {
                seq.Add(new CilInstruction(CilOpCodes.Pop));
                seq.Add(new CilInstruction(CilOpCodes.Br, (plan.FusedTrue ?? plan.FusedFalse)!.Instrs[0].CreateLabel()));
            }
        }
        else if (plan.Tail) seq.Add(new CilInstruction(CilOpCodes.Ret));
        else
        {
            if (plan.Result != null && NeedsCast(plan))
                seq.Add(new CilInstruction(CilOpCodes.Castclass, module.DefaultImporter.ImportType(plan.Result.VariableType.ToTypeDefOrRef())));
            if (plan.Result != null) seq.Add(new CilInstruction(CilOpCodes.Stloc, plan.Result));
            else if (target.Signature!.ReturnsValue) seq.Add(new CilInstruction(CilOpCodes.Pop));
            if (plan.Continuation != null) seq.Add(new CilInstruction(CilOpCodes.Br, plan.Continuation.Instrs[0].CreateLabel()));
            else if (plan.ContinueAt != null) seq.Add(new CilInstruction(CilOpCodes.Br, plan.ContinueAt.CreateLabel()));
        }
        var instrs = cil.Instructions;
        var first = plan.Anchor ?? plan.Replace[0];
        var removed = new HashSet<CilInstruction>(plan.Replace.Concat(plan.Delete).Where(i => !ReferenceEquals(i, first)), ReferenceEqualityComparer.Instance);
        // a removed instruction a surviving branch or handler still names becomes a nop (the label stays valid, the flow falls on)
        var named = new HashSet<CilInstruction>(ReferenceEqualityComparer.Instance);
        // (the anchor's own old operand does not count: the anchor is rewritten)
        foreach (var i in instrs) if (!removed.Contains(i) && !ReferenceEquals(i, first)) foreach (var t in Targets(i)) named.Add(t);
        foreach (var eh in cil.ExceptionHandlers)
            foreach (var l in new[] { eh.TryStart, eh.TryEnd, eh.HandlerStart, eh.HandlerEnd, eh.FilterStart })
                if (l is CilInstructionLabel { Instruction: { } e }) named.Add(e);
        first.ReplaceWith(seq[0].OpCode, seq[0].Operand);
        for (var n = instrs.Count - 1; n >= 0; n--)
            if (removed.Contains(instrs[n]))
            {
                if (named.Contains(instrs[n])) instrs[n].ReplaceWithNop();
                else instrs.RemoveAt(n);
            }
        var at = RefIndexOf(instrs, first);
        for (var k = 1; k < seq.Count; k++) instrs.Insert(at + k, seq[k]);
    }

    // ---------- driver ----------

    public static List<Found> Run(IEnumerable<ModuleDefinition> modules, HashSet<string> targetKeys, bool applyWhole, Action<string>? log = null)
    {
        var found = new List<Found>();
        var all = modules.SelectMany(m => m.GetAllTypes()).SelectMany(t => t.Methods).Where(m => m.CilMethodBody != null).ToList();
        var templates = new List<Template>();
        var seen = new HashSet<string>();
        foreach (var m in all)
        {
            var key = KeyOf(m);
            if (!targetKeys.Contains(key)) continue;
            seen.Add(key);
            var (tp, why) = MakeTemplate(m);
            if (tp == null) found.Add(new(key, "-", "no-template", why, -1));
            else templates.Add(tp);
        }
        foreach (var k in targetKeys.Where(k => !seen.Contains(k))) found.Add(new(k, "-", "no-template", "not generated", -1));
        templates.Sort((a, b) => b.Size.CompareTo(a.Size));
        log?.Invoke($"inline lift: {templates.Count} templates of {targetKeys.Count} targets");
        var lifted = 0;
        foreach (var caller in all)
        {
            var members = MembersOfMethod(caller);
            var candidates = templates.Where(t => !ReferenceEquals(t.Method, caller) && t.Members.IsSubsetOf(members)).ToList();
            if (candidates.Count == 0) continue;
            var callerKey = KeyOf(caller);
            var refusedHere = new Dictionary<string, (string Why, int Depth)>();
            var refusedAt = new Dictionary<string, string>();
            for (var round = 0; round < 32; round++)
            {
                var body = Parse(caller);
                if (body == null || IsFailureStub(body)) break;
                Plan? best = null;
                foreach (var tp in candidates)
                {
                    var ctx = new Ctx(tp.Body, body);
                    foreach (var block in body.Blocks)
                    {
                        for (var s = 0; s < (tp.Straight != null ? block.Stmts : block.CStmts).Count && best == null; s++)
                        {
                            ctx.M = new Match();
                            var plan = tp.Straight != null ? MatchStraight(tp, body, block, s, ctx) : MatchRegion(tp, body, block, s, ctx);
                            if (Trace != null && callerKey.Contains(Trace) && ctx.M.Depth > 3)
                                log?.Invoke($"trace {tp.Key} in {callerKey} block {block.Index} start {s}: {(plan == null ? ctx.M.Why : "plan")} depth {ctx.M.Depth} at T IL_{ctx.M.TAt:X4} C IL_{ctx.M.CAt:X4}");
                            if (plan == null)
                            {
                                // remember the deepest partial copy (a refused copy, not a random first-statement miss)
                                // (a pure-arithmetic target starts like any arithmetic: only deep partial copies are worth a row)
                                if (ctx.M.Depth >= (MinDepth ?? (tp.Members.Count == 0 ? 64 : 6)) && (!refusedHere.TryGetValue(tp.Key, out var r) || r.Depth < ctx.M.Depth))
                                    { refusedHere[tp.Key] = (ctx.M.Why, ctx.M.Depth); refusedAt[tp.Key] = $" [template IL_{ctx.M.TAt:X4} / caller IL_{ctx.M.CAt:X4}]"; }
                                continue;
                            }
                            var why = CheckPlan(plan, body);
                            if (why == null && plan.Whole && !applyWhole) why = "whole caller body (wrapper or twin; CPP2IL_INLINE_LIFT_WHOLE=1 lifts it)";
                            if (why == null && Excluded.Value.Contains(tp.Key + "\t" + callerKey)) why = "excluded (CPP2IL_INLINE_LIFT_EXCLUDE: a hand-written twin, not an inlined call)";
                            if (why != null) { refusedHere[tp.Key] = (why, int.MaxValue); continue; }
                            best = plan;
                        }
                        if (best != null) break;
                    }
                    if (best != null) break;
                }
                if (best == null) break;
                var offset = best.Replace[0].Offset;
                var saved = body.Cil.Instructions.Select(i => (I: i, Op: i.OpCode, Operand: i.Operand)).ToList();
                var savedLocals = body.Cil.LocalVariables.Count;
                Apply(best, body);
                // the rewritten body must still parse (balanced stack per block) and never fall off its end; else restore it
                var lastOp = body.Cil.Instructions.Count > 0 ? body.Cil.Instructions[^1].OpCode.FlowControl : CilFlowControl.Next;
                // (orchestrator, round 246) and its MaxStack recomputed: the call can need a deeper stack than the copy it replaced
                // (bd245: XMenuTop.Close kept 2 where 4 were needed -> InvalidProgramException under graft patch)
                if (Parse(caller) == null || lastOp is not (CilFlowControl.Branch or CilFlowControl.Return or CilFlowControl.Throw)
                    || !RecomputeStack(body.Cil))
                {
                    body.Cil.Instructions.Clear();
                    foreach (var (i, op, operand) in saved) { i.ReplaceWith(op, operand); body.Cil.Instructions.Add(i); }
                    while (body.Cil.LocalVariables.Count > savedLocals) body.Cil.LocalVariables.RemoveAt(body.Cil.LocalVariables.Count - 1);
                    found.Add(new(best.Template.Key, callerKey, "refused", "rewrite failed validation (restored)", offset));
                    candidates.Remove(best.Template);
                    continue;
                }
                body.Cil.Instructions.CalculateOffsets();
                refusedHere.Remove(best.Template.Key);
                found.Add(new(best.Template.Key, callerKey, best.Whole ? "lifted-whole" : "lifted",
                    (best.Fused ? "fused branch" : best.Tail ? "tail" : best.Result != null ? "value" : "void") + (best.Template.Body.Blocks.Count > 1 ? $" region {best.Template.Body.Blocks.Count} blocks" : ""), offset));
                lifted++;
            }
            foreach (var (k, (why, depth)) in refusedHere) found.Add(new(k, callerKey, "refused", why + (depth == int.MaxValue ? "" : $" (partial copy, depth {depth})" + refusedAt.GetValueOrDefault(k, "")), -1));
        }
        log?.Invoke($"inline lift: {lifted} copies lifted");
        return found;
    }

    static bool RecomputeStack(CilMethodBody cil)
    {
        cil.Instructions.CalculateOffsets();
        return IlGenerator.TryFinalizeMaxStack(cil);
    }

    static HashSet<string> MembersOfMethod(MethodDefinition m) => m.CilMethodBody!.Instructions.Select(i => i.Operand)
        .Where(o => o is IMethodDescriptor or IFieldDescriptor).Cast<IMemberDescriptor>().Select(d => d.FullName).ToHashSet();

    // CPP2IL_INLINE_LIFT_EXCLUDE=<file>: "target<TAB>caller" pairs the edit layer found to be hand-written twins (equal code, no call in
    // the source) - the binary cannot tell them from an inlined call, so the lift there would make the target's hook apply too
    static readonly Lazy<HashSet<string>> Excluded = new(() =>
        Environment.GetEnvironmentVariable("CPP2IL_INLINE_LIFT_EXCLUDE") is { Length: > 0 } path && File.Exists(path)
            ? File.ReadLines(path).Where(l => !l.StartsWith('#')).Select(l => l.Split('\t')).Where(f => f.Length >= 2)
                .Select(f => f[0].Trim() + "\t" + f[1].Trim()).ToHashSet()
            : []);

    public static HashSet<string>? TargetsFromEnvironment()
        => Environment.GetEnvironmentVariable("CPP2IL_INLINE_TARGETS") is { Length: > 0 } path && File.Exists(path)
            ? File.ReadLines(path).Select(l => l.Split('\t')[0].Trim()).Where(l => l.Length > 0 && !l.StartsWith('#')).ToHashSet()
            : null;

    public static void WriteReport(string path, List<Found> found)
    {
        using var w = new StreamWriter(path);
        w.WriteLine("target\tcaller\tstatus\tdetail\tIL offset");
        foreach (var f in found.OrderBy(f => f.TargetKey).ThenBy(f => f.CallerKey))
            w.WriteLine($"{f.TargetKey}\t{f.CallerKey}\t{f.Status}\t{f.Detail}\t{(f.Offset >= 0 ? $"IL_{f.Offset:X4}" : "-")}");
    }
}
