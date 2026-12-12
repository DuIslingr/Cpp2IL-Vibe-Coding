using System;
using System.Collections.Generic;
using System.Linq;
using System.Security.Cryptography;
using System.Collections.Concurrent;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// Recognized offsets are the inspected Unity 2018.4 ARM64 profile.
// Rewrites require an additional null bypass and hash-proven exception transport.
public static class InlineClassCastRecovery
{
    public record Match(Block Depth, Block Ancestor, Block Failure, Block Success,
                        IOperand Object, TypeAnalysisContext Target);

    // Complete native helper body inspected with Ghidra in the matching unpacked image.
    // Fingerprint, not an address/name heuristic: unrelated builds remain unsupported.
    private const string MessageBuilderHash = "d8069611fda0fda396f673b72c5b87b3d1a03cd2615a82b260da93466875bf4f";
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, ConcurrentDictionary<ulong, bool>> Helpers = new();

    internal static bool IsMessageBuilder(MethodAnalysisContext method, ulong address)
        => Helpers.GetValue(method.AppContext, _ => new()).GetOrAdd(address, candidate =>
        {
            try
            {
                var binary = method.AppContext.Binary;
                var offset = checked((int)binary.MapVirtualAddressToRaw(candidate));
                var content = binary.GetRawBinaryContent();
                if (offset < 0 || offset > content.Length - 0xB8) return false;
                using var sha = Cpp2IL.Core.Utils.ManagedSha256.Create();
                var hash = sha.ComputeHash(content.Slice(offset, 0xB8).ToArray());
                return string.Concat(hash.Select(b => b.ToString("x2"))) == MessageBuilderHash;
            }
            catch (Exception) { return false; }
        });

    private static IOperand Resolve(IOperand value, IReadOnlyDictionary<LocalVariable, Instruction> defs)
    {
        var seen = new HashSet<LocalVariable>();
        while (value is LocalVariable local && seen.Add(local) && defs.TryGetValue(local, out var instruction)
               && instruction is { OpCode: OpCode.Move, Operands: [_, var source] }) value = source;
        return value;
    }

    internal static bool HasNullBypass(Match match, IReadOnlyDictionary<LocalVariable, Instruction> defs)
    {
        if (match.Depth.Predecessors.Count != 1) return false;
        var guard = match.Depth.Predecessors[0];
        if (guard.Successors.Count != 2 || guard.Instructions.LastOrDefault() is not
            { OpCode: OpCode.ConditionalJump, Operands: [Block target, var condition] }) return false;
        if (!guard.Successors.Contains(target)) return false;
        var inverted = false;
        var seen = new HashSet<LocalVariable>();
        condition = Resolve(condition, defs);
        while (condition is LocalVariable flag && seen.Add(flag) && defs.TryGetValue(flag, out var definition))
        {
            if (definition is { OpCode: OpCode.Not, Operands: [_, LocalVariable operand] }
                && flag.Type?.FullName == "System.Boolean" && operand.Type?.FullName == "System.Boolean")
            { inverted = !inverted; condition = Resolve(operand, defs); continue; }
            if (definition.Operands is not [_, var first, var second]
                || definition.OpCode is not (OpCode.CheckEqual or OpCode.CheckNotEqual)) return false;
            var obj = Resolve(match.Object, defs);
            var comparesNull = (Resolve(first, defs) is Immediate { Value: 0 } && ReferenceEquals(Resolve(second, defs), obj))
                || (Resolve(second, defs) is Immediate { Value: 0 } && ReferenceEquals(Resolve(first, defs), obj));
            var jumpsOnNull = (definition.OpCode == OpCode.CheckEqual) != inverted;
            return comparesNull && (jumpsOnNull != ReferenceEquals(target, match.Depth));
        }
        return false;
    }

    // A previous explicit cast proves type membership, NOT non-nullness.
    // Repeated native checks can omit their own null predecessor only when
    // the original input's actual throwing null guard dominates this check.
    internal static bool HasDominatingNonNullCast(MethodAnalysisContext method, Match match,
        IReadOnlyDictionary<LocalVariable, Instruction> defs)
    {
        var cfg = method.ControlFlowGraph!;
        if (Resolve(match.Object, defs) is not LocalVariable source
            || !defs.TryGetValue(source, out var cast)
            || cast is not { OpCode: OpCode.CastClass, Operands: [_, TypeAnalysisContext actual, LocalVariable input] }
            || !TrivialConstructorRecovery.SameType(actual, match.Target)
            || !InlineClassTestRecovery.StableSource(method, source, match.Depth)
            || !InlineClassTestRecovery.StableSource(method, input, match.Depth)
            || match.Depth.Instructions.Count == 0
            || !ForwardNullCheckRecovery.DefinitionDominates(cfg, cast, match.Depth.Instructions[0])) return false;
        var dominance = new DominatorInfo(cfg);
        foreach (var guard in cfg.Blocks)
        {
            if (guard.Successors.Count != 2 || guard.Successors.Distinct().Count() != 2
                || !dominance.Dominates(guard, match.Depth)
                || guard.Instructions.LastOrDefault() is not
                    { OpCode: OpCode.ConditionalJump, Operands: [Block branch, LocalVariable flag] }
                || !guard.Successors.Contains(branch) || !defs.TryGetValue(flag, out var predicate)
                || !guard.Instructions.Contains(predicate)
                || predicate is not { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual,
                    Operands: [_, var value, Immediate { Value: 0 }] }
                || !ReferenceEquals(Resolve(value, defs), Resolve(input, defs))) continue;
            // No clobber or extra operation between this predicate and branch.
            var at = guard.Instructions.IndexOf(predicate);
            if (guard.Instructions.Skip(at + 1).SkipLast(1).Any(i => i.OpCode != OpCode.Nop)) continue;
            var other = guard.Successors.Single(b => !ReferenceEquals(b, branch));
            var nullExit = predicate.OpCode == OpCode.CheckEqual ? branch : other;
            var nonNull = ReferenceEquals(nullExit, branch) ? other : branch;
            if (!dominance.Dominates(nonNull, match.Depth)
                || nullExit.Instructions.Where(i => i.OpCode != OpCode.Nop).ToArray() is not
                    [Instruction { OpCode: OpCode.Throw, Operands: [TypeAnalysisContext { FullName: "System.NullReferenceException" }] }]
                || nullExit.Successors.Count != 1 || !ReferenceEquals(nullExit.Successors[0], cfg.ExitBlock)) continue;
            return true;
        }
        return false;
    }

    private static HashSet<Block>? ExceptionTransport(MethodAnalysisContext method, Match match,
        IReadOnlyDictionary<LocalVariable, Instruction> defs)
    {
        if (match.Failure.Predecessors.Count != 2 || !match.Failure.Predecessors.Contains(match.Depth)
            || !match.Failure.Predecessors.Contains(match.Ancestor)) return null;
        var region = new HashSet<Block>();
        var current = match.Failure;
        LocalVariable? exception = null;
        var builderSeen = false;
        while (region.Add(current))
        {
            foreach (var instruction in current.Instructions)
            {
                if (instruction.OpCode == OpCode.Nop) continue;
                if (instruction is { OpCode: OpCode.Move, Destination: LocalVariable }) continue;
                if (!builderSeen && instruction is
                    { OpCode: OpCode.Call, Operands: [Immediate address, _, var name, var target, ..] }
                    && address.Value >= 0 && IsMessageBuilder(method, (ulong)address.Value)
                    && Resolve(name, defs) is MemoryOperand { Addend: 0x40, Index: null, Scale: 0, Base: { } klass }
                    && Resolve(klass, defs) is MemoryOperand { Addend: 0, Index: null, Scale: 0, Base: { } obj }
                    && ReferenceEquals(Resolve(obj, defs), Resolve(match.Object, defs))
                    && ReferenceEquals(Resolve(target, defs), match.Target))
                { builderSeen = true; continue; }
                if (builderSeen && exception == null && instruction is
                    { OpCode: OpCode.Newobj, Operands: [LocalVariable created, TypeAnalysisContext type] }
                    && type.FullName == "System.InvalidCastException") { exception = created; continue; }
                if (instruction is { OpCode: OpCode.Throw, Operands: [var thrown] }
                    && exception != null && ReferenceEquals(Resolve(thrown, defs), exception)
                    && ReferenceEquals(instruction, current.Instructions.Last())
                    && current.Successors.Count == 1 && ReferenceEquals(current.Successors[0], method.ControlFlowGraph!.ExitBlock))
                    return region;
                // Includes calls, stores, branches, explicit messages and cleanup: never erase them.
                return null;
            }
            if (current.Successors.Count != 1) return null;
            var next = current.Successors[0];
            if (next.Predecessors.Count != 1 || !ReferenceEquals(next.Predecessors[0], current)) return null;
            current = next;
        }
        return null;
    }

    internal static IOperand Replace(IOperand operand, LocalVariable source, LocalVariable result) => operand switch
    {
        LocalVariable local when ReferenceEquals(local, source) => result,
        MemoryOperand memory => new MemoryOperand(memory.Base == null ? null : Replace(memory.Base, source, result),
            memory.Index == null ? null : Replace(memory.Index, source, result), memory.Addend, memory.Scale),
        FieldReference field => new FieldReference(field.Field,
            ReferenceEquals(field.Local, source) ? result : field.Local, field.Offset)
            { Parent = field.Parent == null ? null : (FieldReference)Replace(field.Parent, source, result) },
        AddressOf address => new AddressOf(Replace(address.Target, source, result)),
        ArrayAccess access => new ArrayAccess(ReferenceEquals(access.Array, source) ? result : access.Array, Replace(access.Index, source, result)),
        ArrayLength length => new ArrayLength(ReferenceEquals(length.Array, source) ? result : length.Array),
        _ => operand
    };

    private static bool Contains(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable candidate => ReferenceEquals(candidate, local),
        MemoryOperand memory => (memory.Base != null && Contains(memory.Base, local))
            || (memory.Index != null && Contains(memory.Index, local)),
        FieldReference field => ReferenceEquals(field.Local, local) || (field.Parent != null && Contains(field.Parent, local)),
        AddressOf address => Contains(address.Target, local),
        ArrayAccess access => ReferenceEquals(access.Array, local) || Contains(access.Index, local),
        ArrayLength length => ReferenceEquals(length.Array, local),
        _ => false
    };

    // SSA destruction can place the SAME reference copy on both the null guard
    // and ancestor edge. Removing the ancestor must not discard that value.
    // Accept only copies of this proven cast input, with every surviving read
    // dominated by success. This is not general local-type inference.
    internal static bool CanPreserveSuccessCopy(MethodAnalysisContext method, Match match,
        Block insertion, HashSet<Block> removed, HashSet<Block> successOnly,
        LocalVariable source, LocalVariable alias, IReadOnlyDictionary<LocalVariable, Instruction> defs)
    {
        if (ReferenceEquals(alias, source) || method.ParameterLocals.Contains(alias)
            || alias.Type is { IsValueType: true }
            || alias.Type is PointerTypeAnalysisContext or ByRefTypeAnalysisContext or RuntimeClassTypeAnalysisContext
            || method.ControlFlowGraph is not { } cfg) return false;
        if (cfg.Instructions.Any(i => i.ImplicitDefinition is { } clobbered
            && clobbered.Number == alias.Register.Number && clobbered.Name == alias.Register.Name)) return false;
        var writes = cfg.Blocks.SelectMany(b => b.Instructions.Select(i => (Block: b, Instruction: i)))
            .Where(p => ReferenceEquals(p.Instruction.Destination, alias)).ToArray();
        if (writes.Length is < 1 or > 2 || !writes.Any(p => ReferenceEquals(p.Block, match.Ancestor))
            || writes.Any(p => !ReferenceEquals(p.Block, match.Ancestor) && !ReferenceEquals(p.Block, insertion)
                || p.Instruction is not { OpCode: OpCode.Move, Operands: [_, LocalVariable input] }
                || !ReferenceEquals(Resolve(input, defs), source)
                || p.Instruction.NativeRegisterCopySize is not (0 or 8)
                || p.Instruction.NativeRegisterCopySize == 0 && p.Instruction.Index != -1)) return false;
        foreach (var block in cfg.Blocks.Where(b => !removed.Contains(b)))
            foreach (var instruction in block.Instructions)
                foreach (var operand in instruction.Operands)
                    if (!(operand is LocalVariable && ReferenceEquals(operand, instruction.Destination))
                        && Contains(operand, alias)
                        && (!successOnly.Contains(block) || instruction.OpCode == OpCode.Phi
                            || TakesAddress(operand, alias))) return false;
        return true;
    }

    private static bool TakesAddress(IOperand operand, LocalVariable local) => operand switch
    {
        AddressOf address => Contains(address.Target, local),
        MemoryOperand memory => memory.Base != null && TakesAddress(memory.Base, local)
            || memory.Index != null && TakesAddress(memory.Index, local),
        _ => false
    };

    public static int Run(MethodAnalysisContext method)
    {
        if (!RuntimeMetadataLayout.IsVerifiedProfile(method.AppContext.UnityVersion)
            || method.AppContext.Binary.PointerSizeBytes != 8 || method.ControlFlowGraph == null) return 0;
        var cfg = method.ControlFlowGraph;
        DeadCodeEliminator.Run(cfg);
        var trace = Environment.GetEnvironmentVariable("CPP2IL_TRACE_CAST_RVA") == method.UnderlyingPointer.ToString("X");
        if (trace) foreach (var block in cfg.Blocks) Console.WriteLine("CAST_STAGE " + block);
        var changes = 0;
        // (BDSP 2026-12-02) the single-definition map changes only with a rewrite: build it once and after each rewrite, not
        // once per block (quadratic on huge methods)
        Dictionary<LocalVariable, Instruction>? defs = null;
        foreach (var depth in cfg.Blocks.ToArray())
        {
            if (!cfg.Blocks.Contains(depth)) continue;
            defs ??= cfg.Blocks.SelectMany(b => b.Instructions).Where(i => i.Destination is LocalVariable)
                .GroupBy(i => (LocalVariable)i.Destination!).Where(g => g.Count() == 1).ToDictionary(g => g.Key, g => g.Single());
            var match = TryMatch(depth, defs, RuntimeMetadataLayout.HierarchyDepthOf(method));
            if (trace && match != null) Console.WriteLine($"CAST_MATCH {depth.ID} null={HasNullBypass(match, defs)} successPreds={match.Success.Predecessors.Count}");
            if (match?.Object is not LocalVariable source
                || !(defs.ContainsKey(source) || method.ParameterLocals.Contains(source)
                    && source.Type is {IsValueType:false}
                    && source.Type is not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext or RuntimeClassTypeAnalysisContext)
                    && method.AppContext.InstructionSet is Cpp2IL.Core.InstructionSets.NewArmV8InstructionSet
                    && InlineClassTestRecovery.PureKernel(match, RuntimeMetadataLayout.HierarchyDepthOf(method)))
                || !(HasNullBypass(match, defs) || InlineClassTestRecovery.PureKernel(match, RuntimeMetadataLayout.HierarchyDepthOf(method))
                    && (HasDominatingNonNullCast(method, match, defs)
                        || DominatingReferenceGuardProof.NonNullAt(method,source,match.Depth)))
                || match.Success.Instructions.Any(i => i.OpCode == OpCode.Phi)) continue;
            var insertion=InlineClassTestRecovery.CheckInsertionBlock(method,match,source);
            if(insertion==null)continue;
            var transport = ExceptionTransport(method, match, defs);
            if (trace) Console.WriteLine($"CAST_TRANSPORT {depth.ID} proven={transport != null}");
            if (transport == null) continue;
            // Only substitute uses on paths dominated by success; null bypasses and other phi inputs stay unchanged.
            var bypassReachable = new HashSet<Block>();
            var queue = new Queue<Block>(); queue.Enqueue(cfg.EntryBlock);
            while (queue.Count != 0)
            {
                var block = queue.Dequeue();
                if (ReferenceEquals(block, match.Success) || !bypassReachable.Add(block)) continue;
                foreach (var successor in block.Successors) queue.Enqueue(successor);
            }
            var successOnly = cfg.Blocks.Where(b => !bypassReachable.Contains(b)).ToHashSet();
            // Avoid losing SSA values whose definitions would disappear with the lookup/throw path.
            var removed = new HashSet<Block>(transport) { match.Ancestor };
            var locals = removed.SelectMany(b => b.Instructions).Select(i => i.Destination).OfType<LocalVariable>().ToHashSet();
            var aliases = new HashSet<LocalVariable>();
            var escapes = false;
            foreach (var local in locals)
            {
                if (!cfg.Blocks.Where(b => !removed.Contains(b)).SelectMany(b => b.Instructions)
                    .SelectMany(i => i.Operands)
                    .Any(o => Contains(o, local))) continue;
                if (!CanPreserveSuccessCopy(method, match, insertion, removed, successOnly, source, local, defs))
                { escapes = true; break; }
                aliases.Add(local);
            }
            if (escapes) continue;
            var result = new LocalVariable("cast_" + depth.ID, new Register(null, "cast_" + depth.ID), match.Target);
            method.Locals.Add(result);
            insertion.Instructions.Insert(insertion.Instructions.Count - 1,
                new Instruction(depth.Instructions.Last().Index, OpCode.CastClass, result, match.Target, source));
            depth.Instructions.Last().OpCode = OpCode.Jump;
            depth.Instructions.Last().SetOperands(match.Success);
            cfg.RemoveEdge(depth, match.Failure);
            cfg.RemoveEdge(depth, match.Ancestor);
            cfg.RemoveEdge(match.Ancestor, match.Success);
            depth.Successors.Add(match.Success); match.Success.Predecessors.Add(depth);
            cfg.RemoveUnreachableBlocks();
            foreach (var block in cfg.Blocks.Where(b => !bypassReachable.Contains(b)))
                foreach (var instruction in block.Instructions)
                    for (var i = 0; i < instruction.Operands.Count; i++)
                    {
                        if (instruction.Operands[i] is LocalVariable local && ReferenceEquals(local, instruction.Destination)) continue;
                        if (instruction.OpCode == OpCode.Phi && (i == 0 || bypassReachable.Contains(block.Predecessors[i - 1]))) continue;
                        instruction.SetOperand(i, Replace(instruction.Operands[i], source, result));
                        foreach (var alias in aliases)
                            instruction.SetOperand(i, Replace(instruction.Operands[i], alias, result));
                    }
            depth.CalculateBlockType();
            changes++;
            defs = null;
        }
        if (changes != 0)
        {
            // Cast-derived receiver types become known only in this late pass.
            // Resolve their native field offsets before IL emission, including
            // stores: an unresolved destination must never silently lose a write.
            MetadataResolver.ResolveFieldOffsets(method);
            DeadCodeEliminator.Run(cfg);
        }
        return changes;
    }

    // (BDSP fork) two blocks that do the same thing: identical instruction lists (same opcodes; operands the same local,
    // the same constant, the same type/method/block) and the same successors, no phis
    internal static bool SameTerminalBlock(Block a, Block b)
    {
        if (ReferenceEquals(a, b)) return true;
        // `return c` and `r = c; goto R` with R = `return r` (the shared return block) return the same constant
        if (ReturnedConstant(a) is { } ca && ReturnedConstant(b) is { } cb) return ca == cb;
        if (a.Instructions.Count != b.Instructions.Count || a.Instructions.Count is 0 or > 4
            || a.Successors.Count != b.Successors.Count || !a.Successors.SequenceEqual(b.Successors)) return false;
        for (var n = 0; n < a.Instructions.Count; n++)
        {
            var x = a.Instructions[n]; var y = b.Instructions[n];
            if (x.OpCode != y.OpCode || x.OpCode == OpCode.Phi || x.Operands.Count != y.Operands.Count) return false;
            for (var k = 0; k < x.Operands.Count; k++)
                if (!(ReferenceEquals(x.Operands[k], y.Operands[k])
                      || x.Operands[k] is Immediate i && y.Operands[k] is Immediate j && i.Value == j.Value)) return false;
        }
        return true;
    }

    private static long? ReturnedConstant(Block block)
    {
        var body = block.Instructions.Where(i => i.OpCode != OpCode.Nop).ToList();
        if (body is [{ OpCode: OpCode.Return, Operands: [Immediate direct] }]) return direct.Value;
        if (body.Count is < 1 or > 2 || body.Count == 2 && body[1].OpCode != OpCode.Jump
            || body[0] is not { OpCode: OpCode.Move, Operands: [LocalVariable r, Immediate c] }
            || block.Successors is not [var shared]) return null;
        var ret = shared.Instructions.Where(i => i.OpCode != OpCode.Nop).ToList();
        return ret is [{ OpCode: OpCode.Return, Operands: [LocalVariable returned] }] && ReferenceEquals(returned, r) ? c.Value : null;
    }

    internal static int IntegerWidth(TypeAnalysisContext type) => type.FullName switch
    {
        "System.Int32" or "System.UInt32" => 4,
        "System.Int64" or "System.UInt64" => 8,
        _ => 0
    };

    [System.ThreadStatic] internal static int MissLine;
    [System.ThreadStatic] internal static string? MissDetail;
    public static Match? TryMatch(Block depth, IReadOnlyDictionary<LocalVariable, Instruction> defs, long hierarchyDepth)
    {
        IOperand Resolve(IOperand value)
        {
            var seen=new HashSet<LocalVariable>();
            while (value is LocalVariable local && seen.Add(local)
                   && defs.TryGetValue(local,out var definition)
                   && definition is { OpCode: OpCode.Move, Operands: [_, var source] }) value=source;
            return value;
        }
        Instruction? Predicate(IOperand value, out bool inverted)
        {
            inverted=false;var seen=new HashSet<LocalVariable>();
            while (value is LocalVariable local && seen.Add(local) && defs.TryGetValue(local,out var definition))
            {
                if (definition is { OpCode: OpCode.Move, Operands: [_, var source] }) { value=source;continue; }
                if (definition is { OpCode: OpCode.Not, Operands: [_, LocalVariable operand] }
                    && local.Type?.FullName=="System.Boolean" && operand.Type?.FullName=="System.Boolean")
                { inverted=!inverted;value=operand;continue; }
                return definition;
            }
            { MissLine = 355; return null; }
        }
        // (gap-eh round 5) `add x8, x8, w11, uxtw #3`: the byte depth reaches the shift through integer narrowing/widening
        // copies (NumericConvert); a value 0..255 is the same in every integer width
        IOperand Widened(IOperand value)
        {
            for (var n = 0; n < 4 && value is LocalVariable local && defs.TryGetValue(local, out var convert)
                 && convert is { OpCode: OpCode.NumericConvert, Operands: [_, TypeAnalysisContext to, TypeAnalysisContext from, var source] }
                 && IntegerWidth(to) >= 4 && IntegerWidth(from) >= 4; n++)
                value = source;
            return value;
        }
        TypeAnalysisContext? Class(IOperand value) => value switch
        {
            LocalVariable { Type: RuntimeClassTypeAnalysisContext runtime } => runtime.RepresentedType,
            RuntimeClassTypeAnalysisContext runtime => runtime.RepresentedType,
            TypeAnalysisContext type when type is not (RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext) => type,
            _ => null
        };
        if (depth.Successors.Count!=2 || depth.Instructions.LastOrDefault() is not
            { OpCode: OpCode.ConditionalJump, Operands: [Block depthTarget, var condition] }) { MissLine = 365; return null; }
        if (!depth.Successors.Contains(depthTarget) || depth.Successors.Distinct().Count()!=2) { MissLine = 366; return null; }
        var comparison=Predicate(condition,out var inverted);
        if (comparison is not { OpCode:OpCode.CheckLess or OpCode.CheckGreaterOrEqual, Operands: [_, var first, var second] }) { MissLine = 368; return null; }
        var failure=(comparison.OpCode==OpCode.CheckLess)!=inverted ?depthTarget
            :depth.Successors.Single(b=>!ReferenceEquals(b,depthTarget));
        if (Resolve(first) is not MemoryOperand { Addend: var firstDepth, Index: null, Scale: 0, Base: { } sourceClass }
            || Resolve(second) is not MemoryOperand { Addend: var secondDepth, Index: null, Scale: 0, Base: { } targetClass }
            || firstDepth != hierarchyDepth || secondDepth != hierarchyDepth) { MissLine = 373; return null; }
        var target=Class(targetClass) ?? Class(Resolve(targetClass));
        if (target==null || target.IsValueType || target.IsInterface || Class(sourceClass)==null) { MissLine = 375; return null; }
        if (Resolve(sourceClass) is not MemoryOperand { Addend: 0, Index: null, Scale: 0, Base: { } sourceObject }) { MissLine = 376; return null; }
        var ancestor=depth.Successors.SingleOrDefault(b=>!ReferenceEquals(b,failure));
        // (BDSP fork) clang may tail-duplicate the failure block (`return null` twice): the ancestor's failure edge may
        // go to an instruction-for-instruction copy of the depth check's failure block
        var ancestorFailure=ancestor?.Successors.FirstOrDefault(b=>ReferenceEquals(b,failure))
            ?? ancestor?.Successors.FirstOrDefault(b=>!ReferenceEquals(b,ancestor) && SameTerminalBlock(b,failure));
        if (ancestor==null || ancestor.Predecessors.Count!=1 || !ReferenceEquals(ancestor.Predecessors[0],depth)
            || ancestor.Successors.Count!=2 || ancestorFailure==null)
        {
            MissLine = 383;
            if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_CLASSTEST") != null && ancestor != null)
                MissDetail = $"failure b{failure.ID} [{string.Join("; ", failure.Instructions.Take(3))}] -> {string.Join(",", failure.Successors.Select(b => "b" + b.ID))}"
                    + $" | ancestor b{ancestor.ID} preds {ancestor.Predecessors.Count} succs " + string.Join(" / ", ancestor.Successors.Select(b =>
                        $"b{b.ID} [{string.Join("; ", b.Instructions.Take(3))}] -> {string.Join(",", b.Successors.Select(x => "b" + x.ID))}"));
            return null;
        }
        if (ancestor.Instructions.LastOrDefault() is not
            { OpCode: OpCode.ConditionalJump, Operands: [Block ancestorTarget, var ancestorCondition] }
            || !ancestor.Successors.Contains(ancestorTarget) || ancestor.Successors.Distinct().Count()!=2) { MissLine = 386; return null; }
        var equality=Predicate(ancestorCondition,out inverted);
        if (equality is not {OpCode:OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var slot, var expected] }) { MissLine = 388; return null; }
        var success=(equality.OpCode==OpCode.CheckEqual)!=inverted ?ancestorTarget
            :ancestor.Successors.Single(b=>!ReferenceEquals(b,ancestorTarget));
        if(ReferenceEquals(success,failure) || ReferenceEquals(success,ancestorFailure)){ MissLine = 391; return null; }
        if(!ReferenceEquals(ancestor.Successors.Single(b=>!ReferenceEquals(b,success)),ancestorFailure)){ MissLine = 392; return null; }
        if (!ReferenceEquals(Class(expected) ?? Class(Resolve(expected)),target)) { MissLine = 393; return null; }
        if (Resolve(slot) is not MemoryOperand { Addend: -8, Index: null, Scale: 0, Base: LocalVariable address }
            || !defs.TryGetValue(address,out var add)
            || add is not { OpCode: OpCode.Add, Operands: [_, var table, LocalVariable index] }) { MissLine = 396; return null; }
        if (Resolve(table) is not MemoryOperand { Addend: 0xC8, Index: null, Scale: 0, Base: { } tableClass }
            || !ReferenceEquals(Resolve(tableClass),Resolve(sourceClass))) { MissLine = 398; return null; }
        if (!defs.TryGetValue(index,out var shift)
            || shift is not { OpCode: OpCode.ShiftLeft, Operands: [_, var targetDepth, Immediate { Value: 3 }] }
            || Resolve(Widened(targetDepth)) is not MemoryOperand { Addend: var shiftedDepth, Index: null, Scale: 0, Base: { } shiftedClass }
            || shiftedDepth != hierarchyDepth
            || !ReferenceEquals(Class(shiftedClass) ?? Class(Resolve(shiftedClass)),target)) { MissLine = 403; return null; }
        // Never classify a lookup with calls/stores/custom effects as an inline type test.
        if (ancestor.Instructions.Any(i=>i.OpCode is not (OpCode.Nop or OpCode.Move or OpCode.Add or OpCode.Subtract or OpCode.NumericConvert
            or OpCode.ShiftLeft or OpCode.Xor or OpCode.And or OpCode.Or or OpCode.Not
            or OpCode.CheckEqual or OpCode.CheckLess or OpCode.CheckGreater or OpCode.CheckNotEqual
            or OpCode.CheckLessOrEqual or OpCode.CheckGreaterOrEqual or OpCode.ConditionalJump))) { MissLine = 408; return null; }
        if (ancestor.Instructions.Any(i=>i.Destination is MemoryOperand or FieldReference)) { MissLine = 409; return null; }
        return new(depth,ancestor,failure,success,sourceObject,target);
    }
}
