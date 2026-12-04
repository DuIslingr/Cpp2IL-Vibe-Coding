using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL;
using LibCpp2IL.Elf;

namespace Cpp2IL.Core.Analysis;

// (gap-e2e) A select between metadata usages made on their GOT slots: `return x switch { A => "EQ", B => "LT", ... }` compiles to
// `adrp x20, page; ldr x20, [x20, #slot_k]` per arm and ONE `ldr x0, [x20]` where the arms meet (EvDataManager.ReEQType), so
// the load reads through a phi of different GOT slots, which no resolver names ("Unmanaged memory load: [slot]") - and
// PhiMemoryLoadRecovery does not move it onto the edges when an arm ends in a conditional branch. The slots hold constant
// pointers (the literal / class / MethodInfo variable each), so the value read through the phi is the phi of their values:
// when the pointer's whole web (phis and copies, in SSA) starts only at pointer-sized loads of GOT slots that hold metadata
// usages of ONE kind (all string literals, all classes, or all methods), and is used only by full-width loads at offset 0 and
// by its own phis / copies, each slot load becomes its resolved value and each load through the web a copy. Anything else -
// a slot of no usage, kinds mixed, another use of the pointer (an address passed on, an offset), a register clobbered
// implicitly - stays as it was.
public static class GotSelectValueRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var all = graph.Instructions.ToList();
        var definitions = all.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.ToList());
        var done = new HashSet<LocalVariable>();
        var count = 0;
        foreach (var consumer in all)
        {
            if (consumer is not { OpCode: OpCode.Move, NativeReadSize: 8, Operands: [LocalVariable, MemoryOperand { Base: LocalVariable pointer, Index: null, Scale: 0, Addend: 0 }] }
                || done.Contains(pointer) || !definitions.TryGetValue(pointer, out var pointerDefinitions)
                || pointerDefinitions is not [{ OpCode: OpCode.Phi or OpCode.Move }]) continue;
            // the web: every local the pointer is a phi / copy of, transitively; its leaves must all be GOT slot loads
            var web = new HashSet<LocalVariable>();
            var anchors = new List<Instruction>();
            // (gap-e2e) field addresses among the arms (`kind < 20 ? &row.msgN : &"" slot`: GetTrainerMsg's jump table of
            // row + 0x38..0x50 with the empty literal's GOT slot as the default)
            var fieldAnchors = new List<Instruction>();
            var pending = new Stack<LocalVariable>();
            pending.Push(pointer);
            var valid = true;
            while (pending.Count > 0 && valid)
            {
                var local = pending.Pop();
                if (!web.Add(local)) continue;
                if (web.Count > 256 || !definitions.TryGetValue(local, out var defs) || defs.Count != 1) { valid = false; break; }
                var definition = defs[0];
                if (definition is { OpCode: OpCode.Move, NativeReadSize: 8, Operands: [_, MemoryOperand { Base: null, Index: null, Scale: 0 }] })
                    anchors.Add(definition);
                else if (definition is { OpCode: OpCode.Add, Operands: [_, LocalVariable { Type: { IsValueType: false } rootType }, Immediate { Value: >= 0x10 and < 0x10000 }] }
                         && rootType is not (SzArrayTypeAnalysisContext or ByRefTypeAnalysisContext or PointerTypeAnalysisContext
                             or RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext))
                    fieldAnchors.Add(definition);
                // (gap-e2e) ... or an element field address (`items[i].Item5`: madd x8, i, #40, items; add x8, x8, #0x40): the read
                // moves to the add the same way; the array access resolution downstream names it, or the load stays a marker
                else if (definition is { OpCode: OpCode.Add, Operands: [_, LocalVariable { Type: null } elementBase, Immediate { Value: >= 0x20 and < 0x10000 }] }
                         && definitions.TryGetValue(elementBase, out var baseDefinitions) && baseDefinitions is [{ OpCode: OpCode.Add, Operands: [_, LocalVariable a1, LocalVariable a2] }]
                         && (a1.Type is SzArrayTypeAnalysisContext || a2.Type is SzArrayTypeAnalysisContext))
                    fieldAnchors.Add(definition);
                else if (definition is { OpCode: OpCode.Move, NativeReadSize: 0, Operands: [_, LocalVariable source] }
                         && (definition.NativeRegisterCopySize == 0 || definition.NativeRegisterCopySize == 8))
                    pending.Push(source);
                else if (definition.OpCode == OpCode.Phi && definition.Operands.Count >= 2 && definition.Operands.Skip(1).All(o => o is LocalVariable))
                    foreach (var input in definition.Operands.Skip(1)) pending.Push((LocalVariable)input);
                else valid = false;
            }
            foreach (var local in web) done.Add(local);
            if (!valid || anchors.Count + fieldAnchors.Count < 2 || anchors.Count == 0) continue;
            // the anchors' values: one kind, at least two different usages (one usage alone is MetadataResolver's own case)
            var values = new Dictionary<Instruction, IOperand>();
            foreach (var anchor in anchors)
            {
                if (Resolve(method, unchecked((ulong)((MemoryOperand)anchor.Operands[1]).Addend)) is not { } resolved) { valid = false; break; }
                values[anchor] = resolved;
            }
            // (string literals and classes; MethodInfo selects are MetadataSelectTailDuplication's, before SSA)
            if (!valid || values.Values.Select(Kind).Distinct().ToList() is not [1 or 2]
                || anchors.Select(a => ((MemoryOperand)a.Operands[1]).Addend).Distinct().Count() + fieldAnchors.Count < 2) continue;
            // field addresses only as string-literal alternatives (the field read then has the literal's type to agree with)
            if (fieldAnchors.Count > 0 && values.Values.Any(v => v is not StringLiteral)) continue;
            // no implicit clobber of a web register (a call result landing in it)
            if (all.Any(i => i.ImplicitDefinition is { } clobbered && web.Any(l => l.Register.Number == clobbered.Number && l.Register.Name == clobbered.Name)))
                continue;
            // every use of the web: its own phis / copies, or a full-width load at offset 0
            var consumers = new List<Instruction>();
            foreach (var instruction in all)
            {
                if (instruction.Destination is LocalVariable d && web.Contains(d)) continue;   // the web's own definitions
                var uses = Enumerable.Range(0, instruction.Operands.Count).Where(k => !(k == 0 && instruction.Destination != null) && Names(instruction.Operands[k], web)).ToList();
                if (instruction.Destination is MemoryOperand target && Names(target, web)) { valid = false; break; }
                if (uses.Count == 0) continue;
                if (instruction is { OpCode: OpCode.Move, NativeReadSize: 8, Operands: [LocalVariable, MemoryOperand { Base: LocalVariable b, Index: null, Scale: 0, Addend: 0 }] }
                    && web.Contains(b)) { consumers.Add(instruction); continue; }
                if (instruction is { OpCode: OpCode.Return, Operands: [MemoryOperand { Base: LocalVariable rb, Index: null, Scale: 0, Addend: 0 }] }
                    && web.Contains(rb) && method.ReturnType is { IsValueType: false }) { consumers.Add(instruction); continue; }
                valid = false; break;
            }
            if (!valid || consumers.Count == 0) continue;
            // a field address arm is read where it is computed: its block goes only to the one consumer's block, and neither that
            // block from the add on nor the consumer's block before the read calls or stores (the read sees the same field value)
            if (fieldAnchors.Count > 0)
            {
                if (consumers is not [var only]) continue;
                var home = graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(only));
                static bool Quiet(Instruction i) => !i.IsCall && i.OpCode != OpCode.Phi && i.Destination is not (MemoryOperand or FieldReference or ArrayAccess);
                if (home == null || home.Instructions.TakeWhile(i => !ReferenceEquals(i, only)).Any(i => i.OpCode != OpCode.Phi && !Quiet(i))) continue;
                var ok = true;
                bool LeadsToRead(Instruction at)
                {
                    var block = graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(at));
                    return block != null && block.Successors is [var next] && ReferenceEquals(next, home)
                        && !block.Instructions.SkipWhile(i => !ReferenceEquals(i, at)).Skip(1).Any(i => !Quiet(i) && i.OpCode is not (OpCode.Jump));
                }
                // (gap-e2e) the address computed before the select's branch (`add x8, x0, #0x18; cmp x0, #0; csel x8, x9, x8, eq`:
                // the null arm takes the "" slot, mkstr_std_simple) is read where the arm copies it - only that arm dereferences
                var readPoints = new Dictionary<Instruction, Instruction>();
                foreach (var add in fieldAnchors)
                {
                    if (LeadsToRead(add)) { readPoints[add] = add; continue; }
                    var address = (LocalVariable)add.Destination!;
                    var readers = all.Where(i => !ReferenceEquals(i, add) && Enumerable.Range(0, i.Operands.Count).Any(k => Names(i.Operands[k], [address]))).ToList();
                    if (readers is [{ OpCode: OpCode.Move, NativeReadSize: 0, Operands: [LocalVariable copy, LocalVariable copied] } armCopy]
                        && ReferenceEquals(copied, address) && web.Contains(copy) && LeadsToRead(armCopy))
                    { readPoints[add] = armCopy; continue; }
                    ok = false; break;
                }
                if (!ok) continue;
                foreach (var add in fieldAnchors)
                {
                    var root = (LocalVariable)add.Operands[1];
                    var offset = ((Immediate)add.Operands[2]).Value;
                    var read = readPoints[add];
                    read.OpCode = OpCode.Move;
                    read.SetOperands(read.Destination!, new MemoryOperand(root, null, offset, 0));
                    read.NativeArithmeticSize = 0;
                    read.NativeRegisterCopySize = 0;
                    read.NativeReadSize = 8;
                    if (!ReferenceEquals(read, add)) { add.OpCode = OpCode.Nop; add.SetOperands(); add.NativeArithmeticSize = 0; }
                }
            }
            foreach (var (anchor, value) in values)
            {
                anchor.SetOperand(1, value);
                anchor.NativeReadSize = 0;
            }
            foreach (var read in consumers)
            {
                var slot = read.OpCode == OpCode.Return ? 0 : 1;
                read.SetOperand(slot, ((MemoryOperand)read.Operands[slot]).Base!);
                read.NativeReadSize = 0;
            }
            foreach (var local in web) local.Type = null;
            count++;
        }
        return count;
    }

    private static int Kind(IOperand operand) => operand switch
    {
        StringLiteral => 1,
        RuntimeMethodInfoAnalysisContext => 3,
        TypeAnalysisContext => 2,
        _ => 0,
    };

    private static bool Names(IOperand operand, HashSet<LocalVariable> web) => operand switch
    {
        LocalVariable l => web.Contains(l),
        MemoryOperand m => m.Base is LocalVariable b && web.Contains(b) || m.Index is LocalVariable x && web.Contains(x),
        FieldReference f => web.Contains(f.Local) || f.Parent != null && Names(f.Parent, web),
        AddressOf a => Names(a.Target, web),
        ArrayAccess a => web.Contains(a.Array) || Names(a.Index, web),
        ArrayLength a => web.Contains(a.Array),
        _ => false,
    };

    // the metadata usage a GOT slot points to, as the operand MetadataResolver.ResolveMetadataUsages gives such a usage
    // (gap-typetail-b: internal - ConstantTableLookupRecovery's literal slot tables read their entries the same way)
    internal static IOperand? Resolve(MethodAnalysisContext method, ulong slot)
    {
        var binary = method.AppContext.Binary;
        var lib = method.AppContext.LibCpp2IlContext;
        ulong pointer;
        if (binary is ElfFile elf)
        {
            if (!elf.IsGlobalOffsetTableEntry(slot)) return null;
            pointer = elf.ReadPointerAtVirtualAddress(slot);
        }
        else if (binary is LibCpp2IL.NintendoSwitch.NsoFile && binary.TryMapVirtualAddressToRaw(slot, out _))
            pointer = binary.ReadPointerAtVirtualAddress(slot);
        else return null;
        if (pointer == 0) return null;
        if (lib.GetLiteralByAddress(pointer) is { } literal) return new StringLiteral(literal);
        if (method.DeclaringType is { } declaringType && lib.GetTypeGlobalByAddress(pointer) is { } typeGlobal)
            return declaringType.AppContext.ResolveIl2CppType(typeGlobal);
        if (lib.GetMethodGlobalByAddress(pointer) is { Type: MetadataUsageType.MethodDef or MetadataUsageType.MethodRef } methodUsage
            && method.AppContext.ResolveContextForMethod(methodUsage) is { DeclaringType: { } methodDeclaringType } methodContext)
            return new RuntimeMethodInfoAnalysisContext(methodContext, methodDeclaringType.DeclaringAssembly);
        return null;
    }
}
