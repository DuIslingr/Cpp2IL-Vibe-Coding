using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// (BDSP gap-classmeta 2026-12-03) IL2CPP inlines framework property getters (List&lt;T&gt;.Count, String.Length, Rect.x ...) as
/// plain reads of the owner's non-public field (`ldr w8, [list, #0x18]`), and the recovered body named that field (List`1._size).
/// Another assembly's non-public field is no contract: CoreCLR throws FieldAccessException (the uDPR-free player at boot,
/// Sequencer.LogReceiver) and names differ between Mono's class libraries, .NET's and IL2CPP's (m_stringLength). A READ of such a
/// field is the public getter whose native code PROVES it is exactly that read: an instance, non-virtual (or never overridable),
/// parameterless public property getter of the field's own type, two instructions `ldr{b,h,sb,sh,sw} Rt0, [x0, #offset]; ret` with
/// the field's offset, width and signedness, the getter returning the field's type. A generic owner's getter must prove it in every
/// instantiation the binary has. Writes and address-of uses stay as they are (an inlined Add / Clear is a sequence, not a member).
/// </summary>
public static class ForeignFieldReadRecovery
{
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, Lazy<Dictionary<FieldAnalysisContext, MethodAnalysisContext>>> Catalogs = new();
    // (gap-classmeta) proven setters: `str Rt, [x0, #offset]; ret` storing the value parameter (w1/x1, or s0/d0 for a float)
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, Lazy<Dictionary<FieldAnalysisContext, MethodAnalysisContext>>> SetterCatalogs = new();

    // CPP2IL_FOREIGN_FIELD_DUMP=<file>: the proven field -> getter pairs, once per run
    private static readonly string? DumpPath = Environment.GetEnvironmentVariable("CPP2IL_FOREIGN_FIELD_DUMP");
    private static readonly string? DebugOwner = Environment.GetEnvironmentVariable("CPP2IL_FOREIGN_FIELD_DEBUG_OWNER");

    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.InstructionSet is not Cpp2IL.Core.InstructionSets.NewArmV8InstructionSet) return 0;
        var catalog = Catalogs.GetValue(method.AppContext, app => new(() => Build(app, false))).Value;
        if (catalog.Count == 0) return 0;
        var count = 0;
        foreach (var instruction in graph.Instructions)
        {
            if (instruction is not { OpCode: OpCode.Move, NativeWriteSize: 0, Operands: [LocalVariable destination, FieldReference read] }) continue;
            var declared = read.Field is ConcreteGenericFieldAnalysisContext concrete ? concrete.BaseFieldContext : read.Field;
            if (declared.IsStatic || !catalog.TryGetValue(declared, out var getter)
                || read.Parent == null && declared.DeclaringType?.GenericParameters.Count == 0 && read.Offset != declared.Offset
                || declared.DeclaringType is not { } owner || ReferenceEquals(owner.DeclaringAssembly, method.DeclaringType?.DeclaringAssembly)) continue;
            // the receiver: the owner itself (a generic owner: an instantiation of it), its address (a struct by ref), or the struct
            var (holder, byRef) = Holder(read);
            if (holder == null) continue;
            MethodAnalysisContext target = getter;
            if (owner.GenericParameters.Count > 0)
            {
                if (holder is not GenericInstanceTypeAnalysisContext instance || !TrivialConstructorRecovery.SameType(instance.GenericType, owner)) continue;
                target = new ConcreteGenericMethodAnalysisContext(getter, instance.GenericArguments, []);
            }
            else if (!TrivialConstructorRecovery.SameType(holder, owner)) continue;
            if (Receiver(read, owner, byRef) is not { } receiver) continue;
            instruction.OpCode = OpCode.Call;
            instruction.SetOperands(target, destination, receiver);
            instruction.NativeReadSize = 0;
            count++;
        }
        return count;
    }

    // (gap-classmeta) List<T>'s backing array read inline: `items = list._items; x = items[i]` (get_Item, Enumerator.MoveNext,
    // Find/Contains loops inlined). Every List<T> member that loads an element of _items does so for an index below _size - the
    // only way game code reaches those elements - and List<T>.get_Item(i) is that element for exactly those indexes (its own
    // check throws only for i >= Count), so each element load is list[i]. Only when the array local has that one definition, every
    // use of it is an element LOAD in the same block after it, and the list local is not redefined in between; else unchanged.
    private static int ListElementReads(MethodAnalysisContext method, Cpp2IL.Core.Graphs.ISILControlFlowGraph graph)
    {
        var count = 0;
        Cpp2IL.Core.Graphs.DominatorInfo? dominance = null;
        foreach (var block in graph.Blocks)
        for (var index = 0; index < block.Instructions.Count; index++)
        {
            var read = block.Instructions[index];
            if (read is not { OpCode: OpCode.Move, Operands: [LocalVariable array, FieldReference { Parent: null } field] }) continue;
            var declared = field.Field is ConcreteGenericFieldAnalysisContext concrete ? concrete.BaseFieldContext : field.Field;
            if (declared.Name != "_items" || declared.DeclaringType is not { FullName: "System.Collections.Generic.List`1" } owner
                || ReferenceEquals(owner.DeclaringAssembly, method.DeclaringType?.DeclaringAssembly)
                || field.Local.Type is not GenericInstanceTypeAnalysisContext instance || !TrivialConstructorRecovery.SameType(instance.GenericType, owner)) continue;
            var getItem = owner.Methods.FirstOrDefault(m => m.Name == "get_Item" && !m.IsStatic && m.Parameters.Count == 1
                && m.Parameters[0].ParameterType.FullName == "System.Int32" && m.Visibility == MethodAttributes.Public);
            if (getItem == null) continue;
            var list = field.Local;
            // every other mention of the array local: element loads later in this block, the list local untouched before them
            var loads = new List<Instruction>();
            // (gap-classmeta r6) a struct element used in place: `ref T e = ref _items[i]` (a T& local) whose every use is a read of
            // it or one of its fields - list[i] is a copy of the element, so the copy is the same value while nothing between the
            // address and the last read writes memory or calls (EvEntityCommand.SetMoveData's Arg[k].data, tonarihoriList[0].Item1)
            var addresses = new List<(Instruction Definition, LocalVariable Address, List<Instruction> Uses)>();
            // (gap-classmeta r6) later blocks too, when the list local is stable (never written, or written once ahead of the read
            // that dominates it) and the read's block dominates the access: native code kept the array across the blocks, so the
            // list's storage did not change in between (a write that could would have made it reload _items); and pure copies of
            // the array local (UnionBaseMsgWindow.SetMessagesData)
            var homes = new Dictionary<Instruction, Cpp2IL.Core.Graphs.Block>();
            foreach (var b in graph.Blocks) foreach (var i in b.Instructions) homes[i] = b;
            var listDefinitions = graph.Instructions.Where(i => ReferenceEquals(i.Destination, list)).ToList();
            dominance ??= new Cpp2IL.Core.Graphs.DominatorInfo(graph);
            var listStable = listDefinitions.Count == 0 && (list.IsThis || method.ParameterLocals.Contains(list))
                || listDefinitions is [var listDefinition] && homes.TryGetValue(listDefinition, out var listHome)
                   && (ReferenceEquals(listHome, block) ? block.Instructions.IndexOf(listDefinition) < index : dominance.Dominates(listHome, block));
            bool Reachable(Instruction other) => homes.TryGetValue(other, out var home)
                && (ReferenceEquals(home, block) ? home.Instructions.IndexOf(other) > index : listStable && dominance.Dominates(block, home));
            var aliases = new HashSet<LocalVariable> { array };
            var copies = new List<Instruction>();
            for (var grew = true; grew;)
            {
                grew = false;
                foreach (var copy in graph.Instructions)
                    if (copy is { OpCode: OpCode.Move, Operands: [LocalVariable alias, LocalVariable source] } && aliases.Contains(source) && !aliases.Contains(alias)
                        && alias.Type is SzArrayTypeAnalysisContext && graph.Instructions.Count(i => ReferenceEquals(i.Destination, alias)) == 1 && Reachable(copy))
                    { aliases.Add(alias); copies.Add(copy); grew = true; }
            }
            var ok = true; var listRedefined = false;
            foreach (var other in graph.Instructions)
            {
                if (ReferenceEquals(other, read) || copies.Contains(other)) continue;
                if (other.Destination is LocalVariable written && aliases.Contains(written)) { ok = false; break; }
                if (!aliases.Any(a => Mentions(other, a))) continue;
                if (other is { OpCode: OpCode.Move, Operands: [LocalVariable { Type: ByRefTypeAnalysisContext } address, AddressOf { Target: ArrayAccess elementAt }] }
                    && aliases.Contains(elementAt.Array) && !aliases.Any(a => Mentions(elementAt.Index, a)) && !aliases.Contains(address)
                    && Reachable(other)
                    && ElementAddressReads(graph, homes[other], other, address, method) is { } uses)
                {
                    addresses.Add((other, address, uses));
                    continue;
                }
                // an element READ: the source of a copy, or an operand (a call's receiver / argument, a compare...) - never the
                // destination, never the array itself or its length
                var reads = other.Operands.Where(o => o is ArrayAccess a && aliases.Contains(a.Array)).ToArray();
                if (reads.Length == 0 || reads.Any(o => ReferenceEquals(o, other.Destination) || aliases.Any(a => Mentions(((ArrayAccess)o).Index, a)))
                    || other.Operands.Count(o => aliases.Any(a => Mentions(o, a))) != reads.Length
                    || !Reachable(other)) { ok = false; break; }
                loads.Add(other);
            }
            if (!ok || loads.Count + addresses.Count == 0) continue;
            // in the read's own block: the list local not redefined before the last access there
            var sameBlock = loads.Concat(addresses.SelectMany(a => a.Uses)).Where(l => ReferenceEquals(homes[l], block)).ToList();
            var last = sameBlock.Count == 0 ? index : sameBlock.Max(l => block.Instructions.IndexOf(l));
            for (var k = index + 1; k < last; k++)
                if (block.Instructions[k].Destination is LocalVariable redefined && ReferenceEquals(redefined, list)) listRedefined = true;
            if (listRedefined || sameBlock.Count < loads.Count + addresses.Sum(a => a.Uses.Count) && !listStable) continue;
            var target = new ConcreteGenericMethodAnalysisContext(getItem, instance.GenericArguments, []);
            var serial = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
            foreach (var load in loads)
            {
                if (load is { OpCode: OpCode.Move, Operands: [LocalVariable, ArrayAccess whole] } && aliases.Contains(whole.Array))
                {
                    load.OpCode = OpCode.Call;
                    load.SetOperands(target, load.Operands[0], list, whole.Index);
                    load.NativeReadSize = 0;
                    continue;
                }
                // an element used in place: read it into a fresh local just before
                for (var slot = 0; slot < load.Operands.Count; slot++)
                {
                    if (load.Operands[slot] is not ArrayAccess access || !aliases.Contains(access.Array)) continue;
                    var name = "list_item_" + serial;
                    var element = new LocalVariable(name, new Register(null, name), target.ReturnType);
                    method.Locals.Add(element);
                    var loadHome = homes[load];
                    loadHome.Instructions.Insert(loadHome.Instructions.IndexOf(load), new Instruction(serial++, OpCode.Call, target, element, list, access.Index));
                    load.SetOperand(slot, element);
                }
            }
            foreach (var (definition, address, uses) in addresses)
            {
                var access = (ArrayAccess)((AddressOf)definition.Operands[1]).Target;
                var name = "list_item_" + serial++;
                var element = new LocalVariable(name, new Register(null, name), target.ReturnType);
                method.Locals.Add(element);
                definition.OpCode = OpCode.Call;
                definition.SetOperands(target, element, list, access.Index);
                definition.NativeReadSize = 0;
                foreach (var use in uses)
                    for (var slot = 0; slot < use.Operands.Count; slot++)
                        switch (use.Operands[slot])
                        {
                            case FieldReference elementField: elementField.ReplaceLocal(address, element); break;
                            // the readonly method's receiver: the copy
                            case LocalVariable receiver when ReferenceEquals(receiver, address): use.SetOperand(slot, element); break;
                        }
            }
            foreach (var copy in copies) homes[copy].Instructions.Remove(copy);
            var readIndex = block.Instructions.IndexOf(read);
            block.Instructions.RemoveAt(readIndex);
            index = readIndex - 1;
            count += loads.Count + addresses.Count;
        }
        return count;
    }

    // (gap-enginefields r2) the List<T> indexer inlined on two or more paths that the native code joined before the element load
    // (`x = c < list.Count ? list[c] : list[0]`: each arm checks its index against _size and loads _items, the shared tail loads
    // the element - ArrayElementAddressValueRecovery.RunMerged's merged_array_N, or one array register written on each path):
    // an array local M whose EVERY definition is `M = L._items` (L a List<T> of another assembly; or M = A, A defined once by
    // `A = L._items` earlier in that block and used nowhere else), used ONLY by element reads M[i] in one block J whose
    // predecessors are exactly the definitions' blocks (each with J its only successor). Nothing between a definition and J's
    // last element read may call, store to memory or redefine L - every instruction there writes a local (or jumps) - so the list
    // has the same _items and _size at the read as where the inlined indexer checked: M = L becomes a list local ML = L, each read
    // M[i] the public ML[i] (get_Item: the same element; its bound check passes as the native one did).
    private static int MergedListElementReads(MethodAnalysisContext method, Cpp2IL.Core.Graphs.ISILControlFlowGraph graph)
    {
        var count = 0;
        var homes = new Dictionary<Instruction, Cpp2IL.Core.Graphs.Block>();
        foreach (var b in graph.Blocks) foreach (var i in b.Instructions) homes[i] = b;
        static bool LocalOnly(Instruction i) => !i.IsCall && i.OpCode is not (OpCode.Return or OpCode.Throw or OpCode.Interrupt)
            && EngineFieldAccessorRecovery.DestinationSlot(i) is var d && (d < 0 ? i.OpCode is OpCode.Nop or OpCode.Jump : i.Operands[d] is LocalVariable);
        (LocalVariable List, GenericInstanceTypeAnalysisContext Type)? ItemsRead(IOperand operand)
        {
            if (operand is not FieldReference { Parent: null } field) return null;
            var declared = field.Field is ConcreteGenericFieldAnalysisContext concrete ? concrete.BaseFieldContext : field.Field;
            if (declared.Name != "_items" || declared.DeclaringType is not { FullName: "System.Collections.Generic.List`1" } owner
                || ReferenceEquals(owner.DeclaringAssembly, method.DeclaringType?.DeclaringAssembly)
                || field.Local.Type is not GenericInstanceTypeAnalysisContext instance || !TrivialConstructorRecovery.SameType(instance.GenericType, owner)) return null;
            return (field.Local, instance);
        }
        var writes = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.ToList());
        foreach (var (merged, definitions) in writes)
        {
            if (merged.Type is not SzArrayTypeAnalysisContext || definitions.Count < 2 || merged.IsThis || method.ParameterLocals.Contains(merged)) continue;
            // each definition: (the instruction, its block, the list local, the instruction reading _items, the array local between)
            var arms = new List<(Instruction Definition, Cpp2IL.Core.Graphs.Block Block, LocalVariable List, Instruction Read, LocalVariable? Via)>();
            GenericInstanceTypeAnalysisContext? listType = null;
            foreach (var definition in definitions)
            {
                if (definition is not { OpCode: OpCode.Move, Operands: [_, var source] } || !homes.TryGetValue(definition, out var home)) { arms.Clear(); break; }
                var read = definition; LocalVariable? via = null;
                if (source is LocalVariable a && writes.TryGetValue(a, out var aDefinitions) && aDefinitions is [var aDefinition]
                    && homes.TryGetValue(aDefinition, out var aHome) && ReferenceEquals(aHome, home)
                    && home.Instructions.IndexOf(aDefinition) < home.Instructions.IndexOf(definition)
                    && graph.Instructions.All(i => ReferenceEquals(i, aDefinition) || ReferenceEquals(i, definition) || !Mentions(i, a)))
                { read = aDefinition; via = a; source = aDefinition.Operands[1]; }
                if (read.OpCode != OpCode.Move || ItemsRead(source) is not var (list, type)
                    || listType != null && !TrivialConstructorRecovery.SameType(listType, type)) { arms.Clear(); break; }
                listType = type;
                arms.Add((definition, home, list, read, via));
            }
            if (arms.Count != definitions.Count || listType == null) continue;
            // every other mention of M: an element read in one block J, M not in the index
            var reads = graph.Instructions.Where(i => !definitions.Contains(i) && Mentions(i, merged)).ToList();
            if (reads.Count == 0 || reads.Select(r => homes.GetValueOrDefault(r)).Distinct().ToList() is not [{ } join]) continue;
            var ok = reads.All(r => EngineFieldAccessorRecovery.DestinationSlot(r) is var d
                && r.Operands.Select((o, k) => (o, k)).Where(p => Mentions(p.o, merged)).All(p => p.k != d
                    && p.o is ArrayAccess access && ReferenceEquals(access.Array, merged) && !Mentions(access.Index, merged)));
            // J's predecessors are exactly the arms' blocks, each with J its only successor
            ok &= join.Predecessors.Count == arms.Count && arms.Select(a => a.Block).Distinct().Count() == arms.Count
                && arms.All(a => join.Predecessors.Contains(a.Block) && a.Block.Successors is [var only] && ReferenceEquals(only, join));
            // nothing but local writes from each _items read to the end of its block, nor in J before its last read; L not redefined
            ok &= arms.All(a => a.Block.Instructions.Skip(a.Block.Instructions.IndexOf(a.Read) + 1).All(i => LocalOnly(i) && !ReferenceEquals(i.Destination, a.List)));
            var last = reads.Max(r => join.Instructions.IndexOf(r));
            ok &= join.Instructions.Take(last).All(i => LocalOnly(i) && !arms.Any(a => ReferenceEquals(i.Destination, a.List)));
            if (!ok) continue;
            var declaredList = listType.GenericType;
            var getItem = declaredList.Methods.FirstOrDefault(m => m.Name == "get_Item" && !m.IsStatic && m.Parameters.Count == 1
                && m.Parameters[0].ParameterType.FullName == "System.Int32" && m.Visibility == MethodAttributes.Public);
            if (getItem == null) continue;
            var target = new ConcreteGenericMethodAnalysisContext(getItem, listType.GenericArguments, []);
            var serial = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
            var name = "merged_list_" + serial++;
            var mergedList = new LocalVariable(name, new Register(null, name), listType);
            method.Locals.Add(mergedList);
            foreach (var arm in arms)
            {
                arm.Definition.SetOperands(mergedList, arm.List);
                arm.Definition.NativeReadSize = 0;
                if (arm.Via != null) arm.Block.Instructions.Remove(arm.Read);
            }
            foreach (var read in reads)
            {
                if (read is { OpCode: OpCode.Move, Operands: [LocalVariable, ArrayAccess whole] })
                {
                    read.OpCode = OpCode.Call;
                    read.SetOperands(target, read.Operands[0], mergedList, whole.Index);
                    read.NativeReadSize = 0;
                    continue;
                }
                for (var slot = 0; slot < read.Operands.Count; slot++)
                {
                    if (read.Operands[slot] is not ArrayAccess access || !ReferenceEquals(access.Array, merged)) continue;
                    var itemName = "list_item_" + serial;
                    var element = new LocalVariable(itemName, new Register(null, itemName), target.ReturnType);
                    method.Locals.Add(element);
                    join.Instructions.Insert(join.Instructions.IndexOf(read), new Instruction(serial++, OpCode.Call, target, element, mergedList, access.Index));
                    read.SetOperand(slot, element);
                }
            }
            count += reads.Count;
        }
        return count;
    }

    // (gap-classmeta) a primitive's own value field (Int32.m_value: its only instance field, at offset 0, of its own type) is its
    // whole storage, never a member the source names, and private in every class library: a store through `ref int` that typing read
    // as `p.m_value = v` (DailyEventWork.UpdateDateCheck's diffdays) is `*p = v` (stind), a read is `*p`; on the value itself it is
    // the value. Runs late (RunLate), after every pass that may still produce it; independent of the native access width.
    public static int RunLate(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        // List<T> element loads run here too: by now every access through the element is field-resolved with the element's type
        // (run early, the element local lost its array-element type to a later re-typing: NotesLane.DeactiveNotesBg)
        var count = WholeStructFirstField(graph, method) + ListElementReads(method, graph) + MergedListElementReads(method, graph)
            + SetterWrites(method, graph) + DeadCopies(graph);
        foreach (var instruction in graph.Instructions)
        {
            // (gap-classmeta r8) any instruction's operand, not only a Move's: `return p.m_value` through a ref phi (Mathe.Rewind(in
            // int value, in int min, in int max) returns one of the three refs' value) is `return *p`
            if (instruction.OpCode == OpCode.Move ? instruction.Operands.Count != 2 : instruction.Operands.Count == 0) continue;
            for (var slot = 0; slot < instruction.Operands.Count; slot++)
            {
                if (instruction.Operands[slot] is not FieldReference { Parent: null, Offset: 0 } field || !IsPrimitiveStorage(field.Field)) continue;
                var primitive = field.Field.DeclaringType!;
                if (field.Local.Type is ByRefTypeAnalysisContext { ElementType: { } referent } && TrivialConstructorRecovery.SameType(referent, primitive))
                    instruction.SetOperand(slot, new MemoryOperand(field.Local));
                else if (field.Local.Type != null && TrivialConstructorRecovery.SameType(field.Local.Type, primitive))
                    instruction.SetOperand(slot, field.Local);
                else continue;
                count++;
            }
        }
        return count;
    }

    // (gap-classmeta) a WRITE of another assembly's non-public field that a proven setter is exactly (`str Rt, [x0, #off]; ret` of
    // the value parameter): Rect.m_XMin = v -> rect.x = v, PointerEventData's backing fields -> their setters. The value must be a
    // local or a constant of the setter's kind; anything else stays as it is.
    private static int SetterWrites(MethodAnalysisContext method, Cpp2IL.Core.Graphs.ISILControlFlowGraph graph)
    {
        var catalog = SetterCatalogs.GetValue(method.AppContext, app => new(() => Build(app, true))).Value;
        if (catalog.Count == 0) return 0;
        var count = 0;
        foreach (var instruction in graph.Instructions)
        {
            if (instruction is not { OpCode: OpCode.Move, Operands: [FieldReference write, var value] }) continue;
            var declared = write.Field is ConcreteGenericFieldAnalysisContext concrete ? concrete.BaseFieldContext : write.Field;
            if (declared.IsStatic || !catalog.TryGetValue(declared, out var setter)
                || write.Parent == null && declared.DeclaringType?.GenericParameters.Count == 0 && write.Offset != declared.Offset
                || declared.DeclaringType is not { } owner || ReferenceEquals(owner.DeclaringAssembly, method.DeclaringType?.DeclaringAssembly)) continue;
            var floating = Expected(declared.FieldType).Kind == 'f';
            if (value is not (LocalVariable or FloatLiteral or DoubleLiteral) && !(value is Immediate && !floating)
                || value is FloatLiteral or DoubleLiteral && !floating) continue;
            var (holder, byRef) = Holder(write);
            if (holder == null) continue;
            MethodAnalysisContext target = setter;
            if (owner.GenericParameters.Count > 0)
            {
                if (holder is not GenericInstanceTypeAnalysisContext instance || !TrivialConstructorRecovery.SameType(instance.GenericType, owner)) continue;
                target = new ConcreteGenericMethodAnalysisContext(setter, instance.GenericArguments, []);
            }
            else if (!TrivialConstructorRecovery.SameType(holder, owner)) continue;
            if (Receiver(write, owner, byRef) is not { } receiver) continue;
            instruction.OpCode = OpCode.CallVoid;
            instruction.SetOperands(target, receiver, value);
            instruction.NativeWriteSize = 0;
            count++;
        }
        return count;
    }

    // (gap-classmeta) a whole struct copied into / out of its own FIRST field: `param.wndAnchorPos.value = anchorPos` where anchorPos
    // is the whole Nullable<Vector2> (ShowMessageWindow.SetWndAnchorPos: `this.wndAnchorPos = anchorPos` as a 16-byte copy read as
    // a store of a Nullable into its T field - a wrong body). When the other side's type IS the containing struct (the parent field's
    // type, or the receiver local's), the copy targets the container itself; a field at offset 0 of a struct never has its
    // container's type, so nothing else matches.
    // (gap-enginefields) also a RETURN of the first field where the method returns the container's type (MsgWindowDataModel.
    // get_WndAnchorPosition returned wndAnchorPos.value - a Vector2 - from a Nullable<Vector2> method; once the value read went
    // through the public GetValueOrDefault the verifier saw it)
    private static int WholeStructFirstField(Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, MethodAnalysisContext? method = null)
    {
        var count = 0;
        var returnType = method?.ReturnType;
        foreach (var instruction in graph.Instructions)
        {
            var returned = instruction.OpCode == OpCode.Return && instruction.Operands.Count == 1 && returnType is { IsValueType: true };
            if (!returned && (instruction.OpCode != OpCode.Move || instruction.Operands.Count != 2)) continue;
            for (var slot = 0; slot < (returned ? 1 : 2); slot++)
            {
                if (instruction.Operands[slot] is not FieldReference { Field: { IsStatic: false, Offset: 0 } field } reference
                    || field.DeclaringType is not { IsValueType: true, IsEnumType: false } declaring) continue;   // an enum's value__ is its value already
                var otherType = returned ? returnType : instruction.Operands[1 - slot] switch { LocalVariable l => l.Type, FieldReference f => f.Field.FieldType, _ => null };
                if (otherType == null || !otherType.IsValueType) continue;
                // the container: the parent field's storage, or the receiver local (a value, or a ref to one)
                IOperand? container = null; TypeAnalysisContext? containerType = null;
                if (reference.Parent != null) { container = reference.Parent; containerType = reference.Parent.Field.FieldType; }
                else if (reference.Local.Type is ByRefTypeAnalysisContext { ElementType: { } referent }) { container = new MemoryOperand(reference.Local); containerType = referent; }
                else if (reference.Local.Type is { IsValueType: true } valueType) { container = reference.Local; containerType = valueType; }
                if (container == null || containerType == null || !TrivialConstructorRecovery.SameType(containerType, otherType)) continue;
                // the field's owner IS the container's type (a concrete generic field names its instance, a definition field the open type)
                var generic = containerType is GenericInstanceTypeAnalysisContext g ? g.GenericType : containerType;
                var declaringDefinition = declaring is GenericInstanceTypeAnalysisContext d ? d.GenericType : declaring;
                if (!TrivialConstructorRecovery.SameType(containerType, declaring) && !TrivialConstructorRecovery.SameType(generic, declaringDefinition)
                    || TrivialConstructorRecovery.SameType(field.FieldType, containerType)) continue;
                // (r2) a returned container is returned as it is: the emitter loads a struct field / a ref's referent / a local by value
                // (the round-1 note that a Return of a struct field came out as default(T) did not reproduce - IlGeneratorTests.
                // StructFieldValueLoadsTheFieldNotDefault runs every such shape)
                instruction.SetOperand(slot, container);
                count++;
            }
        }
        return count;
    }

    // (gap-classmeta) a local no instruction ever reads: its side-effect-free copies go (a phi of X0 that merged CheckRockClimbing's
    // bool with a class-init's typeof(Math) left `V = bool` and `V = typeof(Math)` in an object local nothing loads:
    // EvDataManager.CanContact2 "stores I4 into a O local")
    private static int DeadCopies(Cpp2IL.Core.Graphs.ISILControlFlowGraph graph)
    {
        var read = new HashSet<LocalVariable>();
        foreach (var instruction in graph.Instructions)
            for (var slot = 0; slot < instruction.Operands.Count; slot++)
            {
                var operand = instruction.Operands[slot];
                if (instruction.OpCode == OpCode.Move && slot == 0 && operand is LocalVariable) continue;   // the copy's own destination
                if (!Collect(operand, read)) return 0;
            }
        var count = 0;
        foreach (var block in graph.Blocks)
            count += block.Instructions.RemoveAll(i => i is { OpCode: OpCode.Move, Operands: [LocalVariable destination, var source] }
                && !read.Contains(destination)
                && source is LocalVariable or Immediate or TypeAnalysisContext or StringLiteral or FloatLiteral or DoubleLiteral);
        return count;
    }

    // false: an operand kind this does not know (it may name locals) - the caller then removes nothing
    private static bool Collect(IOperand? operand, HashSet<LocalVariable> into)
    {
        switch (operand)
        {
            case null: return true;
            case LocalVariable l: into.Add(l); return true;
            case ArrayAccess a: into.Add(a.Array); return Collect(a.Index, into);
            case FieldReference f:
                for (var current = f; current != null; current = current.Parent) into.Add(current.Local);
                return true;
            case AddressOf a: return Collect(a.Target, into);
            case PointerAccess p: into.Add(p.Base); return Collect(p.Index, into);
            case ArrayLength l: into.Add(l.Array); return true;
            case MemoryOperand m: return Collect(m.Base, into) && Collect(m.Index, into);
            case Immediate or StringLiteral or FloatLiteral or DoubleLiteral or TypeAnalysisContext or MethodAnalysisContext
                or FieldAnalysisContext or DefaultStructValue or Register or StackOffset or Cpp2IL.Core.Graphs.Block: return true;
            case ArrayLength or PinnedArrayAddress or ConstantTable: return CollectShallow(operand, into);
            default: return CollectShallow(operand, into);
        }
    }

    // an operand kind not listed above: the locals its own public fields / properties hold (one level, no recursion); any other
    // operand inside it that could name a local makes the answer unknown
    private static bool CollectShallow(IOperand operand, HashSet<LocalVariable> into)
    {
        var values = operand.GetType().GetFields().Select(f => f.GetValue(operand))
            .Concat(operand.GetType().GetProperties().Where(p => p.GetIndexParameters().Length == 0 && p.CanRead).Select(p => { try { return p.GetValue(operand); } catch { return null; } }));
        foreach (var value in values)
        {
            switch (value)
            {
                case LocalVariable l: into.Add(l); break;
                case null or string or Immediate or TypeAnalysisContext or MethodAnalysisContext or FieldAnalysisContext: break;
                case IOperand: return false;
                case System.Collections.IEnumerable list when value is not string:
                    foreach (var item in list) { if (item is LocalVariable li) into.Add(li); else if (item is IOperand) return false; }
                    break;
            }
        }
        return true;
    }

    // the instance an access goes through: a nested field's container (its parent field's type, e.g. ValueTuple<int, Vector2Int>
    // .Item2 for `.Item2.m_X`), else the receiver local's type (a ref: its referent, flagged)
    private static (TypeAnalysisContext? Holder, TypeAnalysisContext? ByRef) Holder(FieldReference access)
    {
        if (access.Parent != null) return (access.Parent.Field.FieldType, null);
        var type = access.Local.Type;
        var byRef = type is ByRefTypeAnalysisContext { ElementType: { } element } ? element : null;
        return (byRef ?? type, byRef);
    }

    // the call's `this`: a struct by address (a nested one: the address of its parent field), a class reference as it is
    private static IOperand? Receiver(FieldReference access, TypeAnalysisContext owner, TypeAnalysisContext? byRef)
    {
        if (access.Parent != null) return owner.IsValueType ? new AddressOf(access.Parent) : access.Parent;
        if (owner.IsValueType) return byRef != null ? access.Local : new AddressOf(access.Local);
        return byRef != null ? null : access.Local;
    }

    private static bool IsPrimitiveStorage(FieldAnalysisContext field)
    {
        var owner = field.DeclaringType;
        if (owner == null || field.IsStatic || field.Offset != 0 || !TrivialConstructorRecovery.SameType(field.FieldType, owner)
            || owner.FullName is not ("System.Boolean" or "System.Byte" or "System.SByte" or "System.Char" or "System.Int16" or "System.UInt16"
                or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.Single" or "System.Double"
                or "System.IntPtr" or "System.UIntPtr")) return false;
        return owner.Fields.Where(f => !f.IsStatic).ToArray() is [var only] && ReferenceEquals(only, field);
    }

    private static bool Mentions(IOperand? operand, LocalVariable local) => operand switch
    {
        null => false,
        LocalVariable l => ReferenceEquals(l, local),
        ArrayAccess a => ReferenceEquals(a.Array, local) || Mentions(a.Index, local),
        FieldReference f => ReferenceEquals(f.Local, local),
        AddressOf a => Mentions(a.Target, local),
        PointerAccess p => ReferenceEquals(p.Base, local) || Mentions(p.Index, local),
        ArrayLength l => Mentions(l.Array, local),
        _ => false
    };

    // the reads of an element address local: each use a source operand naming it as a field reference's receiver (any depth), all later in the address's own block, and no store, call or redefinition of the address from the
    // address up to the last read; null otherwise
    // (gap-enginefields r2) a use may also be another instruction than a copy - a call argument, a compare, an arithmetic source -
    // reading a field through the address whose type is a reference or a scalar (a value either way: SetWork(Arg[1].data, i) in
    // EvDataManager), or the address itself as the `this` of a struct method the player's class library proves never writes its
    // receiver (efmap `readonly`: KeyValuePair.get_Key, RaycastResult.get_gameObject) - on the copy list[i] returns it reads the same
    private static List<Instruction>? ElementAddressReads(Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, Cpp2IL.Core.Graphs.Block block, Instruction definition, LocalVariable address,
        MethodAnalysisContext? method = null)
    {
        var start = block.Instructions.IndexOf(definition);
        var uses = new List<Instruction>();
        static bool Names(FieldReference f, LocalVariable l)
        {
            for (var current = f; current != null; current = current.Parent) if (ReferenceEquals(current.Local, l)) return true;
            return false;
        }
        foreach (var other in graph.Instructions)
        {
            if (ReferenceEquals(other, definition)) continue;
            if (ReferenceEquals(other.Destination, address)) return null;
            var named = false;
            for (var slot = 0; slot < other.Operands.Count; slot++)
            {
                var operand = other.Operands[slot];
                // (r2) the slot the instruction WRITES - a FieldReference destination too (Instruction.Destination counts it a constant,
                // so `e.x = v` through the address passed as a read and the store landed in the copy)
                var isDestination = slot == EngineFieldAccessorRecovery.DestinationSlot(other);
                var mentions = operand switch
                {
                    FieldReference f => Names(f, address),
                    MemoryOperand { Base: LocalVariable b, Index: null, Addend: 0 } => ReferenceEquals(b, address),
                    _ => Mentions(operand, address) || operand is MemoryOperand m && (ReferenceEquals(m.Base, address) || ReferenceEquals(m.Index, address))
                };
                if (!mentions) continue;
                if (isDestination) return null;
                var valueRead = other.OpCode == OpCode.Move || operand is FieldReference { Field.FieldType: var read }
                    && (!read.IsValueType || TypeSizes.IsScalarValueType(read));
                var readonlyThis = method != null && ReferenceEquals(operand, address) && address.Type is ByRefTypeAnalysisContext { ElementType: { } element }
                    && EngineFieldAccessorRecovery.NeverWritesReceiver(method, other, slot, element);
                // (a whole [address] read may be a narrower native piece of the element: not taken)
                if (!(operand is FieldReference && valueRead) && !readonlyThis) return null;
                named = true;
            }
            if (!named) continue;
            if (!block.Instructions.Contains(other) || block.Instructions.IndexOf(other) <= start || other.OpCode == OpCode.Throw) return null;
            uses.Add(other);
        }
        if (uses.Count == 0) return null;
        var end = uses.Max(u => block.Instructions.IndexOf(u));
        for (var k = start + 1; k < end; k++)
        {
            var between = block.Instructions[k];
            if (between.IsCall || between.Destination is not (null or LocalVariable) || between.OpCode is OpCode.Throw or OpCode.Return) return null;
        }
        return uses;
    }

    private static bool Mentions(Instruction instruction, LocalVariable local) => instruction.Operands.Any(o => Mentions(o, local));

    private static Dictionary<FieldAnalysisContext, MethodAnalysisContext> Build(ApplicationAnalysisContext app, bool setters)
    {
        var result = new Dictionary<FieldAnalysisContext, MethodAnalysisContext>();
        try
        {
            var binary = app.Binary;
            // per base getter: the field each native body proves (null: one body does not prove it)
            var proofs = new Dictionary<MethodAnalysisContext, FieldAnalysisContext?>();
            foreach (var (address, methods) in app.MethodsByAddress)
            foreach (var method in methods.Distinct())
            {
                var getter = method is ConcreteGenericMethodAnalysisContext c ? c.BaseMethodContext : method;
                if (getter.IsStatic || getter.Parameters.Count != (setters ? 1 : 0) || getter.GenericParameters.Count != 0
                    || getter.Visibility != MethodAttributes.Public || getter.DeclaringType is not { } owner
                    || owner.Properties.Count(p => ReferenceEquals(setters ? p.Setter : p.Getter, getter)) != 1
                    || getter.IsVirtual && !((getter.Attributes & MethodAttributes.Final) != 0 || owner.IsSealed || owner.IsValueType)) continue;
                // a generic owner: offsets only per instantiation (the definition's are all 0) - a body whose owner layout is unknown
                // is no evidence either way; any other body that is not the one-field load disproves the getter
                TypeAnalysisContext? layoutOwner = owner;
                if (owner.GenericParameters.Count > 0)
                    layoutOwner = method is ConcreteGenericMethodAnalysisContext && !owner.IsValueType ? method.DeclaringType : null;
                if (layoutOwner == null) continue;
                FieldAnalysisContext? proven = null; var evidence = true;
                if (address != 0 && app.GetAddressOfNextFunctionStart(address) >= address + 8   // the ret ends it; padding may follow
                    && binary.TryMapVirtualAddressToRaw(address, out var raw) && raw >= 0 && raw <= binary.RawLength - 8)
                    proven = Prove(owner, layoutOwner, getter, binary.GetRawBinaryContent().Slice((int)raw, 8), setters, out evidence);
                if (!evidence) continue;
                if (DebugOwner != null && getter.DeclaringType?.FullName == DebugOwner)
                    lock (Catalogs) System.IO.File.AppendAllText(DumpPath + ".debug", $"{address:X}\t{method.GetType().Name}\t{getter.Name}\t{proven?.Name}\t{string.Join(",", owner.Fields.Select(f => f.Name + "@" + f.Offset))}\n");
                if (!proofs.TryGetValue(getter, out var known)) proofs[getter] = proven;
                else if (!ReferenceEquals(known, proven)) proofs[getter] = null;
            }
            foreach (var group in proofs.Where(p => p.Value != null).GroupBy(p => p.Value!))
                result[group.Key] = group.Select(p => p.Key).OrderBy(g => g.Name, StringComparer.Ordinal).First();
            if (!string.IsNullOrEmpty(DumpPath))
                System.IO.File.WriteAllLines(DumpPath + (setters ? ".setters" : ""), result.Select(p => $"{p.Key.DeclaringType?.FullName}\t{p.Key.Name}\t{p.Key.Offset}\t{p.Value.Name}\t{p.Key.DeclaringType?.DeclaringAssembly.Definition.AssemblyName.Name}")
                    .OrderBy(l => l, StringComparer.Ordinal));
        }
        catch (Exception)
        {
            result.Clear();
        }
        return result;
    }

    // the one instance field `ldr Rt0, [x0, #imm]; ret` reads, with its exact width and signedness, or null
    private static FieldAnalysisContext? Prove(TypeAnalysisContext owner, TypeAnalysisContext layoutOwner, MethodAnalysisContext getter, ReadOnlySpan<byte> bytes, bool setter, out bool evidence)
    {
        evidence = true;
        if (BitConverter.ToUInt32(bytes[4..]) != 0xD65F03C0u) return null;
        var word = BitConverter.ToUInt32(bytes[..4]);
        if (((word >> 5) & 31) != 0) return null;   // Rn = x0
        (int Size, char Kind) shape;
        if (setter)
        {
            // the value parameter: X1 (after this) for an integer / reference, V0 for a float
            shape = (word & 0xFFC00000u) switch
            {
                0x39000000u => (1, 'u'), 0x79000000u => (2, 'u'), 0xB9000000u => (4, 'i'), 0xF9000000u => (8, 'i'),
                0xBD000000u => (4, 'f'), 0xFD000000u => (8, 'f'),
                _ => (0, '?')
            };
            if (shape.Size == 0 || (word & 31) != (shape.Kind == 'f' ? 0u : 1u)) return null;
            if (getter.Parameters[0].ParameterType is not { } valueType) return null;
            var stored = ProveField(owner, layoutOwner, shape, word, out evidence, out var instanceType);
            if (stored == null) return null;
            var declared = instanceType ?? stored.FieldType;
            // a narrow store of a signed field writes the same bits
            var width = Expected(declared);
            if (width.Size != shape.Size || width.Kind == 'f' != (shape.Kind == 'f') || !TrivialConstructorRecovery.SameType(valueType, stored.FieldType)
                || !TrivialConstructorRecovery.SameType(getter.ReturnType, getter.AppContext.SystemTypes.SystemVoidType)) return null;
            return stored;
        }
        if ((word & 31) != 0) return null;   // Rt = 0
        shape = (word & 0xFFC00000u) switch
        {
            0x39400000u => (1, 'u'), 0x39C00000u or 0x39800000u => (1, 's'),
            0x79400000u => (2, 'u'), 0x79C00000u or 0x79800000u => (2, 's'),
            0xB9400000u => (4, 'i'), 0xB9800000u => (4, 's'),
            0xF9400000u => (8, 'i'),
            0xBD400000u => (4, 'f'), 0xFD400000u => (8, 'f'),
            _ => (0, '?')
        };
        if (shape.Size == 0) return null;
        var field = ProveField(owner, layoutOwner, shape, word, out evidence, out var loadedType);
        if (field == null) return null;
        var expected = Expected(loadedType ?? field.FieldType);
        // ldrsw / signed narrow loads of a signed field are the same value; 32-bit ldr of Int32/UInt32 either way
        var same = expected == shape || expected.Kind == 's' && shape.Kind == 's' && expected.Size == shape.Size;
        if (!same || !TrivialConstructorRecovery.SameType(getter.ReturnType, field.FieldType)) return null;
        return field;
    }

    // the one instance field at the access's offset (a generic owner: in this instantiation's layout), with this instantiation's type
    private static FieldAnalysisContext? ProveField(TypeAnalysisContext owner, TypeAnalysisContext layoutOwner, (int Size, char Kind) shape, uint word,
        out bool evidence, out TypeAnalysisContext? instanceType)
    {
        evidence = true; instanceType = null;
        var offset = (long)((word >> 10) & 0xFFF) * shape.Size;
        // a class's field offsets include the object header; a struct method's `this` is the unboxed value
        FieldAnalysisContext field;
        if (!ReferenceEquals(layoutOwner, owner))
        {
            if (GenericInstanceFieldLayout.InheritedFields(layoutOwner) is not { } storage) { evidence = false; return null; }
            var hits = storage.Where(f => f.Offset == offset).ToArray();
            if (hits is not [var hit] || hit.Size != shape.Size) return null;
            field = hit.Field is ConcreteGenericFieldAnalysisContext concrete ? concrete.BaseFieldContext : hit.Field;
            instanceType = hit.Field.FieldType;   // T as this instantiation has it (the width)
            if (!ReferenceEquals(field.DeclaringType, owner)) return null;
        }
        else
        {
            var matches = owner.Fields.Where(f => !f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0 && f.Offset == offset).ToArray();
            if (matches is not [var only]) return null;
            field = only;
        }
        if ((instanceType ?? field.FieldType) is GenericParameterTypeAnalysisContext) return null;
        return field;
    }

    private static (int Size, char Kind) Expected(TypeAnalysisContext declaredType)
    {
        var type = declaredType.IsEnumType ? declaredType.EnumUnderlyingType! : declaredType;
        return type.FullName switch
        {
            "System.Boolean" or "System.Byte" => (1, 'u'), "System.SByte" => (1, 's'),
            "System.Char" or "System.UInt16" => (2, 'u'), "System.Int16" => (2, 's'),
            "System.Int32" or "System.UInt32" => (4, 'i'),
            "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr" => (8, 'i'),
            "System.Single" => (4, 'f'), "System.Double" => (8, 'f'),
            _ => type.IsValueType ? (0, '?') : (8, 'i')
        };
    }
}
