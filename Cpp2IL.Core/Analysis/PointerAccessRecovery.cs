using System.Collections.Generic;
using System;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (BDSP fork) Unsafe game code (fixed buffers, T* parameters: Pml.PokePara.Encoder/Accessor) reads and writes through typed
// pointers; IL can too. A remaining [P + i*s + c] with P a pointer-typed local (or [n + P], an integer plus a pointer) becomes
// PointerAccess with the element type: a load's destination type when it is a scalar of exactly the native width, else the
// integer of that width (signedness from the native LDR opcode); a store's source type likewise (stind does not care about
// sign). Anything else stays an "Unmanaged memory" marker.
public static class PointerAccessRecovery
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var system = method.AppContext.SystemTypes;
        var count = 0;
        var nextIndex = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        count += FixedBufferElements(method, graph, ref nextIndex);
        // pointer arithmetic: p + n / p - n with p a typed pointer and n an integer is that pointer type (untyped results only)
        for (var grew = true; grew;)
        {
            grew = false;
            foreach (var arithmetic in graph.Instructions)
                if (arithmetic is { OpCode: OpCode.Add or OpCode.Subtract, Operands: [LocalVariable { Type: null } sumDest, var x, var y] }
                    && (x is LocalVariable { Type: PointerTypeAnalysisContext } ? x : y is LocalVariable { Type: PointerTypeAnalysisContext } && arithmetic.OpCode == OpCode.Add ? y : null) is LocalVariable { Type: { } pointerType } pointerOperand
                    // (gap-memory r21) a byte / short index too (ServerRequestGenerator.calcSendData: requestPos[i] with a byte i)
                    && (ReferenceEquals(pointerOperand, x) ? y : x) is Immediate or LocalVariable { Type.FullName: "System.Int32" or "System.Int64" or "System.UInt32" or "System.UInt64"
                        or "System.Byte" or "System.UInt16" })
                { sumDest.Type = pointerType; grew = true; }
            // (gap-battlelogic r2) a walking pointer: an untyped local whose every definition is a copy of a typed pointer or itself
            // +/- a constant (calc.RandWaza's inlined is_include over `&pinned omitWazaTbl[0]`: `mov x9, x23` per pass, `add x9, x9, #4`
            // per element, read as `ldr w11, [x9]`) is that pointer type
            if (!grew)
                foreach (var walker in graph.Instructions.Select(i => i.Destination).OfType<LocalVariable>().Where(l => l.Type == null).Distinct().ToList())
                {
                    if (method.ParameterLocals.Contains(walker)) continue;
                    TypeAnalysisContext? walked = null; var walks = true;
                    foreach (var d in graph.Instructions)
                    {
                        if (!ReferenceEquals(d.Destination, walker)) continue;
                        if (d is { OpCode: OpCode.Move, Operands: [_, LocalVariable { Type: PointerTypeAnalysisContext copiedType }] }
                            && (walked == null || walked.FullName == copiedType.FullName)) walked = copiedType;
                        else if (d is { OpCode: OpCode.Add or OpCode.Subtract, Operands: [_, LocalVariable self, Immediate] } && ReferenceEquals(self, walker)) { }
                        else { walks = false; break; }
                    }
                    if (walks && walked != null) { walker.Type = walked; grew = true; }
                }
        }
        // ... and a 64-bit integer operand of such a sum is converted to native int first (native int + int64 is no CIL)
        foreach (var block in graph.Blocks)
        foreach (var arithmetic in block.Instructions.ToArray())
        {
            if (arithmetic is not { OpCode: OpCode.Add or OpCode.Subtract, Operands: [LocalVariable { Type: PointerTypeAnalysisContext }, _, _] }) continue;
            for (var k = 1; k <= 2; k++)
            {
                if (arithmetic.Operands[k] is not LocalVariable { Type.FullName: "System.Int64" or "System.UInt64" } wideOperand) continue;
                var name = "pointer_offset_" + nextIndex;
                var native = new LocalVariable(name, new Register(null, name), system.SystemIntPtrType);
                method.Locals.Add(native);
                block.Instructions.Insert(block.Instructions.IndexOf(arithmetic),
                    new Instruction(nextIndex++, OpCode.NumericConvert, native, system.SystemIntPtrType, wideOperand.Type!, wideOperand));
                arithmetic.SetOperand(k, native);
            }
        }
        // (gap-battlelogic) two sweeps: a copy folded a pointer load into a pointer store (`ldrb w17, [x11, x15]; strb w17, [x19, x10]`
        // as one memory-to-memory move - BTL_CLIENT.sortPuttablePokemonList's swap): the first sweep takes the destination, the second
        // the source
        for (var sweep = 0; sweep < 2; sweep++)
        foreach (var block in graph.Blocks)
        foreach (var instruction in block.Instructions.ToArray())
        {
            if (sweep == 1 && instruction is not { OpCode: OpCode.Move, Operands: [PointerAccess, MemoryOperand] }) continue;
            // (BDSP fork 2026-12-02) `return *(uint*)p` folded into the return: [p] of the method's scalar return type
            // (gap-memory r21) also with an integer index register (ServerCommandQueue.scque_read1byte: `ldrb w0, [x8, w9, uxtw]`,
            // return m_buffer[m_readPtr++])
            if (instruction is { OpCode: OpCode.Return, Operands: [MemoryOperand { Base: LocalVariable { Type: PointerTypeAnalysisContext } returnPointer } returned] }
                && (returned.Index == null || returned.Index is LocalVariable { Type.FullName: "System.Int64" or "System.UInt64" or "System.Int32" or "System.UInt32" or "System.Byte" or "System.UInt16" })
                && method.ReturnType is { } returnType && Scalar(returnType) is { } returnScalar
                && (instruction.NativeReadSize == 0 || instruction.NativeReadSize == Size(returnScalar)))
            {
                instruction.SetOperand(0, new PointerAccess(returnPointer, returned.Index, returned.Index == null ? 0 : returned.Scale == 0 ? 1 : returned.Scale,
                    returned.Addend, returnType.IsEnumType ? returnScalar : returnType));
                instruction.NativeReadSize = 0;
                count++;
                continue;
            }
            if (instruction.OpCode != OpCode.Move || instruction.Operands.Count != 2) continue;
            var slot = instruction.Operands[0] is MemoryOperand ? 0 : instruction.Operands[1] is MemoryOperand ? 1 : -1;
            if (slot < 0 || instruction.Operands[slot] is not MemoryOperand memory) continue;
            var width = slot == 0 ? instruction.NativeWriteSize : instruction.NativeReadSize;
            if (width is not (1 or 2 or 4 or 8)) continue;
            LocalVariable? pointer = null; IOperand? index = null; long scale = memory.Scale;
            if (memory.Base is LocalVariable { Type: PointerTypeAnalysisContext } b) { pointer = b; index = memory.Index; }
            // (a base computed once as pointer + integer: (long)(nint)blockB + (long)i, then [that + 0x26])
            else if (memory.Base is LocalVariable sum && memory.Index == null
                && graph.Instructions.Where(i => ReferenceEquals(i.Destination, sum)).ToList() is [{ OpCode: OpCode.Add,
                    Operands: [_, LocalVariable { Type: PointerTypeAnalysisContext } summedPointer,
                        LocalVariable { Type.FullName: "System.Int64" or "System.UInt64" or "System.Int32" or "System.UInt32" or "System.Byte" or "System.UInt16" } summedIndex] }])
            { pointer = summedPointer; index = summedIndex; scale = 1; }
            else if (memory.Base is LocalVariable { Type.FullName: "System.Int64" or "System.UInt64" or "System.Int32" } n
                && memory.Index is LocalVariable { Type: PointerTypeAnalysisContext } p && memory.Scale is 0 or 1)
            { pointer = p; index = n; scale = 1; }
            if (pointer == null) continue;
            // (gap-battlelogic) an untyped loop counter every definition of which is a non-negative 31-bit constant or a mask with one
            // (`for (byte i = 0; ...; i++)` as `mov w25, wzr` / `add w8, w25, #1; and w25, w8, #0xff`, read as `ldrb [x24, x25]`:
            // BTL_CLIENT.storeMyChangePokePos / SubProc_AI_SelectPokemon / selectPokemonUI_Core over recvData[i + 1]): an Int32
            if (index is LocalVariable { Type: null } untypedIndex && !method.ParameterLocals.Contains(untypedIndex)
                && graph.Instructions.Where(i => ReferenceEquals(i.Destination, untypedIndex)).ToList() is { Count: > 0 } indexDefinitions
                && indexDefinitions.All(d => d is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: >= 0 and <= int.MaxValue }] }
                    or { OpCode: OpCode.And, Operands: [_, _, Immediate { Value: >= 0 and <= int.MaxValue }] }))
                untypedIndex.Type = system.SystemInt32Type;
            // (gap-battlelogic r3) ... or an untyped byte-offset web: every definition of every member a non-negative constant, a mask
            // with one, or a sum of members, non-negative constants and unsigned 8/16/32-bit locals (rec.Reader.GetTurnCount walks a
            // record stream as `ldrb w12, [x8, x10]; and x11, x12, #0xf; add x10, x10, x11` and `add x10, x10, w13, uxtw #3; add x10,
            // x10, #1`, compared with the uint m_dataSize): UInt32 - the offsets of a stream no longer than a uint size
            else if (index is LocalVariable { Type: null } webIndex && !method.ParameterLocals.Contains(webIndex)
                && UnsignedOffsetWeb(graph, webIndex, method) is { } web)
                foreach (var member in web) member.Type = system.SystemUInt32Type;
            if (index != null && index is not LocalVariable { Type.FullName: "System.Int64" or "System.UInt64" or "System.Int32" or "System.UInt32" or "System.Byte" or "System.UInt16" }) continue;
            if (index != null && scale == 0) scale = 1;
            var other = instruction.Operands[1 - slot];
            TypeAnalysisContext? element = null;
            // (BDSP fork) or a field read straight into the store (*data = m_battleResultContext, a BTL_RESULT_CONTEXT* field)
            var otherType = other switch { LocalVariable l => l.Type, FieldReference { Field.FieldType: var f } => f, _ => null };
            // the pointer's own element type when it is a scalar of exactly this width (uint* code; *code)
            var pointee = ((PointerTypeAnalysisContext)pointer.Type!).ElementType;
            var pointeeScalar = pointee != null && pointee.FullName != "System.Void" ? Scalar(pointee) : null;
            // a struct pointee: the field at the addend - a fixed buffer's element (<x>e__FixedBuffer.FixedElementField) or a scalar
            if (pointee != null && pointee.IsValueType && pointeeScalar == null && pointee.FullName != "System.Void"
                && FieldElement(pointee, memory.Addend, width) is { } fieldElement) { pointee = fieldElement; pointeeScalar = Scalar(fieldElement); }
            if (otherType != null && Scalar(otherType) is { } s && Size(s) == width) element = otherType.IsEnumType ? s : otherType;
            // (gap-battlelogic r4) a pointer moved through memory as itself: the other side's pointer type before the pointee's scalar
            // (Net.Client.sendToClientCore read a byte* out of a ulong* slot as ldobj UInt64 into its byte* local - "stores I8 into I")
            else if (otherType is PointerTypeAnalysisContext && width == 8) element = otherType;
            else if (pointeeScalar != null && Size(pointeeScalar) == width
                && (slot == 1 ? other is LocalVariable dest && graph.Instructions.Count(i => ReferenceEquals(i.Destination, dest)) == 1
                    : other is Immediate || otherType == null || Scalar(otherType) != null))
            {
                element = pointee!.IsEnumType ? pointeeScalar : pointee;
                if (slot == 1) ((LocalVariable)other).Type = element;
            }
            else if (otherType is PointerTypeAnalysisContext && width == 8) element = otherType;
            else if (slot == 1 && otherType == null || slot == 0 && (other is Immediate
                || otherType?.FullName is "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.Int16" or "System.UInt16" or "System.Byte" or "System.SByte"))
                element = width switch
                {
                    1 => slot == 1 && !Unsigned(method.AppContext, instruction.NativeAddress) ? system.SystemSByteType : system.SystemByteType,
                    2 => slot == 1 && !Unsigned(method.AppContext, instruction.NativeAddress) ? system.SystemInt16Type : system.SystemUInt16Type,
                    4 => slot == 1 && !Unsigned(method.AppContext, instruction.NativeAddress) ? system.SystemInt32Type : system.SystemUInt32Type,
                    _ => system.SystemInt64Type,
                };
            // a load into an integer local of another width (several definitions, typed nint): load the width, then convert
            LocalVariable? convertInto = null;
            // (gap-memory r13) also an integer / enum local of another width (BTL_CLIENT.expandServerResult: `ldrh w19, [p, #2]`
            // into a BtlResult, `ldrh w1, [p]` into the byte client id argument): the width's integer, then converted
            if (element == null && slot == 1 && other is LocalVariable { Type: { } destType } multi
                && (destType.FullName is "System.IntPtr" or "System.UIntPtr" or "System.Int64" or "System.UInt64" or "System.Int32" or "System.UInt32"
                    || Scalar(destType)?.FullName is "System.Int64" or "System.UInt64" or "System.Int32" or "System.UInt32" or "System.Int16"
                        or "System.UInt16" or "System.Byte" or "System.SByte"))
            {
                var unsignedLoad = Unsigned(method.AppContext, instruction.NativeAddress);
                element = width switch
                {
                    1 => unsignedLoad ? system.SystemByteType : system.SystemSByteType,
                    2 => unsignedLoad ? system.SystemUInt16Type : system.SystemInt16Type,
                    4 => unsignedLoad ? system.SystemUInt32Type : system.SystemInt32Type,
                    _ => system.SystemInt64Type,
                };
                convertInto = multi;
            }
            if (element == null) continue;
            if (convertInto != null)
            {
                var name = "pointer_load_" + nextIndex;
                var loaded = new LocalVariable(name, new Register(null, name), element);
                method.Locals.Add(loaded);
                instruction.SetOperand(0, loaded);
                instruction.SetOperand(1, new PointerAccess(pointer, index, scale, memory.Addend, element));
                instruction.NativeReadSize = 0;
                block.Instructions.Insert(block.Instructions.IndexOf(instruction) + 1,
                    new Instruction(nextIndex++, OpCode.NumericConvert, convertInto, convertInto.Type!, element, loaded));
                count++;
                continue;
            }
            // a narrower store of a wider integer (str w8 of a 64-bit value): narrow it explicitly first
            if (slot == 0 && other is LocalVariable { Type: { } wideType } wide && Scalar(wideType) is { } wideScalar
                && Size(wideScalar) > width && wideScalar.FullName is "System.Int64" or "System.UInt64" or "System.Int32" or "System.UInt32"
                && Scalar(element) is { } narrowScalar && narrowScalar.FullName is not ("System.Single" or "System.Double"))
            {
                var name = "pointer_narrow_" + nextIndex;
                var narrowed = new LocalVariable(name, new Register(null, name), element);
                method.Locals.Add(narrowed);
                block.Instructions.Insert(block.Instructions.IndexOf(instruction),
                    new Instruction(nextIndex++, OpCode.NumericConvert, narrowed, element, wideType, wide));
                instruction.SetOperand(1, narrowed);
            }
            instruction.SetOperand(slot, new PointerAccess(pointer, index, scale, memory.Addend, element));
            if (slot == 1 && other is LocalVariable { Type: null } untyped) untyped.Type = element;
            if (slot == 0) instruction.NativeWriteSize = 0; else instruction.NativeReadSize = 0;
            count++;
        }
        // the pointer + index sums folded into the accesses are dead now
        if (count > 0) DeadCodeEliminator.Run(method);
        return count;
    }

    // (gap-memory r20) an element past the first of a fixed buffer inside an object or a struct (BTL_CLIENT..ctor:
    // m_syncClientTime.limitTime[1..3] = t as strh to [this + 0xDA / 0xDC / 0xDE]; element 0 resolved as FixedElementField): a raw
    // [O + off] of the element's width, off inside a `<x>e__FixedBuffer` field reached through value-type fields of O's type,
    // on the element grid -> a byref to the buffer's FixedElementField (`ref O....limitTime.FixedElementField`, interior
    // pointer arithmetic as C# emits for a movable fixed buffer) and the access through it at the element's byte offset
    // (gap-memory r22) the simplifier folds a single-use load into its store: `[A] = [P + i]` with P a typed pointer (ServerCommandQueue
    // .Read's args[i + 1] = m_buffer[m_readPtr++]: `ldrb w11, [x11, x12]; str w11, [x9, x10, lsl #2]`). The array passes take only
    // one memory side and this pass the store side first, so the copy is split back into its load and its store (each keeping its
    // native width) before the array passes run; the load's value is typed by Run.
    public static int SplitPointerSourceCopies(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var count = 0;
        foreach (var block in graph.Blocks)
        foreach (var copy in block.Instructions.ToArray())
        {
            if (copy is not { OpCode: OpCode.Move, Operands: [MemoryOperand target, MemoryOperand { Base: LocalVariable { Type: PointerTypeAnalysisContext } } source] }
                || copy.NativeReadSize is not (1 or 2 or 4 or 8) || copy.NativeWriteSize is not (1 or 2 or 4 or 8)
                || target.Base is LocalVariable { Type: PointerTypeAnalysisContext }) continue;
            var name = "pointerRead" + copy.Index;
            var value = new LocalVariable(name, new Register(null, name), null);
            method.Locals.Add(value);
            var load = new Instruction(copy.Index, OpCode.Move, value, source) { NativeReadSize = copy.NativeReadSize, NativeAddress = copy.NativeAddress };
            copy.SetOperand(1, value);
            copy.NativeReadSize = 0;
            block.Instructions.Insert(block.Instructions.IndexOf(copy), load);
            foreach (var branch in graph.Instructions)
            for (var s = 0; s < branch.Operands.Count; s++)
                if (ReferenceEquals(branch.Operands[s], copy)) branch.SetOperand(s, load);
            count++;
        }
        return count;
    }

    private static int FixedBufferElements(MethodAnalysisContext method, Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, ref int nextIndex)
    {
        var count = 0;
        foreach (var block in graph.Blocks)
        foreach (var instruction in block.Instructions.ToArray())
        {
            if (instruction.OpCode != OpCode.Move || instruction.Operands.Count != 2) continue;
            // (gap-battlelogic r2) a coalesced memory-to-memory copy (`[dest + 8] = [src + 8]`: ServerSendData.CLIENT_LIMIT_TIME_Copy's
            // last element of a 5-ushort fixed buffer, `ldrh w9, [x1, #8]; strh w9, [x0, #8]`) has a buffer element on each side
            for (var side = 0; side < 2; side++)
            {
            var store = side == 0;
            if (instruction.Operands[side] is not MemoryOperand) continue;
            var memory = (MemoryOperand)instruction.Operands[side];
            var width = store ? instruction.NativeWriteSize : instruction.NativeReadSize;
            // (gap-memory r21) or an element picked by a register index: [O + (i << k) + off] through p = O + (i << k) defined once
            // (BTL_CLIENT.cmdLimit_Start: m_syncClientTime.limitTime[m_myID], `add x8, x0, w8, lsl #1; ldrh w2, [x8, #0xd8]`)
            LocalVariable? elementIndex = null;
            if (memory is { Base: LocalVariable indexedBase, Index: null } && indexedBase.Type == null
                && graph.Instructions.Where(i => ReferenceEquals(i.Destination, indexedBase)).ToList() is [{ OpCode: OpCode.Add, Operands: [_, LocalVariable addRoot, LocalVariable addShifted] }]
                && graph.Instructions.Where(i => ReferenceEquals(i.Destination, addShifted)).ToList() is [{ OpCode: OpCode.ShiftLeft,
                    Operands: [_, LocalVariable { Type.FullName: "System.Byte" or "System.UInt16" or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" } shiftedIndex, Immediate { Value: >= 0 and < 4 } shiftBy] }]
                && (1 << (int)shiftBy.Value) == width && !ReferenceEquals(addRoot, indexedBase))
            {
                memory = new MemoryOperand(addRoot, null, memory.Addend, 0);
                elementIndex = shiftedIndex;
            }
            // (gap-battlelogic r3) a byte element indexed without a shift: p = O + i (BTL_CLIENT.SubProc_UI_RaidBossCapture_Result's
            // m_raidBossCaptureResult.isCaptured[m_myID]: `add x9, x8, w9, uxtb; ldrb w9, [x9, #0x10]`)
            else if (width == 1 && memory is { Base: LocalVariable byteIndexedBase, Index: null } && byteIndexedBase.Type == null
                && graph.Instructions.Where(i => ReferenceEquals(i.Destination, byteIndexedBase)).ToList() is [{ OpCode: OpCode.Add, Operands: [_, LocalVariable unshiftedRoot, LocalVariable unshiftedIndex] }]
                && unshiftedIndex.Type?.FullName is "System.Byte" or "System.UInt16" or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64"
                && !ReferenceEquals(unshiftedRoot, byteIndexedBase))
            {
                memory = new MemoryOperand(unshiftedRoot, null, memory.Addend, 0);
                elementIndex = unshiftedIndex;
            }
            // (gap-battlelogic r3) the root itself an untyped O + c with O typed (`add x8, x0, #0xe2` = &this.m_raidBossCaptureResult): [O + c + ...]
            if (elementIndex != null && memory is { Base: LocalVariable { Type: null } offsetRoot }
                && graph.Instructions.Where(i => ReferenceEquals(i.Destination, offsetRoot)).ToList() is [{ OpCode: OpCode.Add, Operands: [_, LocalVariable { Type: not null } typedRoot, Immediate { Value: >= 0 and < 0x10000 } rootOffset] }])
                memory = new MemoryOperand(typedRoot, null, memory.Addend + rootOffset.Value, 0);
            // (gap-battlelogic r2) or the index scaled inside the operand: [O + i*w + off] (BTL_CLIENT.SubProc_UI_SyncClientLimitTime's
            // prevLimitTime.limitTime[clientID]: `ldrh w23, [x20, x8, lsl #1]` through a ref CLIENT_LIMIT_TIME)
            // (a byte element: the index may stand first, [i + O] - SubProc_UI_RaidBossCapture_Result's isThrow[m_myID])
            if (elementIndex == null && width == 1 && memory is { Base: LocalVariable { Type.FullName: "System.Byte" or "System.UInt16" or "System.Int32"
                    or "System.UInt32" or "System.Int64" or "System.UInt64" } byteIndex, Index: LocalVariable { Type: ByRefTypeAnalysisContext or { IsValueType: false } } byteRoot }
                && memory.Scale is 0 or 1)
                memory = new MemoryOperand(byteRoot, byteIndex, memory.Addend, 1);
            if (elementIndex == null && memory is { Base: LocalVariable, Index: LocalVariable { Type.FullName: "System.Byte" or "System.UInt16"
                    or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" } scaledIndex } && (memory.Scale == width || width == 1 && memory.Scale == 0))
            {
                memory = new MemoryOperand(memory.Base, null, memory.Addend, 0);
                elementIndex = scaledIndex;
            }
            if (memory is not { Base: LocalVariable { Type: { } rootType } root, Index: null, Addend: var offset } || width <= 0 || offset < 0) continue;
            TypeAnalysisContext? owner = rootType switch
            {
                ByRefTypeAnalysisContext { ElementType: { IsValueType: true } e } => e,
                // (gap-battlelogic r4) a frame struct local itself ([root + k] of an escaped root's fixed buffer element)
                { IsValueType: true, IsEnumType: false } v when !TypeSizes.IsScalarValueType(v) && !v.HasAnyGenericParameters()
                    && v is not GenericInstanceTypeAnalysisContext => v,
                { IsValueType: false } t when t is not (SzArrayTypeAnalysisContext or ArrayTypeAnalysisContext or PointerTypeAnalysisContext
                    or RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext) && !t.HasAnyGenericParameters()
                    && t is not GenericInstanceTypeAnalysisContext && t.FullName != "System.Object" => t,
                _ => null,
            };
            if (owner == null || FixedBuffer(owner, offset, width, 0) is not var (bufferStart, element)) continue;
            if (NestedFieldAccess.FindInMemory(owner, root, bufferStart, width, method) is not { } first
                || first.Field.Name != "FixedElementField" || !ReferenceEquals(first.Field.FieldType, element)) continue;
            var name = "fixed_element_" + nextIndex;
            var address = new LocalVariable(name, new Register(null, name), new ByRefTypeAnalysisContext(element));
            method.Locals.Add(address);
            block.Instructions.Insert(block.Instructions.IndexOf(instruction), new Instruction(nextIndex++, OpCode.Move, address, new AddressOf(first)));
            instruction.SetOperand(store ? 0 : 1, new PointerAccess(address, elementIndex, elementIndex == null ? 0 : width, offset - bufferStart, element));
            if (store) instruction.NativeWriteSize = 0; else instruction.NativeReadSize = 0;
            // (gap-battlelogic r2) an untyped register loaded from the element is of the element type (it was typed Object:
            // SubProc_UI_SyncClientLimitTime's prevLimitTime.limitTime[clientID])
            // (as the typed-pointer path below does for its loads)
            if (!store && instruction.Operands[0] is LocalVariable { Type: null } loadedElement && !method.ParameterLocals.Contains(loadedElement))
                loadedElement.Type = element;
            count++;
            }
        }
        return count;
    }

    // the start of the fixed buffer holding [offset, offset + width) on its element grid, and its element type
    private static (long Start, TypeAnalysisContext Element)? FixedBuffer(TypeAnalysisContext owner, long offset, int width, int depth)
    {
        if (depth > 6) return null;
        for (var type = owner; type != null; type = owner.IsValueType ? null : type.BaseType)
        {
            if (type.HasAnyGenericParameters() || type is GenericInstanceTypeAnalysisContext) return null;
            foreach (var field in type.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0))
            {
                var fieldType = field.FieldType;
                if (!fieldType.IsValueType || fieldType.IsEnumType || TypeSizes.IsScalarValueType(fieldType) || field.Offset < 0) continue;
                var size = Size(fieldType);
                if (offset < field.Offset || offset + width > field.Offset + size) continue;
                if (fieldType.Name.Contains("e__FixedBuffer") && fieldType.Fields.Where(f => !f.IsStatic).ToList() is [var element]
                    && Scalar(element.FieldType) is { } scalar && Size(scalar) == width && (offset - field.Offset) % width == 0)
                    return (field.Offset, element.FieldType);
                return FixedBuffer(fieldType, offset - field.Offset, width, depth + 1) is var (inner, innerElement)
                    ? (inner + field.Offset, innerElement) : null;
            }
        }
        return null;
    }

    private static TypeAnalysisContext? FieldElement(TypeAnalysisContext owner, long offset, int width)
    {
        foreach (var field in owner.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0))
        {
            var type = field.FieldType;
            var size = type.IsValueType ? Size(type.IsEnumType ? type.EnumUnderlyingType ?? type : type) : 8;
            if (offset < field.Offset || offset >= field.Offset + size) continue;
            if (Scalar(type) is { } scalar) return field.Offset == offset && Size(scalar) == width ? type : null;
            // fixed buffer: one FixedElementField, the buffer's elements of its type from the field's start
            if (type.Name.Contains("e__FixedBuffer") && type.Fields.Where(f => !f.IsStatic).ToList() is [var element]
                && Scalar(element.FieldType) is { } elementScalar && Size(elementScalar) == width && (offset - field.Offset) % width == 0)
                return element.FieldType;
            return null;
        }
        return null;
    }

    private static TypeAnalysisContext? Scalar(TypeAnalysisContext t)
    {
        var s = t.IsEnumType ? t.EnumUnderlyingType : t;
        return s != null && TypeSizes.IsScalarValueType(s) ? s : null;
    }

    private static long Size(TypeAnalysisContext t) => TypeSizes.UnboxedSize(t, 8);

    // ldrb/ldrh/ldr w with opc = 01 zero-extends; LDRSB/LDRSH (opc = 1x) sign-extend; 64-bit loads have no sign
    private static bool Unsigned(ApplicationAnalysisContext app, ulong address)
    {
        if (address == 0 || app.Binary is not LibCpp2IL.NintendoSwitch.NsoFile nso || nso.ReadOnlyMappedData(address, 4) is not { } word) return true;
        var w = BitConverter.ToUInt32(word, 0);
        if (((w >> 27) & 7) != 7 || ((w >> 26) & 1) != 0) return true;
        return ((w >> 22) & 3) == 1;
    }

    private static List<LocalVariable>? UnsignedOffsetWeb(Cpp2IL.Core.Graphs.ISILControlFlowGraph graph, LocalVariable start, MethodAnalysisContext method)
    {
        var web = new List<LocalVariable> { start };
        var pending = new Queue<LocalVariable>(web);
        while (pending.Count > 0)
        {
            var local = pending.Dequeue();
            var definitions = graph.Instructions.Where(i => ReferenceEquals(i.Destination, local)).ToList();
            if (definitions.Count == 0) return null;
            foreach (var d in definitions)
            {
                IEnumerable<IOperand> sources;
                switch (d)
                {
                    case { OpCode: OpCode.Move, Operands: [_, Immediate { Value: >= 0 and <= int.MaxValue }] }: continue;
                    case { OpCode: OpCode.And, Operands: [_, LocalVariable, Immediate { Value: >= 0 and <= 0xFFFF }] }: continue;
                    case { OpCode: OpCode.Add, Operands: [_, var a, var b] }: sources = [a, b]; break;
                    case { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] }: sources = [copied]; break;
                    default: return null;
                }
                foreach (var source in sources)
                {
                    if (source is Immediate { Value: >= 0 and <= int.MaxValue }) continue;
                    if (source is not LocalVariable s) return null;
                    if (s.Type?.FullName is "System.UInt32" or "System.UInt16" or "System.Byte") continue;
                    if (s.Type != null || method.ParameterLocals.Contains(s)) return null;
                    if (!web.Contains(s)) { if (web.Count > 16) return null; web.Add(s); pending.Enqueue(s); }
                }
            }
        }
        return web;
    }
}
