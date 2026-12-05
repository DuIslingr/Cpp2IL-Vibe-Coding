using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// Normalize exact scalar stores into already-proven aggregate stack storage
// BEFORE SSA/DCE can discard independently named sibling slots. The existing
// metadata resolver subsequently binds [aggregate+offset] to the actual field.
// No guessed layouts, inferred struct types or synthesized initialization.
public static class AddressedStackFieldStoreRecovery
{
    public static int Run(MethodAnalysisContext method)
        =>method.AppContext.InstructionSet is Cpp2IL.Core.InstructionSets.NewArmV8InstructionSet
            && method.AppContext.Binary.PointerSizeBytes==8
            ? Recover(method.ControlFlowGraph!)+EscapedRootSlots(method.ControlFlowGraph!,ReceiverRoots(method)):0;

    // (gap-memory r27) a read of the slot at `at` (width bytes inside the root) that some path reaches from a write SSA does not
    // connect to it - an instruction taking &root (a callee writes through it), a store [root + k] over its bytes, or a store of
    // another slot name over them - with no store of the slot itself covering the bytes on the way (backward from the read)
    private static bool StaleRead(ISILControlFlowGraph graph,Register root,int basis,Instruction read,int at,int width)
    {
        // null: not a writer of the read's bytes; true: a writer SSA misses; false: the slot's own covering store
        bool? Writer(Instruction i)
        {
            if(i.Operands.Any(o=>o is AddressOf {Target:Register a} && a.Name==root.Name))return true;
            if(i.OpCode!=OpCode.Move || i.Operands.Count!=2)return i.IsCall && i.Destination is Register d0 && Offset(d0,out var c0) && c0<at+width && c0>=basis ? true : null;
            if(i.Operands[0] is MemoryOperand {Base:Register mb} m && mb.Name==root.Name)
                return basis+m.Addend<at+width && basis+m.Addend+System.Math.Max(i.NativeWriteSize,1)>at ? true : null;
            if(i.Operands[0] is Register d && Offset(d,out var o) && o<at+width && o+System.Math.Max(i.NativeWriteSize,1)>at)
                return o==at && i.NativeWriteSize>=width ? false : true;
            return null;
        }
        var home=graph.Blocks.First(b=>b.Instructions.Contains(read));
        var seen=new HashSet<Block>();
        var work=new Stack<(Block Block,int From)>();
        work.Push((home,home.Instructions.IndexOf(read)-1));
        while(work.Count>0)
        {
            var (block,from)=work.Pop();
            var stopped=false;
            for(var n=from;n>=0 && !stopped;n--)
                switch(Writer(block.Instructions[n])){case true:return true;case false:stopped=true;break;}
            if(stopped)continue;
            foreach(var p in block.Predecessors)if(seen.Add(p))work.Push((p,p.Instructions.Count-1));
        }
        return false;
    }

    // whether one of `targets` can run after an instruction that takes &root (forward over the CFG from each such instruction)
    private static bool ReachedFromEscape(ISILControlFlowGraph graph,Register root,HashSet<Instruction> targets)
    {
        var seen=new HashSet<Block>();
        var work=new Stack<Block>();
        foreach(var block in graph.Blocks)
        {
            var at=block.Instructions.FindIndex(i=>i.Operands.Any(o=>o is AddressOf {Target:Register a} && a.Name==root.Name));
            if(at<0)continue;
            if(block.Instructions.Skip(at+1).Any(targets.Contains))return true;
            foreach(var successor in block.Successors)work.Push(successor);
        }
        while(work.Count>0)
        {
            var block=work.Pop();
            if(!seen.Add(block))continue;
            if(block.Instructions.Any(targets.Contains))return true;
            foreach(var successor in block.Successors)work.Push(successor);
        }
        return false;
    }

    // (gap-memory r17) frame structs whose address is the receiver of a direct call of an instance method of their value type
    // (new ValueTuple<string, ValueID>(...) built in place: `x0 = &tmp; bl ValueTuple..ctor`): the callee writes them through it
    private static (Register Slot,TypeAnalysisContext Type)[] ReceiverRoots(MethodAnalysisContext method)
    {
        var roots=new List<(Register Slot,TypeAnalysisContext Type)>();
        foreach(var block in method.ControlFlowGraph!.Blocks)
        for(var index=0;index<block.Instructions.Count;index++)
        {
            if(block.Instructions[index] is not {OpCode:OpCode.Move,Operands:[Register {Name:"X0"},AddressOf {Target:Register slot}]}
                || !Offset(slot,out _))continue;
            for(var next=index+1;next<block.Instructions.Count;next++)
            {
                var call=block.Instructions[next];
                if(!call.IsCall)
                {
                    if(call.Destination is Register {Name:"X0"})break;
                    continue;
                }
                if(call.Operands.Count>0 && call.Operands[0] is Immediate target
                    && method.AppContext.MethodsByAddress.TryGetValue(target.UnsignedValue,out var callees) && callees.Count>0
                    && callees.All(c=>!c.IsStatic && c.DeclaringType is {IsValueType:true,IsEnumType:false})
                    && callees.Select(c=>c.DeclaringType!).Distinct().ToArray() is [var owner, ..] owners
                    && owners.All(o=>!o.HasAnyGenericParameters())
                    // (a body shared by instantiations - ValueTuple<string, ValueID> and another enum's - only when every one of them
                    // lays the bytes out the same: the slots are rewritten by layout only, no type is given)
                    && Layout(owner) is { } first && owners.Skip(1).All(o=>Layout(o) is { } other && other.Size==first.Size
                        && other.Leaves.SequenceEqual(first.Leaves)))
                    roots.Add((slot,owner));
                break;
            }
        }
        return roots.GroupBy(r=>r.Slot.Name).Where(g=>g.Select(r=>Layout(r.Type)?.Size).Distinct().Count()==1).Select(g=>g.First()).ToArray();
    }

    // every field of a struct at any nesting depth (nested struct fields and their leaves) with its offset and size
    private static List<(long Offset,long Size)>? FieldSpans(TypeAnalysisContext type,long at=0,int depth=0)
    {
        if(depth>6)return null;
        IEnumerable<(TypeAnalysisContext Type,long Offset)> fields;
        if(type is GenericInstanceTypeAnalysisContext)
        {
            if(ClosedGenericValueLayout.LayoutFields(type,8) is not { } closed)return null;
            fields=closed.Fields.Select(f=>(f.Field.FieldType,f.Offset));
        }
        else fields=type.Fields.Where(f=>!f.IsStatic && (f.Attributes&System.Reflection.FieldAttributes.Literal)==0).Select(f=>(f.FieldType,(long)f.Offset));
        var spans=new List<(long,long)>();
        foreach(var (ft,offset) in fields)
        {
            if(ft.IsValueType && !ft.IsEnumType && !TypeSizes.IsScalarValueType(ft))
            {
                if(Layout(ft,depth+1) is not { } inner || FieldSpans(ft,at+offset,depth+1) is not { } nested)return null;
                spans.Add((at+offset,inner.Size));
                spans.AddRange(nested);
            }
            else spans.Add((at+offset,!ft.IsValueType?8:TypeSizes.UnboxedSize(ft.IsEnumType?ft.EnumUnderlyingType??ft:ft,8)));
        }
        return spans;
    }

    // a framework (System.*) struct with a non-public instance field (Nullable<T>.has_value): its leaves are private fields another
    // runtime names differently, so nothing may name them; ValueTuple's Item1/Item2 are public and name the same everywhere
    internal static bool PrivateFrameworkLayout(TypeAnalysisContext type)
    {
        var definition=type is GenericInstanceTypeAnalysisContext g ? g.GenericType : type;
        return definition.Namespace is {} ns && (ns=="System" || ns.StartsWith("System.",StringComparison.Ordinal))
            && definition.Fields.Any(f=>!f.IsStatic && (f.Attributes&System.Reflection.FieldAttributes.FieldAccessMask)!=System.Reflection.FieldAttributes.Public);
    }

    // every scalar / reference leaf of a struct (closed generics by their per-instantiation layout) and the struct's size
    internal static (List<(long Offset,long Size)> Leaves,long Size)? Layout(TypeAnalysisContext type,int depth=0)
    {
        if(depth>6)return null;
        if(type is GenericInstanceTypeAnalysisContext)
        {
            if(ClosedGenericValueLayout.LayoutFields(type,8) is not { } closed)return null;
            var (fields,size)=closed;
            var leaves=new List<(long,long)>();
            foreach(var field in fields)
            {
                var ft=field.Field.FieldType;
                if(ft.IsValueType && !ft.IsEnumType && !TypeSizes.IsScalarValueType(ft))
                {
                    if(Layout(ft,depth+1) is not { } inner)return null;
                    leaves.AddRange(inner.Leaves.Select(l=>(l.Offset+field.Offset,l.Size)));
                }
                else leaves.Add((field.Offset,field.Size));
            }
            return (leaves,size);
        }
        return ConstantStoreLaneRecovery.LeafRanges(type) is { } plain && TypeSizes.UnboxedSize(type,8) is var plainSize and >0
            ? (plain,plainSize):null;
    }

    internal static int Recover(ISILControlFlowGraph graph)
        =>Recover(graph,[]);

    internal static int Recover(ISILControlFlowGraph graph,IEnumerable<(Register Slot,TypeAnalysisContext Type)> contracts)
    {
        var roots=graph.Instructions.Where(i=>i is {OpCode:OpCode.Move,Operands:[Register,DefaultStructValue]})
            .Select(i=>(Slot:(Register)i.Operands[0],Type:((DefaultStructValue)i.Operands[1]).Type))
            .Concat(contracts)
            .Where(x=>Offset(x.Slot,out _) && x.Type.IsValueType && !x.Type.HasAnyGenericParameters()
                && !TypeSizes.IsScalarValueType(x.Type)
                && graph.Instructions.Any(i=>i.Operands.Any(o=>o is AddressOf {Target:Register slot} && slot.Number==x.Slot.Number)))
            .GroupBy(x=>x.Slot.Name).Where(g=>g.Select(x=>x.Type).Distinct().Count()==1)
            .Select(g=>g.First()).ToArray();
        var changed=0;
        var serial=graph.Instructions.Select(i=>i.Index).DefaultIfEmpty(0).Max()+1;
        // (gap-verify r3) roots some of whose inner bytes are read through a slot of their own (what SiblingLoads rebinds): their
        // zero stores may span padding (see Pieces)
        var innerRead=roots.Where(r=>Offset(r.Slot,out var b) && TypeSizes.UnboxedSize(r.Type,8) is var sz and >0
            && graph.Instructions.Any(i=>i is {OpCode:OpCode.Move,Operands:[Register,Register read],NativeReadSize:>0}
                && Offset(read,out var at) && at>b && at<b+sz)).Select(r=>r.Slot.Name).ToHashSet();
        // ... and only padding bytes no read ever covers (a whole-copy read of [root] as 8 bytes over an int and its padding -
        // PokemonMaskController.Register's MaskAndCore argument copy - needs those bytes' zero to stay proven)
        var readBytes=new HashSet<int>();
        foreach(var i in graph.Instructions)
            if(i is {OpCode:OpCode.Move,NativeReadSize:>0} && i.Operands.Count==2)
            {
                var from=i.Operands[1] switch
                {
                    Register r when Offset(r,out var at)=>at,
                    MemoryOperand {Base:Register mb,Index:null} m when Offset(mb,out var at2)=>at2+(int)m.Addend,
                    _=>int.MinValue,
                };
                if(from!=int.MinValue)for(var k=0;k<i.NativeReadSize;k++)readBytes.Add(from+k);
            }
        var tracePadding=Environment.GetEnvironmentVariable("CPP2IL_TRACE_PADDING")=="1";
        bool PaddingUnread(int at)
        {
            if(tracePadding && readBytes.Contains(at))Console.Error.WriteLine($"padding byte {at:X} read: kept");
            return !readBytes.Contains(at);
        }
        foreach(var block in graph.Blocks)
        for(var index=0;index<block.Instructions.Count;index++)
        {
            var instruction=block.Instructions[index];
            if(instruction is not {OpCode:OpCode.Move,Operands:[Register slot,var value],NativeWriteSize:1 or 2 or 4 or 8 or 16}
                || value is not (Register or Immediate or FloatLiteral or DoubleLiteral)
                || !Offset(slot,out var written))continue;
            var matches=new List<(Register Root,List<Piece> Pieces)>();
            foreach(var root in roots)
                if(Pieces(block,index,root.Slot,root.Type,innerRead.Contains(root.Slot.Name)?PaddingUnread:null) is { } pieces)matches.Add((root.Slot,pieces));
            if(matches.Count!=1)continue;
            var match=matches[0];var first=match.Pieces[0];
            instruction.SetOperands(new MemoryOperand(match.Root,addend:first.Offset),first.Value);
            instruction.NativeWriteSize=first.Width;instruction.NativeZeroSize=0;
            var more=match.Pieces.Skip(1).Select(piece=>new Instruction(serial++,OpCode.Move,
                new MemoryOperand(match.Root,addend:piece.Offset),piece.Value){NativeWriteSize=piece.Width}).ToArray();
            block.Instructions.InsertRange(index+1,more);index+=more.Length;
            changed++;
        }
        changed+=SiblingLoads(graph,roots);
        // (r17) only for the by-ref argument roots the caller proved (contracts: `ref T` parameters of the calls), not for every
        // zero-initialized struct slot whose address is taken somewhere (receivers of BCL constructors: Nullable<T> pieces named
        // as its private has_value)
        var contractNames=contracts.Select(c=>c.Slot.Name).ToHashSet();
        changed+=EscapedRootSlots(graph,roots.Where(r=>contractNames.Contains(r.Slot.Name)).ToArray());
        return changed;
    }

    // (gap-memory r17, e2e boot: GameController.UpdateNpadState) `state = npadState; Npad.GetState(ref state, ...); npadState =
    // state`: the copies in and out are 8-byte register pieces, and the pieces that are no single scalar leaf (an
    // AnalogStickState's x and y, a 4-byte enum and its padding) kept frame slots of their own (stack_-60/-58/-50) beside the
    // root's [root + k] accesses. SSA names slots by start offset, so the copy out read those slots' values from BEFORE the call
    // that wrote the root through its address (stale sticks and attributes). For a root whose address is taken, every remaining
    // direct access of a slot strictly inside it - a plain move of 1..16 bytes covering whole leaves of the root's type (padding
    // allowed), never cutting one - becomes [root + k] of the same width, so all of them read and write the root's own storage.
    // All or nothing per root: any other mention of such a slot (its address, an operand of something else), or an access that
    // cuts a leaf or sticks out of the root, leaves the root as it was.
    private static int EscapedRootSlots(ISILControlFlowGraph graph,(Register Slot,TypeAnalysisContext Type)[] roots)
    {
        var changed=0;
        foreach(var root in roots)
        {
            if(!Offset(root.Slot,out var basis))continue;
            // never a framework struct with private fields (Nullable<T>: its leaves are private fields another runtime names
            // differently); one whose instance fields are all public (ValueTuple's Item1, Item2) names them the same everywhere
            if(PrivateFrameworkLayout(root.Type))continue;
            if(Layout(root.Type) is not { } layout || layout.Size<=0 || layout.Size>256)continue;
            var (leaves,size)=layout;
            bool Inside(Register r,out int at)=>Offset(r,out at) && at>basis && at<basis+size;
            // the bytes must name one field (a scalar leaf or a nested struct field exactly), or one leaf followed by padding only:
            // what field resolution can name ([root + 0x10] of 8 bytes over Bounds.m_Extents.y and .z names nothing)
            var spans=FieldSpans(root.Type);
            bool WholeLeaves(long start,int width)=>width is 1 or 2 or 4 or 8 or 16 && start>=0 && start+width<=size && spans!=null
                && (spans.Any(f=>f.Offset==start && f.Size==width)
                    || leaves.Where(l=>l.Offset<start+width && l.Offset+l.Size>start).ToList() is [var only] && only.Offset==start && only.Size<width
                    // (gap-battlelogic r4) or one element of a fixed buffer field on its element grid (BTL_CLIENT
                    // .SubProc_UI_SyncClientLimitTime: prevLimitTime zeroed, passed as ref to CLIENT_LIMIT_TIME_Copy, then read as
                    // `ldrh w8, [sp, #2]` - limitTime[1]; only element 0 is a declared leaf)
                    || FixedBufferElementSpan(root.Type,start,width)
                    // (gap-verify r8) or an 8-byte piece holding two or more whole leaves (KinomiWork.PlantKinomi: `str x1, [sp, #8]`
                    // of GetGrow's second return half over minutes / _wet / _selfPlant / padding, then set_selfPlant(&grow) and
                    // `ldp x1, x2, [sp]` - the slot at sp+8 kept its own name and the read saw the stale x1)
                    );
            // (gap-verify r8) or an 8-byte piece holding two or more whole leaves (KinomiWork.PlantKinomi: `str x1, [sp, #8]` of
            // GetGrow's second return half over minutes / _wet / _selfPlant / padding, then set_selfPlant(&grow) and `ldp x1, x2,
            // [sp]` - the slot at sp+8 kept its own name and the read saw the stale x1). A write of such a piece is split into the
            // leaves later (PackedLaneFieldStoreRecovery); a read only when it is the upper half of a pair argument the call site
            // unpacks (PairArgumentWholeLocal passes the root whole) - any other use (a piecewise copy out: UpdateGrowTime's
            // arr[i] = grow) is left to the copy passes, so the root is not rewritten
            // (gap-memory r27) any such piece now: left as its own slot, the copy out of SetDefault's `grow.minutes = ..;
            // grow.wet = true` (set_wet(&grow)) read the piece's stale copy-in value (a wrong forward the marker hid). The pieces
            // become [root + 8] like every other access; InductionArrayAccessRecovery.ElementPieceCopies names the copies
            // (never a generic instance or a type nested in a framework type: List<T>.Enumerator's index / version pair)
            bool SeveralLeaves(long start,int width)=>width==8 && start>=0 && start+width<=size && root.Type is not GenericInstanceTypeAnalysisContext
                && !NestedInFramework(root.Type)
                && leaves.Where(l=>l.Offset<start+width && l.Offset+l.Size>start).ToList() is {Count:>=2} several
                && several.All(l=>l.Offset>=start && l.Offset+l.Size<=start+width && l.Size<8);
            var accesses=new List<(Instruction Instruction,int Slot,int At)>();
            // (gap-memory r27) pieces gap-verify r8 did not take (several leaves, not a pair half) and the root's own narrow accesses:
            // taken only where a several-leaves read is provably stale (StaleRead)
            var wide=new List<(Instruction Instruction,int Slot,int At)>();
            var owned=new List<(Instruction Instruction,int Slot,int At)>();
            var refused=false; var ownBad=false;
            foreach(var instruction in graph.Instructions)
            {
                for(var k=0;k<instruction.Operands.Count && !refused;k++)
                {
                    var operand=instruction.Operands[k];
                    if(operand is AddressOf {Target:Register a} && Inside(a,out _)){refused=true;break;}
                    if(operand is MemoryOperand {Base:Register mb} && Inside(mb,out _)){refused=true;break;}
                    // (gap-memory r27) the root's own name read / written narrower than the root: left as it is (the copy passes take
                    // it as the root's first bytes); one that cuts a leaf, copies slot to slot or is a register pair half vetoes the
                    // several-leaves rewrite below
                    if(operand is Register own && Offset(own,out var ownAt) && ownAt==basis && instruction.OpCode==OpCode.Move && instruction.Operands.Count==2
                        && (k==0?instruction.NativeWriteSize:instruction.NativeReadSize) is var ownWidth and >0 && ownWidth<size)
                    {
                        if(instruction.Operands[1-k] is Register {} otherSlot && Offset(otherSlot,out _)
                            || !WholeLeaves(0,ownWidth) && !SeveralLeaves(0,ownWidth) || k==1 && RegisterPairHalf(graph,instruction))ownBad=true;
                        else owned.Add((instruction,k,basis));
                        continue;
                    }
                    if(operand is not Register r || !Inside(r,out var at))continue;
                    // a plain store into the slot (operand 0) or a plain load from it (operand 1)
                    var width=k==0?instruction.NativeWriteSize:instruction.NativeReadSize;
                    if(instruction.OpCode!=OpCode.Move || instruction.Operands.Count!=2 || k==0 && instruction.Operands[1] is Register {} same && Inside(same,out _)
                        || !WholeLeaves(at-basis,width) && !SeveralLeaves(at-basis,width)){refused=true;break;}
                    if(!WholeLeaves(at-basis,width) && !(k==0 ? PairResultHalfStore(graph,instruction) : PairHalfRead(graph,instruction)))
                    {
                        if(k==1 && (RegisterPairHalf(graph,instruction) || StoredInBlock(graph,instruction))){refused=true;break;}
                        wide.Add((instruction,k,at));
                    }
                    accesses.Add((instruction,k,at));
                }
                if(refused)break;
            }
            if(refused || accesses.Count==0)continue;
            // only where the hazard is real: a read of such a slot reachable from a point that takes the root's address (a callee
            // may write the root there, which the slot's SSA name never sees)
            if(wide.Count>0)
            {
                if(ownBad || !wide.Any(a=>a.Slot==1 && StaleRead(graph,root.Slot,basis,a.Instruction,a.At,a.Instruction.NativeReadSize)))continue;
                // (the root's own narrow accesses stay: the copy passes take them as the root's first bytes, and rewriting its
                // zero-initialisation split every initobj into field stores)
            }
            var reads=accesses.Where(a=>a.Slot==1 && a.At!=basis).Select(a=>a.Instruction).ToHashSet();
            if(reads.Count==0 || !ReachedFromEscape(graph,root.Slot,reads))continue;
            foreach(var (instruction,slot,at) in accesses)
                instruction.SetOperand(slot,new MemoryOperand(root.Slot,addend:at-basis));
            changed+=accesses.Count;
        }
        return changed;
    }

    // (gap-battlelogic r4) [start, start + width) is one element of a `<x>e__FixedBuffer` field of the struct (directly or through nested
    // value-type fields), on the buffer's element grid, of exactly the element's size
    private static bool FixedBufferElementSpan(TypeAnalysisContext owner,long start,int width,int depth=0)
    {
        if(depth>4 || owner.HasAnyGenericParameters() || owner is GenericInstanceTypeAnalysisContext)return false;
        foreach(var field in owner.Fields.Where(f=>!f.IsStatic && (f.Attributes&System.Reflection.FieldAttributes.Literal)==0 && f.Offset>=0))
        {
            var type=field.FieldType;
            if(!type.IsValueType || type.IsEnumType || TypeSizes.IsScalarValueType(type))continue;
            var size=TypeSizes.UnboxedSize(type,8);
            if(start<field.Offset || start+width>field.Offset+size)continue;
            if(type.Name.Contains("e__FixedBuffer") && type.Fields.Where(f=>!f.IsStatic).ToList() is [var element]
                && element.FieldType is { } et && (et.IsEnumType ? et.EnumUnderlyingType : et) is { } scalar && TypeSizes.IsScalarValueType(scalar)
                && TypeSizes.UnboxedSize(scalar,8)==width && (start-field.Offset)%width==0)return true;
            return FixedBufferElementSpan(type,start-field.Offset,width,depth+1);
        }
        return false;
    }

    // (gap-verify r8) a store of a register whose last definition (back through single predecessors) is the projection of a call's
    // returned pair half (Arm64HfaRecovery's `X1 = pair_or_*`): GetGrow's upper half stored into the frame struct. Never an incoming
    // parameter's register (those copies are PairParameterStoreRecovery's).
    private static bool PairResultHalfStore(ISILControlFlowGraph graph,Instruction store)
    {
        if(store is not {OpCode:OpCode.Move,Operands:[_,Register {Name:var name}]})return false;
        var block=graph.Blocks.FirstOrDefault(b=>b.Instructions.Contains(store));
        var at=block?.Instructions.IndexOf(store)??-1;
        for(var hops=0;block!=null && hops<4;hops++)
        {
            for(var k=at-1;k>=0;k--)
            {
                var i=block.Instructions[k];
                if(i.IsCall)return false;
                // (the projection follows the call it projects: its block's single predecessor ends with that call - an incoming
                // pair parameter's projection opens the method instead)
                if(i.Destination is Register {Name:var written} && written==name)
                    return i is {OpCode:OpCode.Move,Operands:[_,Register {Name:var from}]} && from.StartsWith("pair_or_",StringComparison.Ordinal)
                        && block.Predecessors is [var caller] && caller.Instructions.LastOrDefault(c=>c.OpCode is not (OpCode.Nop or OpCode.Jump)) is {IsCall:true};
            }
            if(block.Predecessors.Count!=1)return false;
            block=block.Predecessors[0];at=block.Instructions.Count;
        }
        return false;
    }

    // (gap-verify r8) a type declared inside a System.* type (its own namespace is empty)
    private static bool NestedInFramework(TypeAnalysisContext type)
    {
        var definition=type is GenericInstanceTypeAnalysisContext g ? g.GenericType : type;
        for(var depth=0;definition!=null && depth<8;depth++,definition=definition.DeclaringType)
            if(definition.Namespace is {} ns && (ns=="System" || ns.StartsWith("System.",StringComparison.Ordinal)))return true;
        return false;
    }

    // (gap-verify r8) a load whose register is read, before it is written again in its block, only by the unpacking of a pair argument
    // (Arm64HfaRecovery's `pair_bits_* = (ulong)X[n]`)
    // (gap-memory r27) a load into an argument / return register whose first reader in its block is the Return or a call (the
    // struct returned or passed whole in registers: GetStatueRect's `ldp x0, x1, [sp]; ret` of a RectInt) - the pair passes
    // take those as the whole local; its root stays as it was
    private static bool RegisterPairHalf(ISILControlFlowGraph graph,Instruction load)
    {
        if(load.Destination is not Register {Name:var name} || name.Length!=2 || name[0]!='X' || name[1]<'0' || name[1]>'7')return false;
        var block=graph.Blocks.FirstOrDefault(b=>b.Instructions.Contains(load));
        if(block==null)return false;
        for(var k=block.Instructions.IndexOf(load)+1;k<block.Instructions.Count;k++)
        {
            var i=block.Instructions[k];
            if(i.OpCode==OpCode.Return || i.IsCall)return true;
            if(i.Operands.Skip(i.Destination!=null?1:0).Any(o=>o is Register r && r.Name==name || o is MemoryOperand m && (m.Base is Register {Name:var b} && b==name || m.Index is Register {Name:var x} && x==name)))return false;
            if(i.Destination is Register {Name:var written} && written==name)return false;
        }
        return false;
    }

    // (gap-memory r27) a load whose register is next read, in its block, by a store of it to memory (`ldp x11, x10, [sp]; stp x11,
    // x10, [x19, #0x90]`: LevelUpPokemonPanel.AddExp's this.status = status): the slot-form copy passes reassemble such a copy
    // from the whole local (read after the ref call), so its root stays as it was; only a copy out that leaves the block (the
    // element store after a class-init check in SetDefault) is left to [root + k]
    private static bool StoredInBlock(ISILControlFlowGraph graph,Instruction load)
    {
        if(load.Destination is not Register {Name:var name})return false;
        var block=graph.Blocks.FirstOrDefault(b=>b.Instructions.Contains(load));
        if(block==null)return false;
        for(var k=block.Instructions.IndexOf(load)+1;k<block.Instructions.Count;k++)
        {
            var i=block.Instructions[k];
            if(i is {OpCode:OpCode.Move,Operands:[MemoryOperand {Base:Register mb},Register v]} && v.Name==name && !Offset(mb,out _))return true;
            // (gap-memory r29: r28's "or by a store of it into another frame slot" is gone - it left the root's pieces as slots whose
            // reads after the &root call saw the stale pre-call values: BattleMatchingManager.SendSelectPokemonData's capsule copy (zeros),
            // IlcaNetSession.UpdateDispatchWorkerTh's static Result (sdkViewerResult = default). GameState_JoinProcessAll's copy-in
            // pieces, the case r28 was for, now go with WholeCopyRedundantPieces before the packed-lane split)
            if(i.Destination is Register {Name:var written} && written==name)return false;
        }
        return false;
    }

    private static bool PairHalfRead(ISILControlFlowGraph graph,Instruction load)
    {
        if(load.Destination is not Register {Name:var name})return false;
        var block=graph.Blocks.FirstOrDefault(b=>b.Instructions.Contains(load));
        if(block==null)return false;
        var uses=0;
        for(var k=block.Instructions.IndexOf(load)+1;k<block.Instructions.Count;k++)
        {
            var i=block.Instructions[k];
            var reads=i.Operands.Skip(i.Destination!=null?1:0).Any(o=>o is Register r && r.Name==name || o is MemoryOperand {Base:Register mb} && mb.Name==name
                || o is MemoryOperand {Index:Register mi} && mi.Name==name);
            if(reads)
            {
                if(i is not {OpCode:OpCode.NumericConvert,Destination:Register {Name:var bits}} || !bits.StartsWith("pair_bits_",StringComparison.Ordinal))return false;
                uses++;
            }
            if(i.Destination is Register {Name:var written} && written==name)break;
        }
        return uses>0;
    }

    // (gap-misc) A plain load of a frame slot that lies inside a root's bytes reads the root's field, the same way the stores
    // above write it (FieldGridCollision.CheckGridEventMoveEntity: `stp w9, w8, [sp, #0x28]` into a Vector2Int's longIndex/
    // shortIndex went to [root+8]/[root+C], the later `ldr w1, [sp, #0x28]` stayed a slot of its own that nothing defines -
    // diffscan "unassigned"). Only when nothing else touches those bytes under the slot's own name: no remaining direct write
    // overlapping them, no address taken inside the root other than the root's own, and the load is exactly one scalar leaf.
    private static int SiblingLoads(ISILControlFlowGraph graph,(Register Slot,TypeAnalysisContext Type)[] roots)
    {
        var changed=0;
        foreach(var root in roots)
        {
            if(!Offset(root.Slot,out var basis))continue;
            var size=TypeSizes.UnboxedSize(root.Type,8);
            if(size<=0)continue;
            bool Overlaps(int start,int width)=>start<basis+size && basis<start+width;
            // the root's bytes must be named only through the root: no other slot's address inside it, no direct writes into it
            // other than at the root's own slot (and those not past the bytes they own as the root)
            var refused=false;
            foreach(var instruction in graph.Instructions)
            {
                foreach(var operand in instruction.Operands)
                    if(operand is AddressOf {Target:Register a} && Offset(a,out var k) && k!=basis && Overlaps(k,1)){refused=true;break;}
                if(refused)break;
                if(instruction.Destination is Register {} written && Offset(written,out var w) && w!=basis
                    && Overlaps(w,Math.Max(1,instruction.NativeWriteSize))){refused=true;break;}
            }
            if(refused)continue;
            foreach(var block in graph.Blocks)
            foreach(var instruction in block.Instructions)
            {
                if(instruction is not {OpCode:OpCode.Move,Operands:[Register,Register slot],NativeReadSize:1 or 2 or 4 or 8}
                    || !Offset(slot,out var read) || read==basis || read<basis || read+instruction.NativeReadSize>basis+size
                    || !SlotLeaf.Exact(root.Type,read-basis,instruction.NativeReadSize))continue;
                instruction.SetOperand(1,new MemoryOperand(root.Slot,addend:read-basis));
                changed++;
            }
        }
        return changed;
    }

    internal sealed record Piece(long Offset,int Width,IOperand Value);

    // the field pieces a store into the root's bytes writes (null: not exactly scalar leaves of the root's type)
    internal static List<Piece>? Pieces(Block block,int index,Register rootSlot,TypeAnalysisContext rootType,Func<int,bool>? zeroPadding=null)
    {
        var instruction=block.Instructions[index];
        if(instruction is not {OpCode:OpCode.Move,Operands:[Register slot,var value],NativeWriteSize:1 or 2 or 4 or 8 or 16}
            || value is not (Register or Immediate or FloatLiteral or DoubleLiteral)
            || !Offset(slot,out var written))return null;
        var root=(Slot:rootSlot,Type:rootType);
        if(!Offset(root.Slot,out var basis))return null;
        var delta=(long)written-basis;
        if(delta<0 || delta>int.MaxValue
            || (root.Type.Attributes&System.Reflection.TypeAttributes.LayoutMask)==System.Reflection.TypeAttributes.ExplicitLayout)
            return null;
        var proof=new LocalVariable("layout-proof",root.Slot,root.Type);
        var resolved=ConstantAt(block,index,value);
        var pieces=new List<Piece>();var cursor=0;
        var padding=new Lazy<(List<(long Offset,long Size)> Leaves,long Size)?>(()=>Layout(root.Type));
        while(cursor<instruction.NativeWriteSize)
        {
            Piece? piece=null;
            foreach(var width in new[]{8,4,2,1})
            {
                if(width>instruction.NativeWriteSize-cursor)continue;
                var field=NestedFieldAccess.Find(root.Type,proof,delta+cursor,width)?.Field;
                if(field==null || !TypeSizes.IsScalarValueType(field.FieldType)
                    || TypeSizes.UnboxedSize(field.FieldType,8)!=width)continue;
                IOperand? part=null;
                if(resolved is Immediate bits)
                {
                    // A 128-bit zero has unambiguous zero high lanes;
                    // nonzero constants beyond a single native word do not.
                    if(instruction.NativeWriteSize<=8 || bits.Value==0)
                        part=Decode(bits,width,cursor,field.FieldType);
                }
                else if(cursor==0 && width==instruction.NativeWriteSize)
                {
                    if(field.FieldType.FullName is not ("System.Single" or "System.Double")
                        || value is FloatLiteral or DoubleLiteral
                        || value is Register reg && reg.Name.StartsWith("V",StringComparison.Ordinal))part=value;
                }
                if(part!=null){piece=new(delta+cursor,width,part);break;}
            }
            // (gap-verify r3) a zero store's bytes over the root's padding write nothing anyone reads (FieldPlayerEntity.
            // UpdateInputOperation: `stp xzr, xzr` over a display class's stickL and deltaTime+padding left `slot = 0` (8 bytes)
            // as a slot of its own; the later deltaTime reads stayed on that slot, saw only the zero, and every `* deltaTime`
            // became `* 0f`): skip them when no leaf of the root's type covers the byte and it lies inside the root - only for a
            // root whose inner bytes are also read through slots of their own (see Recover), so nothing else changes form
            if(piece==null && zeroPadding!=null && zeroPadding(written+cursor) && resolved is Immediate {Value:0} && padding.Value is { } rootLayout && delta+cursor<rootLayout.Size
                && !rootLayout.Leaves.Any(l=>l.Offset<=delta+cursor && delta+cursor<l.Offset+l.Size))
            {
                cursor++;
                continue;
            }
            if(piece==null)break;
            pieces.Add(piece);cursor+=piece.Width;
        }
        return cursor==instruction.NativeWriteSize && pieces.Count>0?pieces:null;
    }



    private static IOperand ConstantAt(Block block,int before,IOperand value)
    {
        var seen=new HashSet<string>();
        while(value is Register register && seen.Add(register.Name) && seen.Count<=8)
        {
            var found=false;
            for(var i=before-1;i>=0;i--)
            {
                var instruction=block.Instructions[i];
                if(instruction.IsCall || instruction.OpCode is OpCode.IndirectCall or OpCode.Invalid or OpCode.NotImplemented)return value;
                if(instruction.Destination is not Register written || written.Name!=register.Name)continue;
                // ARM64 materializes small constants as ORR with the zero
                // register. This range is identical at either 32 or 64 bits.
                if(instruction is {OpCode:OpCode.Or,Operands:[_,Immediate {Value:0},Immediate {Value:>=0 and <=int.MaxValue} literal]})return literal;
                if(instruction is not {OpCode:OpCode.Move,Operands:[_,Register or Immediate]})return value;
                value=instruction.Operands[1];before=i;found=true;break;
            }
            if(!found)break;
        }
        return value;
    }

    private static IOperand? Decode(Immediate value,int width,int offset,TypeAnalysisContext fieldType)
    {
        var type=fieldType.IsEnumType?fieldType.EnumUnderlyingType:fieldType;
        if(type==null)return null;
        var bits=value.Value==0?0UL:(value.UnsignedValue>>(offset*8))&(ulong.MaxValue>>((8-width)*8));
        return type.FullName switch
        {
            "System.Boolean" when bits<=1=>new Immediate((long)bits),
            "System.SByte"=>new Immediate(unchecked((sbyte)bits)),
            "System.Int16"=>new Immediate(unchecked((short)bits)),
            "System.Int32"=>new Immediate(unchecked((int)bits)),
            "System.Byte" or "System.Char" or "System.UInt16" or "System.UInt32" or "System.Int64" or "System.UInt64"
                or "System.IntPtr" or "System.UIntPtr"=>new Immediate(unchecked((long)bits)),
            "System.Single" when bits==0=>new FloatLiteral(0),
            "System.Double" when bits==0=>new DoubleLiteral(0),
            _=>null
        };
    }

    private static bool Offset(Register slot,out int offset)
    {
        offset=0;if(!slot.Name.StartsWith("stack_",StringComparison.Ordinal))return false;
        var text=slot.Name.Substring(6);var negative=text.StartsWith("-",StringComparison.Ordinal);
        if(negative)text=text.Substring(1);
        if(!int.TryParse(text,NumberStyles.AllowHexSpecifier,CultureInfo.InvariantCulture,out var value)||value<0)return false;
        offset=negative?-value:value;return true;
    }
}
