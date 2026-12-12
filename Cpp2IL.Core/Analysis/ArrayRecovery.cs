using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// Turns the raw Il2CppArray layout (header, then length, then inline elements) back into array ops
public static class ArrayRecovery
{
    private static readonly HashSet<string> ArrayNewFunctions =
    [
        "SzArrayNew",
        "il2cpp_vm_array_new_specific",
        "il2cpp_array_new_specific",
    ];

    // Il2CppArray is {Il2CppObject obj; void* bounds; il2cpp_array_size_t max_length;} then the elements, on all versions(?)
    private static long LengthOffset(int pointerSize) => 3L * pointerSize;
    private static long ElementsOffset(int pointerSize) => 4L * pointerSize;

    // ARM commonly computes array + (index << log2(stride)) in separate ADDs.
    // Recover only proven memory loads/stores, never a pointer-valued load/LEA.
    // (gap-memory r18) lane-index instructions that must be computed right after the lane's shift (the shifted value is a counter
    // the loop redefines: the access reads the value it had at the shift), keyed by lane instruction -> the shift's definition.
    // Only RecoverSplitAccesses inserts lanes that way; elsewhere a redefined lane value is refused as before.
    [ThreadStatic] private static Dictionary<Instruction,Instruction>? _laneSnapshots;
    // (gap-memory r18) 64-bit registers that are loop counters (every definition a small constant start or the register plus a
    // small constant): their low half is the int index they count (FindSpriteAtlasIndex's i inlined into _spriteAtlasParams[i])
    [ThreadStatic] private static HashSet<LocalVariable>? _laneCounters;
    // (gap-memory r20) upper-lane inductions L (L = S << 32, L += 1 << 32) running in step with a counter C (C = S, C += 1): L's
    // upper lane is C's low half wherever L is read (FieldObjectRoute.SearchCore's inlined GetBestScoreOpenNode: nodes[x14 asr 29])
    [ThreadStatic] private static Dictionary<LocalVariable,LocalVariable>? _parallelLanes;

    public static bool RecoverSplitAccesses(MethodAnalysisContext method)
    {
        var outerSnapshots=_laneSnapshots;var outerCounters=_laneCounters;var outerParallel=_parallelLanes;
        _parallelLanes=ParallelLanes(method.ControlFlowGraph!);
        _laneSnapshots=new Dictionary<Instruction,Instruction>();
        _laneCounters=method.ControlFlowGraph!.Instructions.Where(i=>i.Destination is LocalVariable).GroupBy(i=>(LocalVariable)i.Destination!)
            .Where(g=>g.Key.Type?.FullName is "System.Int64" or "System.UInt64" && g.Count()>=2
                && g.All(d=>d is {OpCode:OpCode.Move,Operands:[_,Immediate {Value:>=0 and <1<<20}]}
                    || d is {OpCode:OpCode.Add or OpCode.Subtract,Operands:[_,LocalVariable self,Immediate {Value:>0 and <=4096}]} && ReferenceEquals(self,g.Key))
                && g.Any(d=>d.OpCode is OpCode.Add or OpCode.Subtract))
            .Select(g=>g.Key).ToHashSet();
        try { return RecoverSplitAccessesCore(method); }
        finally { _laneSnapshots=outerSnapshots;_laneCounters=outerCounters;_parallelLanes=outerParallel; }
    }

    // L's definitions: one start `L = S << 32` (through same-width conversions of single-definition temporaries) and steps
    // `L = L + (1 << 32)`; C's: one start `C = S` (the same S) and steps `C = C + 1`. Each block holding a definition of either
    // holds one of each of the same kind; between the two of a block nothing reads L or C (or writes S, for the starts). Then
    // wherever L is read, L >> 32 (arithmetic) is (int)C
    private static Dictionary<LocalVariable,LocalVariable> ParallelLanes(Cpp2IL.Core.Graphs.ISILControlFlowGraph cfg)
    {
        var result=new Dictionary<LocalVariable,LocalVariable>();
        var defs=new Dictionary<LocalVariable,List<(Block Block,Instruction Instruction)>>();
        foreach(var block in cfg.Blocks)
            foreach(var instruction in block.Instructions)
                if(instruction.Destination is LocalVariable d)(defs.TryGetValue(d,out var l)?l:defs[d]=[]).Add((block,instruction));
        Instruction? Single(LocalVariable l)=>defs.TryGetValue(l,out var d) && d.Count==1 ? d[0].Instruction : null;
        // S of `L = S << 32` through same-width conversions
        LocalVariable? Shifted(Instruction start)
        {
            IOperand value=start.Operands.Count>1 ? start.Operands[^1] : null!;
            if(start is {OpCode:OpCode.NumericConvert,Operands:[_,TypeAnalysisContext {FullName:"System.Int64" or "System.UInt64"},TypeAnalysisContext {FullName:"System.Int64" or "System.UInt64"},LocalVariable inner]}
               && Single(inner) is {} innerDefinition)start=innerDefinition;
            if(start is not {OpCode:OpCode.ShiftLeft,Operands:[_,LocalVariable shifted,Immediate {Value:32}]})return null;
            if(Single(shifted) is {OpCode:OpCode.NumericConvert,Operands:[_,TypeAnalysisContext {FullName:"System.Int64" or "System.UInt64"},TypeAnalysisContext {FullName:"System.Int64" or "System.UInt64"},LocalVariable source]})
                return source;
            return shifted;
        }
        foreach(var (lane,laneDefs) in defs)
        {
            // (an untyped lane too: its definitions are integer constants and constant steps only, checked below)
            if(lane.Type!=null && lane.Type.FullName is not ("System.Int64" or "System.UInt64") || laneDefs.Count<2)continue;
            // (gap-memory r21) a step of k << 32 with a counter stepping by k (k <= 4096), and both starting at 0 (EvolveTableExtensions
            // .GetEvolutionRouteNum: `add x11, x11, #5 << 32` beside `add x10, x10, #5`, the element at (x11 >> 31) of a ushort[])
            long laneStep=0;
            bool LaneStep(Instruction i)=>i is {OpCode:OpCode.Add,Operands:[_,LocalVariable self,Immediate {Value:var v}]} && ReferenceEquals(self,lane)
                && v>0 && (v&0xFFFFFFFFL)==0 && (v>>32)<=4096 && (laneStep==0 || laneStep==v>>32);
            var starts=new List<(Block Block,Instruction Instruction)>();
            foreach(var d in laneDefs){if(LaneStep(d.Instruction))laneStep=d.Instruction.Operands[2] is Immediate st?st.Value>>32:0;else starts.Add(d);}
            if(laneStep==0 || starts.Count!=1)continue;
            var zeroStart=starts[0].Instruction is {OpCode:OpCode.Move,Operands:[_,Immediate {Value:0}]};
            if(lane.Type==null && !zeroStart)continue;
            LocalVariable? source=zeroStart?null:Shifted(starts[0].Instruction);
            if(!zeroStart && (source==null || laneStep!=1))continue;
            foreach(var (counter,counterDefs) in defs)
            {
                if(ReferenceEquals(counter,lane) || counterDefs.Count!=laneDefs.Count)continue;
                var counterStarts=counterDefs.Where(d=>!(d.Instruction is {OpCode:OpCode.Add,Operands:[_,LocalVariable self,Immediate {Value:var cs}]} && ReferenceEquals(self,counter) && cs==laneStep)).ToList();
                if(counterStarts.Count!=1 || (zeroStart ? counterStarts[0].Instruction is not {OpCode:OpCode.Move,Operands:[_,Immediate {Value:0}]}
                    : counterStarts[0].Instruction is not {OpCode:OpCode.Move,Operands:[_,LocalVariable copied]} || !ReferenceEquals(copied,source)))continue;
                var ok=true;
                foreach(var block in laneDefs.Select(d=>d.Block).Concat(counterDefs.Select(d=>d.Block)).Distinct())
                {
                    var l=laneDefs.Where(d=>ReferenceEquals(d.Block,block)).Select(d=>d.Instruction).ToList();
                    var c=counterDefs.Where(d=>ReferenceEquals(d.Block,block)).Select(d=>d.Instruction).ToList();
                    if(l.Count!=1 || c.Count!=1 || ReferenceEquals(l[0],starts[0].Instruction)!=ReferenceEquals(c[0],counterStarts[0].Instruction)){ok=false;break;}
                    var a=block.Instructions.IndexOf(l[0]);var b=block.Instructions.IndexOf(c[0]);
                    // the start's own conversion temporaries sit before it; between the pair: no read of L or C, no write of S
                    for(var k=Math.Min(a,b)+1;k<Math.Max(a,b) && ok;k++)
                    {
                        var between=block.Instructions[k];
                        if(between.Operands.Where((o,n)=>!(n==0 && ReferenceEquals(o,between.Destination))).Any(o=>Mentions(o,lane) || Mentions(o,counter))
                           || source!=null && ReferenceEquals(between.Destination,source))ok=false;
                    }
                    if(!ok)break;
                }
                // (a counter of only constant starts and steps may still be untyped: it is a 64-bit integer like the lane)
                // (an untyped counter of only constant starts and steps is a 64-bit integer: typed where the lane is read)
                if(ok && (counter.Type==null && zeroStart || counter.Type?.FullName is "System.Int64" or "System.UInt64" or "System.Int32" or "System.UInt32"))
                {result[lane]=counter;break;}
            }
        }
        return result;
    }

    private static bool Mentions(IOperand operand,LocalVariable local)=>operand switch
    {
        LocalVariable l=>ReferenceEquals(l,local),
        MemoryOperand m=>m.Base!=null && Mentions(m.Base,local) || m.Index!=null && Mentions(m.Index,local),
        _=>false
    };

    private static bool RecoverSplitAccessesCore(MethodAnalysisContext method)
    {
        var cfg=method.ControlFlowGraph!;
        var definitions=SingleDefinitions(cfg);
        var pointerSize=method.AppContext.Binary.PointerSizeBytes;
        var changed=false;
        var nextIndex=cfg.Instructions.Select(i=>i.Index).DefaultIfEmpty(0).Max()+1;
        // (BDSP fork) `return arr[i]` read straight into x0: the width is the returned value's (a primitive or a reference)
        var returnWidth=method.IsVoid ? 0 : (int)ElementSize(method.ReturnType,pointerSize);
        var deadLaneRoots=new List<MemoryOperand>();
        foreach(var block in cfg.Blocks)
        foreach(var instruction in block.Instructions.ToArray())
        {
            var returned=instruction.OpCode==OpCode.Return;
            if(instruction.OpCode!=OpCode.Move && !returned) continue;
            for(var slot=0;slot<2 && slot<instruction.Operands.Count;slot++)
            {
                var width=returned ? (slot==0 ? returnWidth : 0) : slot==0 ? instruction.NativeWriteSize : instruction.NativeReadSize;
                if(width<=0 || instruction.Operands[slot] is not MemoryOperand memory) continue;
                var terms=new Dictionary<LocalVariable,long>();long offset=memory.Addend;
                var lanes=new List<Instruction>();
                try
                {
                    if(!AccumulateAddress(memory.Base,1,terms,ref offset,definitions,0,lanes,method)
                        || !AccumulateAddress(memory.Index,Math.Max(memory.Scale,1),terms,ref offset,definitions,0,lanes,method)) continue;
                    var arrays=terms.Where(t=>t.Value!=0 && t.Key.Type is SzArrayTypeAnalysisContext).ToArray();
                    if(arrays.Length!=1 || arrays[0].Value!=1) continue;
                    var array=arrays[0].Key;
                    var indices=terms.Where(t=>t.Value!=0 && !ReferenceEquals(t.Key,array)).ToArray();
                    // Proven 32-bit length load (not LongLength, a store or a pointer).
                    if(slot==1 && width==4 && indices.Length==0 && offset==LengthOffset(pointerSize))
                    {
                        instruction.SetOperand(slot,new ArrayLength(array));changed=true;continue;
                    }
                    var stride=ElementSize(((SzArrayTypeAnalysisContext)array.Type!).ElementType,pointerSize);
                    if(stride<=0 || width!=stride) continue;
                    var delta=checked(offset-ElementsOffset(pointerSize));
                    IOperand index;
                    if(indices.Length==0 && delta>=0 && delta%stride==0) index=new Immediate(delta/stride);
                    else if(indices.Length==1 && indices[0].Value==stride && delta==0) index=indices[0].Key;
                    // (BDSP fork) arr[i + q]: the next element read through the same scaled index (CreateWorpPoint)
                    // (never where the extra elements come from the INDEX register's own arithmetic - an index computed as
                    // i + 1 elsewhere stays that index's: FieldStatus.RemoveDependPoke's pinned pointer walk)
                    else if(indices.Length==1 && indices[0].Value==stride && delta>0 && delta%stride==0 && delta/stride<65536
                        && IndexSideOffset(memory,definitions)==0
                        && indices[0].Key.Type?.FullName is "System.Int32" or "System.Int64" or "System.UInt32" or "System.UInt64"
                        && !lanes.Any(l=>ReferenceEquals(l.Destination,indices[0].Key)))
                    {
                        var nextName="element_index_"+nextIndex;
                        var next=new LocalVariable(nextName,new Register(null,nextName),indices[0].Key.Type);
                        method.Locals.Add(next);
                        lanes.Add(new Instruction(-1,OpCode.Add,next,indices[0].Key,new Immediate(delta/stride)));
                        index=next;
                    }
                    else continue;
                    // (gap-battleui r4) a multi-definition index (a loop counter) read by the address chain and written again before
                    // the access (`add x8, x8, x9, lsl #2; add x9, x9, #1; str wzr, [x8, #0x20]` - Mem.DelAry<T>'s p[i] = default): the
                    // access is at the value the chain read - a snapshot taken right after that read; unprovable: refused
                    if(index is LocalVariable counter && !ReferenceEquals(counter,array) && !lanes.Any(l=>ReferenceEquals(l.Destination,counter))
                        && (!definitions.TryGetValue(counter,out var counterDefinition) || counterDefinition==null) && !method.ParameterLocals.Contains(counter))
                    {
                        var chain=ChainInstructions(memory,definitions);
                        var at=block.Instructions.IndexOf(instruction);
                        var writtenBetween=false;Instruction? reader=null;
                        for(var j=at-1;j>=0 && reader==null;j--)
                        {
                            var candidate=block.Instructions[j];
                            if(chain.Contains(candidate) && candidate.Operands.Skip(1).Any(o=>o is LocalVariable read && ReferenceEquals(read,counter))) reader=candidate;
                            else if(ReferenceEquals(candidate.Destination,counter)) writtenBetween=true;
                        }
                        if(writtenBetween)
                        {
                            if(reader==null) continue;
                            var snapshotName="element_counter_"+nextIndex;
                            var snapshot=new LocalVariable(snapshotName,new Register(null,snapshotName),counter.Type);
                            method.Locals.Add(snapshot);
                            block.Instructions.Insert(block.Instructions.IndexOf(reader)+1,new Instruction(nextIndex++,OpCode.Move,snapshot,counter){NativeAddress=reader.NativeAddress});
                            index=snapshot;
                        }
                    }
                    // (BDSP fork) an index the address computed in the upper 32-bit lane (i + c): materialised before the access
                    var laned=false;
                    var placedAfter=new Dictionary<Instruction,Instruction>();
                    foreach(var lane in lanes.Any(l=>ReferenceEquals(l.Destination,index)) ? lanes : [])
                    {
                        lane.Index=nextIndex++;
                        if(_laneSnapshots!.TryGetValue(lane,out var shiftDefinition)
                            && cfg.Blocks.FirstOrDefault(b=>b.Instructions.Contains(shiftDefinition)) is { } shiftBlock)
                        {
                            // after the shift (and after the lanes already placed there, in order)
                            var after=placedAfter.GetValueOrDefault(shiftDefinition,shiftDefinition);
                            shiftBlock.Instructions.Insert(shiftBlock.Instructions.IndexOf(after)+1,lane);
                            placedAfter[shiftDefinition]=lane;
                        }
                        else block.Instructions.Insert(block.Instructions.IndexOf(instruction),lane);
                        laned=true;
                    }
                    instruction.SetOperand(slot,new ArrayAccess(array,index));changed=true;
                    if(laned) deadLaneRoots.Add(memory);
                }
                catch(OverflowException) { /* Unprovable affine address: preserve diagnostics. */ }
            }
        }
        if(deadLaneRoots.Count>0) RemoveDeadAddressChains(cfg,deadLaneRoots);
        return changed;
    }

    // (gap-battleui r4) the single-definition instructions an address is computed by (adds, shifts, multiplies, copies, conversions)
    private static HashSet<Instruction> ChainInstructions(MemoryOperand memory,Dictionary<LocalVariable,Instruction?> definitions)
    {
        var chain=new HashSet<Instruction>();
        var work=new Stack<LocalVariable>(new[]{memory.Base,memory.Index}.OfType<LocalVariable>());
        while(work.Count>0 && chain.Count<32)
        {
            var local=work.Pop();
            if(!definitions.TryGetValue(local,out var definition) || definition==null
                || definition.OpCode is not (OpCode.Add or OpCode.ShiftLeft or OpCode.Multiply or OpCode.Move or OpCode.NumericConvert)
                || !chain.Add(definition)) continue;
            foreach(var operand in definition.Operands.Skip(1)) if(operand is LocalVariable next) work.Push(next);
        }
        return chain;
    }

    // (BDSP fork) the lane arithmetic an access no longer reads (lsl/add/asr of the upper-lane index, the pointer add): pure integer
    // steps with no other use, removed so their untyped locals do not reach the IL. Only the chains of the rewritten addresses.
    private static void RemoveDeadAddressChains(ISILControlFlowGraph cfg,List<MemoryOperand> roots)
    {
        var all=cfg.Instructions.ToList();
        var definitions=SingleDefinitions(cfg);
        // every mention of a local, deep (fields, element accesses, addresses); an operand kind not known here counts by name
        static bool Mentions(IOperand? operand,LocalVariable local) => operand switch
        {
            null => false,
            LocalVariable candidate => ReferenceEquals(candidate,local),
            MemoryOperand memory => Mentions(memory.Base,local) || Mentions(memory.Index,local),
            FieldReference field => ReferenceEquals(field.Local,local) || Mentions(field.Parent,local),
            AddressOf address => Mentions(address.Target,local),
            ArrayAccess access => ReferenceEquals(access.Array,local) || Mentions(access.Index,local),
            ArrayLength length => ReferenceEquals(length.Array,local),
            Immediate or TypeAnalysisContext or MethodAnalysisContext => false,
            _ => operand.ToString()?.Contains(local.Name)!=false,
        };
        bool Used(LocalVariable local,Instruction definition) => all.Any(i => !ReferenceEquals(i,definition) && i.OpCode!=OpCode.Nop
            && i.Operands.Where((o,k)=>!(k==0 && i.Destination!=null && ReferenceEquals(o,i.Destination))).Any(o=>Mentions(o,local)));
        var work=new Stack<LocalVariable>(roots.SelectMany(r=>new[]{r.Base,r.Index}).OfType<LocalVariable>());
        while(work.Count>0)
        {
            var local=work.Pop();
            if(!definitions.TryGetValue(local,out var definition) || definition==null || definition.OpCode==OpCode.Nop) continue;
            if(definition.OpCode is not (OpCode.Add or OpCode.Subtract or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned
                    or OpCode.Multiply or OpCode.And or OpCode.NumericConvert or OpCode.Move)
                || definition.Operands.Skip(1).Any(o=>o is not (LocalVariable or Immediate or TypeAnalysisContext))
                || Used(local,definition)) continue;
            var operands=definition.Operands.Skip(1).OfType<LocalVariable>().ToList();
            definition.OpCode=OpCode.Nop;
            definition.SetOperands();
            foreach(var operand in operands) work.Push(operand);
        }
    }

    private static bool AccumulateAddress(IOperand? operand,long factor,Dictionary<LocalVariable,long> terms,ref long offset,
        Dictionary<LocalVariable,Instruction?> definitions,int depth,List<Instruction>? lanes=null,MethodAnalysisContext? method=null)
    {
        if(depth>12) return false;
        if(operand==null) return true;
        if(operand is Immediate immediate) { offset=checked(offset+checked(factor*immediate.Value));return true; }
        if(operand is not LocalVariable local) return false;
        if(definitions.TryGetValue(local,out var definition) && definition!=null)
        {
            // Preserve a proven 32-bit index computation as the index value.
            // Flattening (index+constant)<<scale into pointer bytes loses the
            // original integer wrap/sign boundary and makes delta nonzero.
            // Pointer-valued adds and unknown/mixed-width arithmetic still
            // follow the existing conservative address proof.
            if(local.Type?.FullName=="System.Int32"
                && definition is {OpCode:OpCode.Add or OpCode.Subtract,Operands:[_,var indexLeft,var indexRight]}
                && Int32IndexOperand(indexLeft) && Int32IndexOperand(indexRight))
            {
                terms[local]=checked(terms.GetValueOrDefault(local)+factor);
                return true;
            }
            if(definition is {OpCode:OpCode.Move,Operands:[_,LocalVariable copied]})
                return AccumulateAddress(copied,factor,terms,ref offset,definitions,depth+1,lanes,method);
            if(definition is {OpCode:OpCode.Add,Operands:[_,var left,var right]})
                return AccumulateAddress(left,factor,terms,ref offset,definitions,depth+1,lanes,method)
                    && AccumulateAddress(right,factor,terms,ref offset,definitions,depth+1,lanes,method);
            if(definition is {OpCode:OpCode.ShiftLeft,Operands:[_,var shifted,Immediate {Value:>=0 and <32} shift]})
                return AccumulateAddress(shifted,checked(factor*(1L<<(int)shift.Value)),terms,ref offset,definitions,depth+1,lanes,method);
            if(definition is {OpCode:OpCode.Multiply,Operands:[_,var multiplied,Immediate multiplier]})
                return AccumulateAddress(multiplied,checked(factor*multiplier.Value),terms,ref offset,definitions,depth+1,lanes,method);
            // (BDSP) (int)((long)i * 28) / (long)i: an integer widen/narrow between Int32 and Int64 of a scaled index - the bounds
            // check before the access keeps it far from the 32-bit wrap, so it is the same number
            if(definition is {OpCode:OpCode.NumericConvert,Operands:[_,TypeAnalysisContext {FullName:"System.Int32" or "System.Int64"},
                    TypeAnalysisContext {FullName:"System.Int32" or "System.Int64"},LocalVariable converted]}
                && definitions.TryGetValue(converted,out var convertedDefinition) && convertedDefinition is {OpCode:OpCode.Multiply or OpCode.ShiftLeft})
                return AccumulateAddress(converted,factor,terms,ref offset,definitions,depth+1,lanes,method);
            // (BDSP fork) a 64-bit reinterpretation (Int64 <-> UInt64, or the same type) is the same bits: address arithmetic
            // goes through it (and x10, x1, #0xff; lsl x10, x10, #3 typed UInt64 around the shift)
            if(definition is {OpCode:OpCode.NumericConvert,Operands:[_,TypeAnalysisContext {FullName:"System.Int64" or "System.UInt64"},
                    TypeAnalysisContext {FullName:"System.Int64" or "System.UInt64"},LocalVariable reinterpreted]})
                return AccumulateAddress(reinterpreted,factor,terms,ref offset,definitions,depth+1,lanes,method);
            // (BDSP fork) `add x8, x9, x10, asr #k` over x10 = (i + c) << 32: the 32-bit value i + c (wrapping), sign-extended and
            // scaled by 2^(32-k) - lsl x10, x21, #32 for arr[i]; mov x9, #-0x100000000; add x8, x9, x8, lsl #32 for arr[len - 1]
            if(definition is {OpCode:OpCode.ShiftRight,Operands:[_,LocalVariable laned,Immediate {Value:>=0 and <=32} laneShift]}
                && UpperLane(laned,definitions,0) is var (laneValue,laneConstant,snapshotAt) && laneValue!=null)
            {
                var scale=checked(factor*(1L<<(32-(int)laneShift.Value)));
                if(snapshotAt==null && laneConstant==0 && laneValue is LocalVariable laneLocal){terms[laneLocal]=checked(terms.GetValueOrDefault(laneLocal)+scale);return true;}
                if(snapshotAt!=null && (lanes==null || method==null || _laneSnapshots==null)) return false;
                if(lanes!=null && method!=null)
                {
                    var firstLane=lanes.Count;
                    var name="lane_index_"+lanes.Count;
                    var int32=method.AppContext.SystemTypes.SystemInt32Type;
                    var sum=new LocalVariable(name,new Register(null,name),int32);
                    // (a 64-bit register's low half: (int)args[1] first)
                    if(laneValue is NarrowedLane narrowed)
                    {
                        var low=new LocalVariable(name+"_low",new Register(null,name+"_low"),int32);
                        narrowed.Source.Type??=method.AppContext.SystemTypes.SystemInt64Type;
                        lanes.Add(new Instruction(-1,OpCode.NumericConvert,low,int32,narrowed.Source.Type!,narrowed.Source));
                        laneValue=low;
                    }
                    lanes.Add(laneConstant==0 ? new Instruction(-1,OpCode.Move,sum,laneValue)
                        : new Instruction(-1,OpCode.Add,sum,laneValue,new Immediate(laneConstant)));
                    if(snapshotAt!=null)
                        for(var k=firstLane;k<lanes.Count;k++) _laneSnapshots![lanes[k]]=snapshotAt;
                    terms[sum]=checked(terms.GetValueOrDefault(sum)+scale);
                    return true;
                }
            }
            if(definition is {OpCode:OpCode.NumericConvert,Operands:[_,TypeAnalysisContext {FullName:"System.Int64"},
                    TypeAnalysisContext {FullName:"System.Int32"},LocalVariable {Type.FullName:"System.Int32"} widened]}
                && factor!=1)
            {
                terms[widened]=checked(terms.GetValueOrDefault(widened)+factor);
                return true;
            }
        }
        // Do not follow memory loads, calls, phi values or multiply-defined locals
        // as though their pointer/numeric contents were an address expression.
        terms[local]=checked(terms.GetValueOrDefault(local)+factor);
        return true;
    }

    // (gap-battlelogic r2) a term that is a zero extension of another term's unsigned 32/16/8-bit local (or a same-type identity
    // conversion of one) is that local's value: `add x9, x21, w21, uxtw #1` = i + ((ulong)(uint)i << 1) = 3*i
    // (GShockEffectParam.IsNeedSummarize's 3-byte IsNeedSummarizeTableElem rows). Merged only into a term already present - an
    // address that names the local once is left as it was.
    private static void MergeZeroExtendedTerms(Dictionary<LocalVariable,long> terms,Dictionary<LocalVariable,Instruction?> definitions)
    {
        if(terms.Count<2) return;
        foreach(var key in terms.Keys.ToArray())
        {
            if(!terms.TryGetValue(key,out var factor) || factor==0) continue;
            var current=key;
            for(var depth=0;depth<3;depth++)
            {
                if(!definitions.TryGetValue(current,out var d) || d is not {OpCode:OpCode.NumericConvert,Operands:[_,
                        TypeAnalysisContext {FullName:"System.UInt64" or "System.Int64" or "System.UInt32"} to,
                        TypeAnalysisContext {FullName:"System.UInt32" or "System.UInt16" or "System.Byte"} from,
                        LocalVariable {Type.FullName:"System.UInt32" or "System.UInt16" or "System.Byte"} source]}
                    || source.Type!.FullName!=from.FullName || to.FullName=="System.UInt32" && from.FullName!="System.UInt32") break;
                current=source;
                if(!ReferenceEquals(current,key) && terms.ContainsKey(current))
                {
                    terms[current]=checked(terms[current]+factor);
                    terms.Remove(key);
                    break;
                }
            }
        }
    }

    // (BDSP fork) x = (i + c) << 32 for a 32-bit integer i: (i, c); through same-width 64-bit reinterpretations
    private static (IOperand? Value,long Constant,Instruction? SnapshotAt) UpperLane(LocalVariable local,Dictionary<LocalVariable,Instruction?> definitions,int depth)
    {
        if(depth<=6 && _parallelLanes!=null && _parallelLanes.TryGetValue(local,out var parallel)) return (new NarrowedLane(parallel),0,null);
        if(depth>6 || !definitions.TryGetValue(local,out var definition) || definition==null) return (null,0,null);
        switch(definition)
        {
            case {OpCode:OpCode.NumericConvert,Operands:[_,TypeAnalysisContext {FullName:"System.Int64" or "System.UInt64"},
                    TypeAnalysisContext {FullName:"System.Int64" or "System.UInt64"},LocalVariable source]}:
                return UpperLane(source,definitions,depth+1);
            case {OpCode:OpCode.Move,Operands:[_,LocalVariable source]}:
                return UpperLane(source,definitions,depth+1);
            case {OpCode:OpCode.ShiftLeft,Operands:[_,LocalVariable shifted,Immediate {Value:32}]}
                when (Low32(shifted,definitions,0) ?? Low32(shifted,definitions,0,true)) is { } value:
                // the lane's value is read again at the access: one definition (or a parameter), so it is still the same there;
                // (gap-memory r18) else (a loop counter) it is read right after the shift instead - the snapshot the register holds
                if(value is not (LocalVariable or NarrowedLane) || (value as LocalVariable ?? ((NarrowedLane)value).Source) is var valueLocal
                    && (!definitions.TryGetValue(valueLocal,out var valueDefinition) || valueDefinition!=null))
                    return (value,0,null);
                return (value,0,definition);
            case {OpCode:OpCode.Add,Operands:[_,Immediate {Value:var k},LocalVariable other]} when k%(1L<<32)==0:
                return UpperLane(other,definitions,depth+1) is var (v,c,at) && v!=null && (k>>32) is >=int.MinValue and <=int.MaxValue
                    ? (v,(int)unchecked((int)(c+(k>>32))),at) : (null,0,null);
            case {OpCode:OpCode.Add,Operands:[_,LocalVariable other,Immediate {Value:var k}]} when k%(1L<<32)==0:
                return UpperLane(other,definitions,depth+1) is var (v2,c2,at2) && v2!=null && (k>>32) is >=int.MinValue and <=int.MaxValue
                    ? (v2,(int)unchecked((int)(c2+(k>>32))),at2) : (null,0,null);
            // (gap-memory r25) (x + c) << 32 where the 64-bit add / or sits below the shift (an unrolled loop's lanes: BoxWork
            // .GetTeamPokeCount `orr x9, x20, #1` / `add x9, x20, #2` then `lsl x9, x9, #32` and `asr #31` for teamPos[team * 6 + j]):
            // the low half of a 64-bit add is the 32-bit add of the low halves; an or adds when the bits it sets are known zero in x
            case {OpCode:OpCode.ShiftLeft,Operands:[_,LocalVariable affine,Immediate {Value:32}]}
                when LowAffine(affine,definitions,0) is ({ } low,var lowConstant) && lowConstant!=0
                    && low is LocalVariable lowLocal && definitions.TryGetValue(lowLocal,out var lowDefinition) && lowDefinition!=null:
                return (low,(int)unchecked((int)lowConstant),null);
        }
        return (null,0,null);
    }

    // x + c (x a 32-bit value Low32 names, c a constant) for a 64-bit integer: through same-width moves / conversions, Add of an
    // immediate, Or of an immediate below the known-zero low bits of a left shift
    private static (IOperand? Value,long Constant) LowAffine(LocalVariable local,Dictionary<LocalVariable,Instruction?> definitions,int depth)
    {
        if(depth>6 || !definitions.TryGetValue(local,out var definition) || definition==null) return (null,0);
        static int ZeroLowBits(LocalVariable x,Dictionary<LocalVariable,Instruction?> definitions,int depth)
        {
            if(depth>6 || !definitions.TryGetValue(x,out var d) || d==null) return 0;
            return d switch
            {
                {OpCode:OpCode.ShiftLeft,Operands:[_,_,Immediate {Value:>0 and <32} k]} => (int)k.Value,
                {OpCode:OpCode.NumericConvert,Operands:[_,TypeAnalysisContext {FullName:"System.Int64" or "System.UInt64" or "System.Int32" or "System.UInt32"},
                    TypeAnalysisContext {FullName:"System.Int64" or "System.UInt64" or "System.Int32" or "System.UInt32"},LocalVariable inner]} => ZeroLowBits(inner,definitions,depth+1),
                {OpCode:OpCode.Move,Operands:[_,LocalVariable inner]} => ZeroLowBits(inner,definitions,depth+1),
                _ => 0,
            };
        }
        switch(definition)
        {
            case {OpCode:OpCode.NumericConvert,Operands:[_,TypeAnalysisContext {FullName:"System.Int64" or "System.UInt64"},
                    TypeAnalysisContext {FullName:"System.Int64" or "System.UInt64"},LocalVariable source]}:
                return LowAffine(source,definitions,depth+1);
            case {OpCode:OpCode.Move,Operands:[_,LocalVariable source]}:
                return LowAffine(source,definitions,depth+1);
            case {OpCode:OpCode.Add,Operands:[_,LocalVariable x,Immediate {Value:>=-4096 and <=4096 and not 0} c]}
                when Low32(x,definitions,0) is { } low:
                return (low,c.Value);
            case {OpCode:OpCode.Or,Operands:[_,LocalVariable x,Immediate {Value:>0 and <4096} c]}
                when Low32(x,definitions,0) is { } low && ZeroLowBits(x,definitions,0) is var zero and >0 && c.Value<(1L<<zero):
                return (low,c.Value);
        }
        return (null,0);
    }

    // the constant the index register's own definitions add (w12 = x9 + 1 used as [x10, w12, sxtw #2]): 0 when none, or unknown
    private static long IndexSideOffset(MemoryOperand memory,Dictionary<LocalVariable,Instruction?> definitions)
    {
        if(memory.Index==null) return 0;
        var terms=new Dictionary<LocalVariable,long>();long offset=0;
        try { return AccumulateAddress(memory.Index,Math.Max(memory.Scale,1),terms,ref offset,definitions,0) ? offset : -1; }
        catch(OverflowException) { return -1; }
    }

    // (BDSP fork) Int64 / UInt64 (or Int32 / UInt32): the same bits on the IL stack - a register typed by its other uses reads the
    // sole long field of an element (BTL_SICKCONT.raw into a UInt64 register)
    private static bool SameWidthInteger(TypeAnalysisContext a, TypeAnalysisContext b)
    {
        static string? Width(TypeAnalysisContext t) => (t.IsEnumType ? t.EnumUnderlyingType ?? t : t).FullName switch
        {
            "System.Int64" or "System.UInt64" => "8",
            "System.Int32" or "System.UInt32" => "4",
            _ => null,
        };
        return Width(a) is { } w && w == Width(b);
    }

    // the 32-bit (or narrower) integer whose low 32 bits a value carries: itself, or through widening/same-width integer conversions;
    // the 64-bit max_length load of a (single-definition) array is its Length
    private static IOperand? Low32(LocalVariable local,Dictionary<LocalVariable,Instruction?> definitions,int depth,bool counters=false)
    {
        if(local.Type?.FullName is "System.Int32" or "System.UInt32" or "System.Int16" or "System.UInt16" or "System.Byte" or "System.SByte")
            return local;
        // (only when nothing else names the lane: the counter rule is the fallback)
        if(counters && depth<=4 && _laneCounters!=null && _laneCounters.Contains(local)) return new NarrowedLane(local);
        if(depth>4 || !definitions.TryGetValue(local,out var definition) || definition==null) return null;
        if(definition is {OpCode:OpCode.Move,Operands:[_,MemoryOperand {Base:LocalVariable {Type:SzArrayTypeAnalysisContext} array,
                Index:null,Addend:var lengthOffset}]} && lengthOffset==3L*8
            && (!definitions.TryGetValue(array,out var arrayDefinition) || arrayDefinition!=null))
            return new ArrayLength(array);
        if(definition is {OpCode:OpCode.NumericConvert,Operands:[_,TypeAnalysisContext {FullName:"System.Int64" or "System.UInt64"
                or "System.Int32" or "System.UInt32"},TypeAnalysisContext,LocalVariable source]}
            && Low32(source,definitions,depth+1,counters) is { } inner) return inner;
        // (BDSP fork) a 64-bit integer (an Int64[] element: lsl x8, x8, #32 of args[1]): its low half, converted where it is used.
        // Only a value that IS a 64-bit integer by where it comes from (an element / field of that type) - a register merely typed
        // UInt64 so far may still turn out to be a packed struct
        static bool Wide(TypeAnalysisContext? t)=>t?.FullName is "System.Int64" or "System.UInt64";
        return Wide(local.Type) && definition is {OpCode:OpCode.Move,Operands:[_,ArrayAccess {Array.Type:SzArrayTypeAnalysisContext {ElementType:var e}}]}
                && Wide(e)
            || Wide(local.Type) && definition is {OpCode:OpCode.Move,Operands:[_,FieldReference {Field.FieldType:var f}]} && Wide(f)
            ? new NarrowedLane(local) : null;
    }

    private sealed class NarrowedLane(LocalVariable source) : IOperand
    {
        public readonly LocalVariable Source=source;
        public override string ToString()=>$"(int){Source}";
    }

    private static bool Int32IndexOperand(IOperand operand) => operand is
        LocalVariable {Type.FullName:"System.Int32"} or Immediate {Value:>=int.MinValue and <=int.MaxValue};

    // A pointer passed directly to a reviewed bulk copy is not a memory load.
    // Reuse the same affine address proof, keeping every typed word computation
    // atomic so its wrap/sign boundary cannot become pointer arithmetic.
    internal static ArrayAccess? MatchFullStructPointer(IOperand pointer,TypeAnalysisContext type,int pointerSize,
        Dictionary<LocalVariable,Instruction?> definitions)
    {
        var size=type is GenericInstanceTypeAnalysisContext
            ? ClosedGenericValueLayout.TryGet(type,pointerSize)?.Size??0
            : TypeSizes.UnboxedSize(type,pointerSize);
        if(size is <=0 or >4096)return null;
        var atomic=new Dictionary<LocalVariable,Instruction?>(definitions);
        foreach(var local in atomic.Keys.ToArray())
            if(local.Type?.FullName is "System.Int32" or "System.UInt32")atomic[local]=null;
        bool FullWidth(IOperand value,int depth=0)
        {
            if(depth>12)return false;
            if(value is Immediate)return true;
            if(value is not LocalVariable local)return false;
            if(local.Type is SzArrayTypeAnalysisContext || local.Type?.FullName is "System.Int32" or "System.UInt32")return true;
            if(!atomic.TryGetValue(local,out var definition)||definition==null)return false;
            if(definition is {OpCode:OpCode.Move,Operands:[_,LocalVariable source]})return FullWidth(source,depth+1);
            return definition.NativeArithmeticSize==8 && definition.OpCode is OpCode.Add or OpCode.Multiply or OpCode.ShiftLeft
                && definition.Operands.Skip(1).All(o=>FullWidth(o,depth+1));
        }
        if(!FullWidth(pointer))return null;
        var terms=new Dictionary<LocalVariable,long>();long offset=0;
        try
        {
            if(!AccumulateAddress(pointer,1,terms,ref offset,atomic,0))return null;
            var arrays=terms.Where(t=>t.Value!=0 && t.Key.Type is SzArrayTypeAnalysisContext).ToArray();
            if(arrays.Length!=1||arrays[0].Value!=1)return null;
            var array=arrays[0].Key;
            if(array.Type is not SzArrayTypeAnalysisContext {ElementType:var element}
                || !TrivialConstructorRecovery.SameType(element,type))return null;
            var indices=terms.Where(t=>t.Value!=0&&!ReferenceEquals(t.Key,array)).ToArray();
            var delta=checked(offset-ElementsOffset(pointerSize));
            if(indices.Length==0 && delta>=0 && delta%size==0 && delta/size<=int.MaxValue)
                return new(array,new Immediate(delta/size));
            if(indices.Length==1 && indices[0].Value==size && delta==0
                && indices[0].Key.Type?.FullName is "System.Int32" or "System.UInt32")
                return new(array,indices[0].Key);
        }
        catch(OverflowException){ /* A wrapped/unknown native address is not an array proof. */ }
        return null;
    }

    public static void Run(MethodAnalysisContext method)
    {
        ClosedGenericArgumentSize.Current = method;
        try { RunCore(method); }
        finally { ClosedGenericArgumentSize.Current = null; }
        // (gap-battleui r4) a zero of T's whole size stored into an element of T[] (an open body: `str wzr, [x8, #0x20]` of
        // DelAry<T>: p[i] = default) is default(T)
        if (method.ControlFlowGraph is { } graph)
            foreach (var store in graph.Instructions)
                if (store is { OpCode: OpCode.Move, Operands: [ArrayAccess { Array.Type: SzArrayTypeAnalysisContext { ElementType: GenericParameterTypeAnalysisContext element } }, Immediate { Value: 0 }] }
                    && (store.NativeWriteSize == 0 || store.NativeWriteSize == ClosedGenericArgumentSize.Of(method, element)))
                    store.SetOperand(1, new DefaultStructValue(element));
    }

    private static void RunCore(MethodAnalysisContext method)
    {
        RecoverSplitAccesses(method);
        RecoverStructComponents(method);
        RecoverAccesses(method);
        RecoverStructElementAddresses(method);
        GroupInitialisers(method.ControlFlowGraph!);
    }

    internal static void RecoverAllocationsOnly(MethodAnalysisContext method)
    {
        var definitions = method.ControlFlowGraph!.Instructions.Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!).Where(g => g.Count() == 1).ToDictionary(g => g.Key, g => g.Single());
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction is { OpCode: OpCode.Call, Operands: [StringLiteral { Value: var name }, LocalVariable, var typeOperand, _, ..] }
                && ArrayNewFunctions.Contains(name)
                && InterfaceDispatchRecovery.ResolveDispatchOperand(typeOperand, definitions) is SzArrayTypeAnalysisContext type)
                instruction.SetOperand(2, type);
            RecoverAllocation(instruction);
        }
    }

    // (gap-dispatch) constant-offset array reads/writes whose base was typed only after Run (a field load typed late:
    // enableElemRot (bool[]) +0x20/+0x21, mdIndexArray +0x18; Array-typed locals holding an array field are retyped by
    // TypeTailBRecovery.RunEarly). Elements only at exactly the element's width; the destination of a read, untyped and
    // defined once, takes the element type.
    public static int RecoverLateConstantAccesses(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8) return 0;
        var pointerSize = 8;
        var defs = graph.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .ToDictionary(g => g.Key, g => g.ToList());
        var count = 0;
        foreach (var instruction in graph.Instructions)
        for (var i = 0; i < instruction.Operands.Count; i++)
        {
            if (instruction.Operands[i] is not MemoryOperand { Base: LocalVariable local, Index: null } memory) continue;
            // (gap-memory r23) an element read folded into the return (`return table[0]`)
            if (local.Type is SzArrayTypeAnalysisContext && instruction is { OpCode: OpCode.Return, Operands.Count: 1 } && i == 0
                && memory.Addend != LengthOffset(pointerSize)) { }
            else if (local.Type is not SzArrayTypeAnalysisContext || instruction.OpCode != OpCode.Move || instruction.Operands.Count != 2)
                continue;
            var arrayType = (SzArrayTypeAnalysisContext)local.Type;
            var returned = instruction.OpCode == OpCode.Return;
            var width = returned ? instruction.NativeReadSize : i == 0 ? instruction.NativeWriteSize : instruction.NativeReadSize;
            if (memory.Addend == LengthOffset(pointerSize) && memory.Scale == 0 && i == 1 && width is 4 or 8)
            {
                instruction.SetOperand(i, new ArrayLength(local));
                instruction.NativeReadSize = 0;
                if (instruction.Operands[0] is LocalVariable { Type: null } lengthDestination && defs.GetValueOrDefault(lengthDestination)?.Count == 1)
                    lengthDestination.Type = method.AppContext.SystemTypes.SystemInt32Type;
                count++;
                continue;
            }
            var elementStorage = arrayType.ElementType.IsEnumType ? arrayType.ElementType.EnumUnderlyingType ?? arrayType.ElementType : arrayType.ElementType;
            var size = ElementSize(elementStorage, pointerSize);
            var offset = memory.Addend - ElementsOffset(pointerSize);
            if (size == 0 || width != size && !(returned && width == 0) || memory.Scale != 0 || offset < 0 || offset % size != 0) continue;
            // a returned element: exactly the method's return type
            if (returned && !TrivialConstructorRecovery.SameType(method.ReturnType, arrayType.ElementType)) continue;
            var index = new Immediate(offset / size);
            // reference element STORES stay for the covariant-store passes (their inlined element class check)
            if (i == 0 && !returned && !arrayType.ElementType.IsValueType) continue;
            instruction.SetOperand(i, new ArrayAccess(local, index));
            if (i == 0 && !returned) instruction.NativeWriteSize = 0; else instruction.NativeReadSize = 0;
            if (i == 1 && instruction.Operands[0] is LocalVariable { Type: null } loaded && defs.GetValueOrDefault(loaded)?.Count == 1
                && !method.ParameterLocals.Contains(loaded))
                loaded.Type = arrayType.ElementType;
            count++;
        }
        return count;
    }

    // (gap-memory r23) the generic interfaces a T[] implements (and their non-generic forms)
    internal static bool ArrayImplements(SzArrayTypeAnalysisContext array, TypeAnalysisContext iface)
    {
        if (iface is GenericInstanceTypeAnalysisContext { GenericType.FullName: "System.Collections.Generic.IEnumerable`1" or "System.Collections.Generic.IList`1"
                or "System.Collections.Generic.ICollection`1" or "System.Collections.Generic.IReadOnlyList`1" or "System.Collections.Generic.IReadOnlyCollection`1" } generic)
            return generic.GenericArguments is [var argument] && TrivialConstructorRecovery.SameType(argument, array.ElementType);
        return iface.FullName is "System.Collections.IEnumerable" or "System.Collections.IList" or "System.Collections.ICollection";
    }

    // Later CFG/typing cleanup can make array-data pointers unambiguous. Do
    // not repeat unrestricted affine substitution over coalesced locals: only
    // a stable array + exact header, with the CURRENT direct index, is allowed.
    // The index is not expanded, retagged, moved or replaced with a prior value.
    public static int RecoverLateSplitLoads(MethodAnalysisContext method)
    {
        if(method.ControlFlowGraph is not { } graph)return 0;
        var definitions=graph.Instructions.Where(i=>i.Destination is LocalVariable)
            .GroupBy(i=>(LocalVariable)i.Destination!).ToDictionary(g=>g.Key,g=>g.ToArray());
        DominatorInfo? dominance=null;var count=0;
        bool Before(Instruction definition,Instruction use)
        {
            var origins=graph.Blocks.Where(b=>b.Instructions.Contains(definition)).ToArray();
            var targets=graph.Blocks.Where(b=>b.Instructions.Contains(use)).ToArray();
            if(origins.Length!=1 || targets.Length!=1)return false;
            if(ReferenceEquals(origins[0],targets[0]))
                return origins[0].Instructions.IndexOf(definition)<origins[0].Instructions.IndexOf(use);
            if(graph.Blocks.Any(b=>b.Predecessors.Any(p=>!graph.Blocks.Contains(p))))return false;
            dominance??=new DominatorInfo(graph);
            return dominance.Dominates(origins[0],targets[0]);
        }
        foreach(var read in graph.Instructions.ToArray())
        {
            if(read is not {OpCode:OpCode.Move,Operands:[LocalVariable,
                    MemoryOperand {Base:LocalVariable address,Index:LocalVariable index,Addend:0} memory]}
                || !definitions.TryGetValue(address,out var addressDefinitions) || addressDefinitions.Length!=1
                || addressDefinitions[0] is not {OpCode:OpCode.Add,Operands:[_,LocalVariable array,Immediate offset]} definition
                || array.Type is not SzArrayTypeAnalysisContext arrayType
                || offset.Value!=ElementsOffset(method.AppContext.Binary.PointerSizeBytes)
                || index.Type is {IsValueType:false} or PointerTypeAnalysisContext or ByRefTypeAnalysisContext
                || !Before(definition,read))continue;
            var stride=ElementSize(arrayType.ElementType,method.AppContext.Binary.PointerSizeBytes);
            if(stride<=0 || read.NativeReadSize!=stride || memory.Scale!=stride)continue;
            var writes=definitions.GetValueOrDefault(array,[]);
            if(method.ParameterLocals.Contains(array)?writes.Length!=0
                :writes.Length!=1 || !Before(writes[0],definition))continue;
            if(graph.Instructions.Any(i=>i.ImplicitDefinition is { } register
                && (register==address.Register || register==array.Register)))continue;
            read.SetOperand(1,new ArrayAccess(array,index));count++;
        }
        if(count>0)DeadCodeEliminator.Run(graph);
        return count;
    }

    // Lower exact component ranges into an existing managed array address and
    // field reference. No new operand kind: ldelema + ldfld/stfld preserves the
    // actual element storage instead of silently updating a value-type copy.
    private static bool MentionsArrayLocal(ISILControlFlowGraph cfg)
    {
        static bool Array(IOperand? operand) => operand switch
        {
            LocalVariable local => local.Type is SzArrayTypeAnalysisContext,
            MemoryOperand memory => Array(memory.Base) || Array(memory.Index),
            AddressOf address => Array(address.Target),
            FieldReference field => Array(field.Local) || Array(field.Parent),
            ArrayAccess access => Array(access.Array) || Array(access.Index),
            ArrayLength length => Array(length.Array),
            PointerAccess pointer => Array(pointer.Base) || Array(pointer.Index),
            _ => false,
        };
        foreach (var block in cfg.Blocks)
            foreach (var instruction in block.Instructions)
                foreach (var operand in instruction.Operands)
                    if (Array(operand)) return true;
        return false;
    }

    public static bool RecoverStructComponents(MethodAnalysisContext method) => RecoverStructComponents(method, false);

    public static bool RecoverStructComponents(MethodAnalysisContext method, bool soleFieldOfUntyped)
    {
        var cfg = method.ControlFlowGraph!;
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        if (pointerSize != 8) return false;
        // (BDSP 2026-12-02) every rewrite below needs an address term that is an SzArray-typed local, and every term is a local
        // some operand names: with none in the graph nothing can change - return before building the definition maps (this
        // runs in every iteration of the type fixpoint and was ~5% of all the generator's allocations)
        if (!MentionsArrayLocal(cfg)) return false;
        var definitions = SingleDefinitions(cfg);
        var nextIndex = cfg.Instructions.Select(i => i.Index).DefaultIfEmpty(-1).Max() + 1;
        var changed = false;
        // This pass inserts fresh address locals and rewrites operands, but
        // never changes block edges or redefines an existing local. Reuse one
        // dominance snapshot; live same-block instruction order is still checked
        // after prefix insertion. Unknown/duplicated instruction homes decline.
        var blocks=cfg.Blocks.ToHashSet();
        var invalidPredecessors=cfg.Blocks.Any(b=>b.Predecessors.Any(p=>!blocks.Contains(p)));
        var homes=new Dictionary<Instruction,Block?>();
        foreach(var owner in cfg.Blocks)
        foreach(var item in owner.Instructions)
            if(!homes.TryAdd(item,owner) && !ReferenceEquals(homes[item],owner))homes[item]=null;
        DominatorInfo? dominance=null;
        bool DefinitionDominates(Instruction definition,Instruction use)
        {
            if(!homes.TryGetValue(definition,out var first) || first==null
                || !homes.TryGetValue(use,out var last) || last==null)return false;
            return ReferenceEquals(first,last)?first.Instructions.IndexOf(definition)<first.Instructions.IndexOf(use)
                :(dominance??=new DominatorInfo(cfg)).Dominates(first,last);
        }
        bool StableFullWidthTerm(LocalVariable value,Instruction use)
        {
            if(invalidPredecessors)return false;
            return method.ParameterLocals.Contains(value)?!definitions.ContainsKey(value)
                :definitions.TryGetValue(value,out var write) && write!=null && DefinitionDominates(write,use);
        }
        bool FullWidthAddressStable(IOperand? value,Instruction use,int depth=0)
        {
            if(depth>12)return false;
            if(value==null || value is Immediate)return true;
            if(value is not LocalVariable local)return false;
            if(method.ParameterLocals.Contains(local))return !definitions.ContainsKey(local);
            if(!definitions.TryGetValue(local,out var definition) || definition==null
                || !DefinitionDominates(definition,use))return false;
            // This matches AccumulateAddress: a typed Int32 add/sub is a
            // snapshot index, not a pointer expression to expand further.
            if(local.Type?.FullName=="System.Int32"
                && definition is {OpCode:OpCode.Add or OpCode.Subtract,Operands:[_,var left,var right]}
                && Int32IndexOperand(left) && Int32IndexOperand(right))return true;
            if(definition is {OpCode:OpCode.Move,Operands:[_,LocalVariable source]})return FullWidthAddressStable(source,definition,depth+1);
            if(definition.OpCode is OpCode.Add or OpCode.ShiftLeft or OpCode.Multiply)
                return definition.Operands.Skip(1).All(o=>FullWidthAddressStable(o,definition,depth+1));
            return local.Type!=null;
        }
        // (gap-typetail r5) the address chain of `memory` walked back inside the access's block: a loop counter (several
        // definitions) read by the chain (ShiftLeft t, i, 3; Add p, arr, t; str [p + 0x20]) is the same value at the access when
        // nothing writes it between that read and the access - the IL then reads it at the access. Returns the counters so
        // proven (empty when none was needed), null when the chain is not provably stable; single-definition locals the chain
        // reaches from outside the block are checked as before (FullWidthAddressStable).
        HashSet<LocalVariable>? BlockChainStable(MemoryOperand memory, Instruction use)
        {
            if (invalidPredecessors || !homes.TryGetValue(use, out var home) || home == null) return null;
            var needed = new HashSet<LocalVariable>();
            foreach (var o in new[] { memory.Base, memory.Index })
                if (o is LocalVariable l) needed.Add(l); else if (o != null) return null;
            // (fixpass bug 1) a counter with several definitions (SingleDefinitions keeps it as null) is what the r5 rule proves; a
            // local defined nowhere (not in the map) and not a parameter is bound to nothing - the address stays a diagnostic
            bool MultiDefinition(LocalVariable l) => definitions.TryGetValue(l, out var d) && d == null && !method.ParameterLocals.Contains(l);
            var proven = new HashSet<LocalVariable>(needed.Where(MultiDefinition));
            var written = new HashSet<LocalVariable>();
            var at = home.Instructions.IndexOf(use);
            if (at < 0) return null;
            // (r7) up through a chain of single-predecessor blocks (the address computed before a branch to the store's block)
            var scanned = new List<Instruction>();
            for (var (b, from, hops) = (home, at - 1, 0); ; )
            {
                for (var k = from; k >= 0; k--) scanned.Add(b.Instructions[k]);
                if (hops >= 4 || b.Predecessors.Count != 1 || ReferenceEquals(b.Predecessors[0], home)) break;
                b = b.Predecessors[0]; from = b.Instructions.Count - 1; hops++;
            }
            foreach (var i in scanned)
            {
                if (needed.Count == 0) break;
                if (i.Destination is not LocalVariable d) continue;
                if (!definitions.ContainsKey(d))
                {
                    // a write of a multi-definition local: the chain above this point reads an older value of it
                    written.Add(d);
                    needed.Remove(d);
                    continue;
                }
                // (gap-memory r17) a multi-definition local (an out-of-SSA loop counter, `i = 0` before the loop and `i++` after the
                // access: _DENDOU_SAVEDATA..ctor's record[i] = rec as stp pieces) written here, below a chain read of it, is the same
                // case as the phi-defined counters above: the chain read sees an older value
                if (definitions[d] == null && !needed.Contains(d)) { written.Add(d); continue; }
                if (!needed.Remove(d)) continue;
                if (i.OpCode is not (OpCode.Add or OpCode.Subtract or OpCode.ShiftLeft or OpCode.Multiply or OpCode.Move or OpCode.NumericConvert)
                    || i.OpCode == OpCode.Move && i.Operands[1] is not LocalVariable) continue;   // an opaque single-def value: a term
                foreach (var o in i.Operands.Skip(1))
                {
                    if (o is not LocalVariable l) continue;
                    if (written.Contains(l)) return null;
                    // (r17) a multi-definition counter read here and not written between here and the access: proven too
                    if (MultiDefinition(l)) proven.Add(l);
                    needed.Add(l);
                }
            }
            // (fixpass bug 1) every chain local still needed has a proof: a single dominating definition or a never-written parameter
            // (FullWidthAddressStable), or several definitions (proven above); one defined nowhere has none
            foreach (var l in needed)
                if (!proven.Contains(l) && !FullWidthAddressStable(l, use)) return null;
            return proven;
        }
        bool TermsStable(Dictionary<LocalVariable, long> terms, MemoryOperand memory, Instruction use, Func<LocalVariable, bool> lane)
        {
            if (terms.Where(t => t.Value != 0).All(t => lane(t.Key) || StableFullWidthTerm(t.Key, use))
                && FullWidthAddressStable(memory.Base, use) && FullWidthAddressStable(memory.Index, use)) return true;
            if (BlockChainStable(memory, use) is not { } proven) return false;
            return terms.Where(t => t.Value != 0).All(t => lane(t.Key) || StableFullWidthTerm(t.Key, use) || proven.Contains(t.Key));
        }
        TypeAnalysisContext? MaterializedType(IOperand value)=>value switch {
            // (BDSP) an untyped register copy of a typed struct local (ldr x8, [x29,#-0x18] of a tuple slot)
            LocalVariable {Type:null} copy when definitions.TryGetValue(copy,out var copyDef) && copyDef is {OpCode:OpCode.Move,
                Operands:[_,LocalVariable {Type:{IsValueType:true}} copied]}=>copied.Type,
            LocalVariable local=>local.Type,
            FloatLiteral=>method.AppContext.SystemTypes.SystemSingleType,
            DoubleLiteral=>method.AppContext.SystemTypes.SystemDoubleType,
            FieldReference {Parent:null} field when !field.Field.IsStatic && field.Offset==field.Field.Offset
                && field.Local.Type?.IsValueType==true=>field.Field.FieldType,
            _=>null};
        foreach (var block in cfg.Blocks)
        foreach (var instruction in block.Instructions.ToArray())
        {
            if (instruction is not { OpCode: OpCode.Move, Operands.Count: 2 }) continue;
            var prefixes = new List<Instruction>();
            for (var slot = 0; slot < 2; slot++)
            {
                var width = slot == 0 ? instruction.NativeWriteSize : instruction.NativeReadSize;
                if (width <= 0 || instruction.Operands[slot] is not MemoryOperand memory) continue;
                try
                {
                    var terms = new Dictionary<LocalVariable, long>();
                    long offset = memory.Addend;
                    // (BDSP fork) with upper-lane indices (asr of (i + c) << 32), materialised below when they are the index
                    var laneIndices = new List<Instruction>();
                    // a materialised lane index is computed at the access from values the address computation already read
                    bool LaneTerm(LocalVariable k) => laneIndices.Any(l => ReferenceEquals(l.Destination, k));
                    if (!AccumulateAddress(memory.Base, 1, terms, ref offset, definitions, 0, laneIndices, method)
                        || !AccumulateAddress(memory.Index, Math.Max(memory.Scale, 1), terms, ref offset, definitions, 0, laneIndices, method)) continue;
                    MergeZeroExtendedTerms(terms, definitions);
                    var arrays = terms.Where(t => t.Value != 0 && t.Key.Type is SzArrayTypeAnalysisContext).ToArray();
                    if (Environment.GetEnvironmentVariable("CPP2IL_TRACE_ARRAY") == method.UnderlyingPointer.ToString("X"))
                        Console.Error.WriteLine($"array component {instruction} terms={string.Join(";", terms.Select(t => t.Key + "*" + t.Value))} offset={offset:X} lanes={laneIndices.Count}");
                    if (arrays.Length != 1 || arrays[0].Value != 1) continue;
                    var array = arrays[0].Key;
                    var element = ((SzArrayTypeAnalysisContext)array.Type!).ElementType;
                    // (BDSP) a scalar element through a derived base (P = arr + 0x20; [P + i*4]): the whole element, as arr[i]
                    if (element.IsValueType && !element.HasAnyGenericParameters()
                        && ElementSize(element.IsEnumType ? element.EnumUnderlyingType ?? element : element, pointerSize) is var scalarSize and > 0)
                    {
                        if (offset - ElementsOffset(pointerSize) is var scalarDelta && scalarDelta < 0) continue;
                        var scalarIndices = terms.Where(t => t.Value != 0 && !ReferenceEquals(t.Key, array)).ToArray();
                        // (gap-typetail) a narrower zero-extending load inside an element: (byte)arr[i], (byte)(arr[i] >> 8)
                        if (width < scalarSize)
                        {
                            var narrowStoreSlot = slot == 0 && instruction.Operands[1] is LocalVariable { Type: not null };
                            if (slot != 1 && !narrowStoreSlot || !FullWidthAddressStable(memory.Base, instruction)) continue;
                            IOperand narrowIndex; long narrowInner;
                            if (scalarIndices.Length == 0) { narrowIndex = new Immediate(scalarDelta / scalarSize); narrowInner = scalarDelta % scalarSize; }
                            else if (scalarIndices.Length == 1 && scalarIndices[0].Value == scalarSize && scalarDelta < scalarSize
                                && (StableFullWidthTerm(scalarIndices[0].Key, instruction)
                                    || narrowStoreSlot && BlockChainStable(memory, instruction)?.Contains(scalarIndices[0].Key) == true))
                            { narrowIndex = scalarIndices[0].Key; narrowInner = scalarDelta; }
                            else continue;
                            // (gap-typetail r7) the low bytes of an integer register stored inside the element (BTL_ACTION_PARAM.raw's low
                            // half: str w9, [arr + i*8 + 0x20]): the element's other bytes kept
                            if (narrowStoreSlot)
                            {
                                if (TypeTailRecovery.NarrowElementStore(method, instruction, array, element, narrowIndex, narrowInner, width, ref nextIndex)
                                    is not { } storePrefix) continue;
                                prefixes.AddRange(storePrefix);
                                changed = true;
                                continue;
                            }
                            if (TypeTailRecovery.NarrowElementLoad(method, instruction, array, element, narrowIndex, narrowInner, width,
                                    ref nextIndex, out var narrowPart, out var narrowPartType) is not { } narrowPrefix) continue;
                            prefixes.AddRange(narrowPrefix);
                            TypeTailRecovery.ConvertLoad(method, instruction, narrowPart!, narrowPartType!);
                            changed = true;
                            continue;
                        }
                        if (width != scalarSize) continue;
                        IOperand scalarIndex;
                        if (scalarIndices.Length == 0 && scalarDelta % scalarSize == 0) scalarIndex = new Immediate(scalarDelta / scalarSize);
                        else if (scalarIndices.Length == 1 && scalarIndices[0].Value == scalarSize && scalarDelta == 0
                            && StableFullWidthTerm(scalarIndices[0].Key, instruction)) scalarIndex = scalarIndices[0].Key;
                        // (gap-typetail r7) arr[i + q] of scalars through a base arr + 0x20 + q*size (sortChangePos: add x8, x0, #0x21;
                        // ldrb w0, [x8, w18, uxtw]), the index a loop counter read at the access itself or a stable term
                        else if (scalarIndices.Length == 1 && scalarIndices[0].Value == scalarSize && scalarDelta >= 0 && scalarDelta % scalarSize == 0
                            // (32-bit and narrower counters only: an I8 counter plus an I4 constant is no valid index arithmetic, and those
                            // loops are the pinned-pointer pass's - FieldStatus.RemoveDependPoke)
                            && scalarIndices[0].Key is { Type.FullName: "System.Int32" or "System.Byte" or "System.UInt16" or "System.Int16" or "System.SByte" } counter
                            && (StableFullWidthTerm(counter, instruction) || BlockChainStable(memory, instruction)?.Contains(counter) == true)
                            && FullWidthAddressStable(memory.Base, instruction))
                        {
                            if (scalarDelta == 0) scalarIndex = counter;
                            else
                            {
                                var shiftedName = "element_index_" + nextIndex;
                                var shifted = new LocalVariable(shiftedName, new Register(null, shiftedName), method.AppContext.SystemTypes.SystemInt32Type);
                                method.Locals.Add(shifted);
                                prefixes.Add(new Instruction(nextIndex++, OpCode.Add, shifted, counter, new Immediate(scalarDelta / scalarSize)));
                                scalarIndex = shifted;
                            }
                        }
                        else continue;
                        // (the index term itself was proven by StableFullWidthTerm above)
                        if (!FullWidthAddressStable(memory.Base, instruction)) continue;
                        instruction.SetOperand(slot, new ArrayAccess(array, scalarIndex));
                        if (slot == 1 && instruction.Operands[0] is LocalVariable { Type: null } loadedScalar) loadedScalar.Type = element;
                        changed = true;
                        continue;
                    }
                    if (!element.IsValueType || element.HasAnyGenericParameters() || ElementSize(element, pointerSize) != 0) continue;
                    var stride = MetadataElementSize(element, pointerSize);
                    var delta = checked(offset - ElementsOffset(pointerSize));
                    if (stride <= 0 || stride > int.MaxValue || delta < 0) continue;
                    var indices = terms.Where(t => t.Value != 0 && !ReferenceEquals(t.Key, array)).ToArray();
                    IOperand index;
                    long component;
                    if (indices.Length == 0)
                    {
                        index = new Immediate(delta / stride);
                        component = delta % stride;
                    }
                    else if (indices.Length == 1 && indices[0].Value == stride && delta < stride)
                    {
                        index = indices[0].Key;
                        component = delta;
                    }
                    // (BDSP fork) arr[i + q].f: [arr + i*size + 0x20 + q*size + f] (CreateWorpPoint reads the next element)
                    else if (indices.Length == 1 && indices[0].Value == stride && delta / stride is var q and > 0 and < 65536
                        && IndexSideOffset(memory, definitions) == 0
                        && indices[0].Key.Type?.FullName is "System.Int32" or "System.Int64" or "System.UInt32" or "System.UInt64"
                        && !laneIndices.Any(l => ReferenceEquals(l.Destination, indices[0].Key)))
                    {
                        var nextName = "element_index_" + nextIndex;
                        var next = new LocalVariable(nextName, new Register(null, nextName), indices[0].Key.Type);
                        method.Locals.Add(next);
                        prefixes.Add(new Instruction(nextIndex++, OpCode.Add, next, indices[0].Key, new Immediate(q)));
                        index = next;
                        component = delta % stride;
                    }
                    else continue;
                    if (Environment.GetEnvironmentVariable("CPP2IL_TRACE_ARRAY") == method.UnderlyingPointer.ToString("X"))
                        Console.Error.WriteLine($"struct element {instruction}: {element.FullName} stride {stride} component {component} width {width} index {index}");
                    if (width > stride || component > stride - width) continue;
                    foreach (var lane in laneIndices.Any(l => ReferenceEquals(l.Destination, index)) ? laneIndices : [])
                    {
                        lane.Index = nextIndex++;
                        prefixes.Add(lane);
                    }
                    // (gap-typetail) an access inside one element that no single field resolves (a narrow read of a wider field,
                    // a constant over several fields + padding, a zero store of a whole wrapper element): address the element
                    // (ref S e = ref arr[i]) and leave [e + component] to the struct-pointer passes (sub-field loads, constant lanes)
                    bool ElementBase()
                    {
                        // only what the later passes model exactly: a constant store (byte lanes), or a zero-extending load
                        // inside ONE integral leaf (sub-field load); never a packed multi-field register value
                        var constantStore = slot == 0 && instruction.Operands[1] is Immediate;
                        (long Offset, long Size) leafRange = default;
                        // (gap-typetail r7) or the low bytes of an integer register stored inside one wider integral leaf
                        var narrowStore = slot == 0 && instruction.Operands[1] is LocalVariable { Type: not null };
                        if (!constantStore)
                        {
                            if (slot != 1 && !narrowStore || ConstantStoreLaneRecovery.LeafRanges(element) is not { } leafRanges
                                || leafRanges.Where(r => r.Offset < component + width && component < r.Offset + r.Size).ToList()
                                    is not [var only] || only.Offset > component || component + width > only.Offset + only.Size
                                || width >= only.Size || slot == 1 && !TypeTailRecovery.UnsignedLoad(method.AppContext, instruction.NativeAddress)) return false;
                            leafRange = only;
                        }
                        // (gap-memory r17) a constant store may take a still-untyped counter as its index, as the exact-field path
                        // below does (record[i].pokemon and the zeroed record[i].time of one copy share &record[i])
                        if (index is LocalVariable { Type: null } && !constantStore || !TermsStable(terms, memory, instruction, LaneTerm))
                        {
                            if (Environment.GetEnvironmentVariable("CPP2IL_TRACE_ARRAY") == method.UnderlyingPointer.ToString("X"))
                                Console.Error.WriteLine($"element base refused {instruction}: index {index} terms unstable={!TermsStable(terms, memory, instruction, LaneTerm)}");
                            return false;
                        }
                        var elementName = "arrayElementAddress" + nextIndex;
                        var elementAddress = new LocalVariable(elementName, new Register(null, elementName), new ByRefTypeAnalysisContext(element));
                        var addressOf = new Instruction(nextIndex++, OpCode.Move, elementAddress, new AddressOf(new ArrayAccess(array, index)));
                        method.Locals.Add(elementAddress);
                        if (constantStore)
                        {
                            prefixes.Add(addressOf);
                            instruction.SetOperand(slot, new MemoryOperand(elementAddress, null, component, 0));
                            changed = true;
                            return true;
                        }
                        if (narrowStore)
                        {
                            if (NestedFieldAccess.Find(element, elementAddress, leafRange.Offset, (int)leafRange.Size, method) is not { } storeLeaf
                                || TypeTailRecovery.NarrowFieldStore(method, instruction, storeLeaf, component - leafRange.Offset, width, ref nextIndex)
                                    is not { } storePrefix) { method.Locals.Remove(elementAddress); return false; }
                            prefixes.Add(addressOf);
                            prefixes.AddRange(storePrefix);
                            changed = true;
                            return true;
                        }
                        // the narrow read here and now: field resolution would take the whole wider field at its start
                        if (NestedFieldAccess.Find(element, elementAddress, leafRange.Offset, (int)leafRange.Size, method) is not { } leaf
                            || TypeTailRecovery.NarrowFieldLoad(method, instruction, leaf, component - leafRange.Offset, width, ref nextIndex,
                                out var narrowPart, out var narrowPartType) is not { } narrowPrefix) { method.Locals.Remove(elementAddress); return false; }
                        prefixes.Add(addressOf);
                        prefixes.AddRange(narrowPrefix);
                        TypeTailRecovery.ConvertLoad(method, instruction, narrowPart!, narrowPartType!);
                        changed = true;
                        return true;
                    }
                    if(width==stride && slot==0 && instruction.Operands[1] is Immediate)
                    {
                        ElementBase();
                        continue;
                    }
                    if(width==stride)
                    {
                        // A real native whole-width scalar/vector transfer can
                        // be either a typed whole element, or the sole scalar
                        // field of a wrapper. Never guess from the width alone.
                        // (gap-typetail) wider than any native transfer: only a recovered whole-value read (ByRefReturnCopyRecovery's
                        // X0 = [P + B] of a returned struct) - the value's type below must still be the element's
                        if(width is not (1 or 2 or 4 or 8 or 16) && !(slot==1 && width>16)
                            || !TermsStable(terms,memory,instruction,LaneTerm))continue;
                        var value=instruction.Operands[slot==0?1:0];
                        if(slot==1 && value is not LocalVariable)continue;
                        var fullValueType=MaterializedType(value);
                        // (gap-typetail) once the fixpoint settled with the loaded value still untyped: a single-scalar-field
                        // element (CounterDesc { ulong max }) loaded into an integer register is its field
                        // (r5) a store too: an untyped INTEGER register written whole into such an element is its field
                        // (BTL_ACTION_PARAM { long raw }: arr[i] = *(long*)p, the pointer read typed only late)
                        if(fullValueType==null && soleFieldOfUntyped && value is LocalVariable {Type:null} untypedValue
                            && (slot==1 || untypedValue.Register.Name is ['X' or 'W', ..])
                            && element.Fields.Where(f=>!f.IsStatic && (f.Attributes&System.Reflection.FieldAttributes.Literal)==0).ToArray()
                                is [{Offset:0} soleField] && TypeSizes.IsScalarValueType(soleField.FieldType)
                            && soleField.FieldType.FullName is not ("System.Single" or "System.Double"))
                            fullValueType=soleField.FieldType;
                        // (gap-typetail) likewise a wrapper element whose one field is a REFERENCE (MEMBER { POKE[] member }):
                        // the 8 bytes read are that reference (ldr x12, [x10, #0x20]; ldr w13, [x12, #0x18] - its Length)
                        if(fullValueType==null && soleFieldOfUntyped && slot==1 && width==pointerSize && value is LocalVariable {Type:null}
                            && element.Fields.Where(f=>!f.IsStatic && (f.Attributes&System.Reflection.FieldAttributes.Literal)==0).ToArray()
                                is [{Offset:0} soleReference] && !soleReference.FieldType.IsValueType
                            && soleReference.FieldType is not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext or GenericParameterTypeAnalysisContext)
                            && !soleReference.FieldType.HasAnyGenericParameters())
                            fullValueType=soleReference.FieldType;
                        if(fullValueType==null)continue;
                        if(TrivialConstructorRecovery.SameType(fullValueType,element))
                        {
                            instruction.SetOperand(slot,new ArrayAccess(array,index));changed=true;continue;
                        }
                        if(slot==1 && component==0 && value is LocalVariable packed
                            && PackedLanes(method,element,width,fullValueType) is {} lanes)
                        {
                            // One native load of a whole small struct element into an
                            // integer register (ldr x, [arr,#0x20+i*8]); consumers take
                            // lanes by width / LSR. Rebuild the register value exactly:
                            // tmp = arr[i]; v = (ulong)tmp.f0 | (ulong)tmp.f1 << 32 ...
                            var elementName="arrayElementValue"+nextIndex;
                            var elementValue=new LocalVariable(elementName,new Register(null,elementName),element);
                            method.Locals.Add(elementValue);
                            prefixes.Add(new Instruction(nextIndex++,OpCode.Move,elementValue,new ArrayAccess(array,index)));
                            var wide=fullValueType;
                            IOperand? accumulated=null;
                            foreach(var (laneField,laneOffset,laneUnsigned) in lanes)
                            {
                                LocalVariable Temp(TypeAnalysisContext t){var n="packedLane"+nextIndex;var l=new LocalVariable(n,new Register(null,n),t);method.Locals.Add(l);return l;}
                                var raw=Temp(laneField.FieldType.IsEnumType?laneField.FieldType.EnumUnderlyingType!:laneField.FieldType);
                                prefixes.Add(new Instruction(nextIndex++,OpCode.Move,raw,new FieldReference(laneField,elementValue,laneOffset)));
                                var narrow=Temp(laneUnsigned);
                                prefixes.Add(new Instruction(nextIndex++,OpCode.NumericConvert,narrow,laneUnsigned,raw.Type!,raw));
                                var extended=Temp(wide);
                                prefixes.Add(new Instruction(nextIndex++,OpCode.NumericConvert,extended,wide,laneUnsigned,narrow));
                                IOperand lane=extended;
                                if(laneOffset!=0)
                                {
                                    var shifted=Temp(wide);
                                    prefixes.Add(new Instruction(nextIndex++,OpCode.ShiftLeft,shifted,extended,new Immediate(laneOffset*8)));
                                    lane=shifted;
                                }
                                if(accumulated==null){accumulated=lane;continue;}
                                var combined=Temp(wide);
                                prefixes.Add(new Instruction(nextIndex++,OpCode.Or,combined,accumulated,lane));
                                accumulated=combined;
                            }
                            instruction.SetOperands(packed,accumulated!);
                            instruction.NativeReadSize=0;
                            changed=true;continue;
                        }
                        var fields=element.Fields.Where(f=>!f.IsStatic
                            && (f.Attributes&System.Reflection.FieldAttributes.Literal)==0).ToArray();
                        if(fields.Length!=1 || fields[0].Offset!=0 || component!=0
                            || ElementSize(fields[0].FieldType,pointerSize)!=width
                            || !TrivialConstructorRecovery.SameType(fullValueType,fields[0].FieldType)
                               && !SameWidthInteger(fullValueType,fields[0].FieldType))continue;
                    }
                    var name = "arrayElementAddress" + nextIndex;
                    var address = new LocalVariable(name, new Register(null, name), new ByRefTypeAnalysisContext(element));
                    var field = NestedFieldAccess.FindInMemory(element, address, component, width);
                    // (gap-battlelogic r2) a leaf read together with the padding after it straight into a field of the leaf's own type
                    // (GShockMessageSummarizer.rank_GetDesc's pParam = RANK_EFFECT_DESC[i]: `ldr w8, [x8, #0x30]; str w8, [x19, #0x10]`
                    // of the 2-byte message_summarized + 2 padding bytes, the store already typed as pParam.message_summarized): the
                    // leaf alone - no other leaf in those bytes, the bytes inside the element, padding is never observable (also into a
                    // local already typed as the leaf: the copy's register before the coalescer folds it into the store)
                    if (field == null && slot == 1 && (instruction.Operands[0] switch { FieldReference f => f.Field.FieldType, LocalVariable l => l.Type, _ => null }) is { } paddedTargetType
                        && ConstantStoreLaneRecovery.LeafRanges(element) is { } paddedLeaves
                        && paddedLeaves.Where(r => r.Offset < component + width && component < r.Offset + r.Size).ToList() is [var paddedLeaf]
                        && paddedLeaf.Offset == component && paddedLeaf.Size < width && component + width <= stride
                        && NestedFieldAccess.FindInMemory(element, address, component, (int)paddedLeaf.Size) is { } paddedField
                        && TypeSizes.IsScalarValueType(paddedField.Field.FieldType.IsEnumType ? paddedField.Field.FieldType.EnumUnderlyingType ?? paddedField.Field.FieldType : paddedField.Field.FieldType)
                        && TrivialConstructorRecovery.SameType(paddedTargetType, paddedField.Field.FieldType))
                    {
                        field = paddedField;
                        instruction.NativeReadSize = (int)paddedLeaf.Size;
                    }
                    if (field == null)
                    {
                        if (Environment.GetEnvironmentVariable("CPP2IL_TRACE_ARRAY") == method.UnderlyingPointer.ToString("X"))
                            Console.Error.WriteLine($"no field {instruction}: element {element.FullName} component {component} width {width} index {index}");
                        // (gap-typetail r5) a raw piece of a whole-struct copy between this element and a struct of its type
                        if (!ElementBase() && !(index is LocalVariable { Type: null } || !TermsStable(terms, memory, instruction, LaneTerm))
                            && TypeTailRecovery.ElementPieceCopy(method, cfg, instruction, slot, array, index, element, component, width,
                                i => homes.GetValueOrDefault(i), ref nextIndex, prefixes))
                            changed = true;
                        continue;
                    }
                    // (BDSP fork) an enum and its underlying integer are the same storage (FLAG_INDEX = Aregment.data)
                    static string Storage(TypeAnalysisContext t) => (t.IsEnumType ? t.EnumUnderlyingType ?? t : t).FullName;
                    // (BDSP fork) a reference field read into a local / field of a base type (FieldPokemonEntity Pokemon into a
                    // UnityEngine.Object local) is the same pointer
                    static bool Holds(TypeAnalysisContext target, TypeAnalysisContext loaded) => Storage(target) == Storage(loaded)
                        || SameWidthInteger(target, loaded)
                        || !target.IsValueType && !loaded.IsValueType && Extensions.AccessibilityExtensions.IsAssignableTo(loaded, target);
                    if (slot == 1 && instruction.Operands[0] is FieldReference targetField
                        && !Holds(targetField.Field.FieldType, field.Field.FieldType)) continue;
                    // (gap-battlelogic r2) a register typed by a narrower use (a ushort call argument) that every definition loads at a wider
                    // integer field's full width (Section_FieldEffect_Add.getDefaultSuccessMessage_Ground: `ldr w2, [x8, #0x28]!` of the int
                    // strID_onBattleStart, its sign tested with `tbz w2, #31`, then passed to StrParam.Setup(.., ushort)): the field's type -
                    // the IL passes an int32 for the narrower parameter as the native register does
                    if (slot == 1 && instruction.Operands[0] is LocalVariable { Type: { } narrowKnown } narrowLoaded && !Holds(narrowKnown, field.Field.FieldType)
                        && Storage(narrowKnown) is "System.Byte" or "System.UInt16" or "System.Int16" or "System.SByte"
                        && Storage(field.Field.FieldType) is "System.Int32" or "System.UInt32" && width == 4
                        && !method.ParameterLocals.Contains(narrowLoaded)
                        && cfg.Instructions.Where(d => ReferenceEquals(d.Destination, narrowLoaded)).All(d =>
                            d is { OpCode: OpCode.Move, Operands: [_, MemoryOperand], NativeReadSize: 4 }
                            || d is { OpCode: OpCode.Move, Operands: [_, FieldReference wideRead] } && Storage(wideRead.Field.FieldType) == Storage(field.Field.FieldType)))
                        narrowLoaded.Type = field.Field.FieldType.IsEnumType ? field.Field.FieldType.EnumUnderlyingType ?? field.Field.FieldType : field.Field.FieldType;
                    if (slot == 1 && instruction.Operands[0] is LocalVariable { Type: { } known }
                        && !Holds(known, field.Field.FieldType)) continue;
                    var prefix = new Instruction(nextIndex++, OpCode.Move, address, new AddressOf(new ArrayAccess(array, index)));
                    prefixes.Add(prefix);
                    method.Locals.Add(address);
                    instruction.SetOperand(slot, field);
                    if (slot == 1 && instruction.Operands[0] is LocalVariable loaded && loaded.Type == null)
                    {
                        loaded.Type = field.Field.FieldType;
                        // (gap-memory r22) a class reference typed only now (a struct element's field after the type fixpoint:
                        // EvDataManager.PlaySe's _se_datas[i].AudioInstance): the fields read through it are resolved later
                        // (ResolveThroughTypedElements; [AudioInstance + 0x1C] = _playEventId)
                        InductionArrayAccessRecovery.LateTyped(method, loaded);
                    }
                    changed = true;
                }
                catch (OverflowException) { /* Keep unprovable native ranges as diagnostics. */ }
            }
            if (prefixes.Count == 0) continue;
            block.Instructions.InsertRange(block.Instructions.IndexOf(instruction), prefixes);
            // Usually branches name blocks, but retain correct entry semantics
            // for graphs whose jump operands directly name an instruction.
            foreach (var branch in cfg.Instructions)
            for (var slot = 0; slot < branch.Operands.Count; slot++)
                if (ReferenceEquals(branch.Operands[slot], instruction)) branch.SetOperand(slot, prefixes[0]);
        }
        return changed;
    }

    // The integer lanes of a small non-generic struct, packed little-endian in a
    // 4/8-byte register: every instance field integral/enum/bool/char, disjoint,
    // inside the width. Floats (HFA / bit casts) and references are not lanes.
    private static List<(FieldAnalysisContext Field,int Offset,TypeAnalysisContext Unsigned)>? PackedLanes(
        MethodAnalysisContext method,TypeAnalysisContext element,int width,TypeAnalysisContext registerType)
    {
        if(registerType.FullName is not ("System.Int64" or "System.UInt64" or "System.Int32" or "System.UInt32")
            || TypeSizes.UnboxedSize(registerType,8)!=width || element.IsGenericInstance || element.HasAnyGenericParameters()
            || element.IsEnumType || TypeSizes.UnboxedSize(element,8)!=width)return null;
        var fields=element.Fields.Where(f=>!f.IsStatic && (f.Attributes&System.Reflection.FieldAttributes.Literal)==0)
            .OrderBy(f=>f.Offset).ToArray();
        if(fields.Length==0)return null;
        var system=method.AppContext.SystemTypes;
        var lanes=new List<(FieldAnalysisContext,int,TypeAnalysisContext)>();
        var end=0;
        foreach(var field in fields)
        {
            var type=field.FieldType.IsEnumType?field.FieldType.EnumUnderlyingType:field.FieldType;
            TypeAnalysisContext? unsigned=type?.FullName switch {
                "System.Boolean" or "System.Byte" or "System.SByte"=>system.SystemByteType,
                "System.Char" or "System.Int16" or "System.UInt16"=>system.SystemUInt16Type,
                "System.Int32" or "System.UInt32"=>system.SystemUInt32Type,
                "System.Int64" or "System.UInt64"=>system.SystemUInt64Type,
                _=>null};
            if(unsigned==null || field.Offset<end)return null;
            var size=(int)TypeSizes.UnboxedSize(unsigned,8);
            if(field.Offset+size>width)return null;
            lanes.Add((field,field.Offset,unsigned));end=field.Offset+size;
        }
        return lanes;
    }

    internal static void RecoverAccesses(MethodAnalysisContext method)
    {
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        var pending = new List<(Instruction Instruction, int Operand, LocalVariable Array, LocalVariable Index, long Bias)>();
        HashSet<LocalVariable>? allocated = null;

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            RecoverAllocation(instruction);

            for (var i = 0; i < instruction.Operands.Count; i++)
            {
                if (instruction.Operands[i] is not MemoryOperand memory
                    || memory.Base is not LocalVariable { Type: SzArrayTypeAnalysisContext arrayType } array)
                    continue;

                if (memory.Index == null && memory.Scale == 0 && memory.Addend == LengthOffset(pointerSize))
                {
                    instruction.SetOperand(i, new ArrayLength(array));
                    continue;
                }

                if (ElementIndex(memory, arrayType, pointerSize) is { } index)
                    instruction.SetOperand(i, new ArrayAccess(array, index));
                // (gap-verify r10) a strength-reduced index that already counts the array header: [arr + j*s] with j = i + 0x20/s
                // (SoftwareKeyboard.OpenInternal's `for (; i < 8; i++) separateTextPos[i] = -1` as x8 = i + 8, str w9, [x10, x8,
                // lsl #2]) is arr[j - 0x20/s] - the same address, and the same bound (the native check was on i). Never for an
                // array allocated here: an alloca'd int buffer modelled as int[] (FindAllocaArrays) has its base register at
                // element 0, and an access the alloca scan did not tag is [buf + i*4], not a biased index
                // (ContestViewSystem.__UpdateSequence__'s `str w8, [x21, w22, sxtw #2]`)
                else if (BiasedElementIndex(memory, arrayType, pointerSize) is { } bias && memory.Index is LocalVariable biased
                         && !(allocated ??= method.ControlFlowGraph.Instructions.Where(a => a.OpCode == OpCode.NewArr && a.Operands.Count > 0 && a.Operands[0] is LocalVariable)
                             .Select(a => (LocalVariable)a.Operands[0]).ToHashSet()).Contains(array))
                    pending.Add((instruction, i, array, biased, bias));
            }
        }
        foreach (var (instruction, i, array, biased, bias) in pending)
        {
            var block = method.ControlFlowGraph.Blocks.FirstOrDefault(b => b.Instructions.Contains(instruction));
            if (block == null) continue;
            var name = $"array_index_{instruction.Index}_{i}";
            var index = new LocalVariable(name, new Register(null, name), biased.Type);
            method.Locals.Add(index);
            block.Instructions.Insert(block.Instructions.IndexOf(instruction), new Instruction(instruction.Index, OpCode.Subtract, index, biased, new Immediate(bias)) { NativeAddress = instruction.NativeAddress });
            instruction.SetOperand(i, new ArrayAccess(array, index));
        }
    }

    // the number of elements an index register runs ahead of the element it addresses (scaled by the element size, no addend
    // past the header): 0x20 - addend, in whole elements
    private static long? BiasedElementIndex(MemoryOperand memory, SzArrayTypeAnalysisContext arrayType, int pointerSize)
    {
        var elementSize = ElementSize(arrayType.ElementType, pointerSize);
        var ahead = ElementsOffset(pointerSize) - memory.Addend;
        if (memory.Index is not LocalVariable { Type: { } indexType } || !TypeSizes.IsScalarValueType(indexType) || elementSize == 0
            || memory.Scale != elementSize || ahead <= 0 || ahead % elementSize != 0 || memory.Addend < 0) return null;
        return ahead / elementSize;
    }

    // Group initializers after an array allocation together so ILSpy decompiles them better
    private static void GroupInitialisers(ISILControlFlowGraph cfg)
    {
        var movedAny = false;

        foreach (var block in cfg.Blocks.ToList())
        {
            foreach (var allocation in block.Instructions.ToList())
            {
                if (allocation.OpCode != OpCode.NewArr || allocation.Operands[0] is not LocalVariable array)
                    continue;

                var stores = new List<(Block Block, Instruction Instruction)>();
                var current = block;
                var index = current.Instructions.IndexOf(allocation) + 1;

                while (true)
                {
                    if (index >= current.Instructions.Count)
                    {
                        // only a straight-line run can be regrouped without changing what runs when
                        if (current.Successors.Count != 1 || current.Successors[0].Predecessors.Count != 1)
                            break;

                        current = current.Successors[0];
                        index = 0;
                        continue;
                    }

                    var instruction = current.Instructions[index];

                    if (IsElementStore(instruction, array))
                    {
                        stores.Add((current, instruction));
                        index++;
                        continue;
                    }

                    if (!ReadsArray(instruction, array))
                    {
                        index++;
                        continue;
                    }

                    // Found the first read. Move the allocation and its stores immediately in front, so the whole array is built in one chain with the elements already computed.
                    if (stores.Count > 1)
                    {
                        foreach (var (storeBlock, store) in stores)
                            storeBlock.Instructions.Remove(store);

                        block.Instructions.Remove(allocation);

                        var moved = new List<Instruction> { allocation };
                        moved.AddRange(stores.Select(s => s.Instruction));

                        current.Instructions.InsertRange(current.Instructions.IndexOf(instruction), moved);
                        movedAny = true;
                    }

                    break;
                }
            }
        }

        // Emptying a block out entirely leaves branches pointing at nothing to jump to
        if (movedAny)
            cfg.RemoveEmptyBlocks();
    }

    private static bool IsElementStore(Instruction instruction, LocalVariable array) =>
        instruction.OpCode == OpCode.Move && instruction.Operands[0] is ArrayAccess { Index: Immediate } stored
                                          && ReferenceEquals(stored.Array, array)
                                          && !ReadsArray(instruction, array);

    private static bool ReadsArray(Instruction instruction, LocalVariable array)
    {
        for (var i = 0; i < instruction.Operands.Count; i++)
        {
            if (i == 0 && instruction.OpCode == OpCode.Move)
                continue;

            var reads = instruction.Operands[i] switch
            {
                LocalVariable local => ReferenceEquals(local, array),
                ArrayAccess access => ReferenceEquals(access.Array, array),
                ArrayLength length => ReferenceEquals(length.Array, array),
                MemoryOperand memory => ReferenceEquals(memory.Base, array) || ReferenceEquals(memory.Index, array),
                AddressOf { Target: LocalVariable addressed } => ReferenceEquals(addressed, array),
                _ => false
            };

            if (reads)
                return true;
        }

        return false;
    }

    private static void RecoverAllocation(Instruction instruction)
    {
        // (BDSP 2026-12-02) an array the lift itself allocates (an alloca'd int buffer, NewArmV8InstructionSet.FindAllocaArrays)
        if (instruction is { OpCode: OpCode.NewArr, Operands: [LocalVariable { Type: null } allocated, SzArrayTypeAnalysisContext allocatedType, ..] })
        {
            allocated.Type = allocatedType;
            return;
        }
        // Call "SzArrayNew", result, typeof(T[]), length, ...
        // (gap-battlelogic r3) the class also as a local typed Il2CppClass<T[]> (clang kept it in a register across a merge: Section_Cheer
        // .applyCheerEffect's `new int[1]` on two ways)
        if (instruction is { Operands: [StringLiteral { Value: var classCallName }, LocalVariable, LocalVariable { Type: RuntimeClassTypeAnalysisContext { RepresentedType: SzArrayTypeAnalysisContext classArray } }, { }, ..] }
            && instruction.IsCall && ArrayNewFunctions.Contains(classCallName))
            instruction.SetOperand(2, classArray);
        if (!instruction.IsCall || instruction.Operands is not [StringLiteral { Value: var name }, LocalVariable result, TypeAnalysisContext type, { } length, ..]
            || !ArrayNewFunctions.Contains(name))
            return;

        instruction.OpCode = OpCode.NewArr;
        instruction.SetOperands(result, type, length);

        if (result.Type is not SzArrayTypeAnalysisContext)
            result.Type = type;
    }

    private static IOperand? ElementIndex(MemoryOperand memory, SzArrayTypeAnalysisContext arrayType, int pointerSize)
    {
        var elementSize = ElementSize(arrayType.ElementType, pointerSize);
        var offset = memory.Addend - ElementsOffset(pointerSize);

        if (offset < 0 || elementSize == 0 || offset % elementSize != 0)
            return null;

        if (memory.Index == null)
            return memory.Scale == 0 ? new Immediate(offset / elementSize) : null;

        return memory.Scale == elementSize && offset == 0 ? memory.Index : null;
    }

    private static long ElementSize(TypeAnalysisContext elementType, int pointerSize)
    {
        // (gap-battleui r4) T of an open body lifted from closed code: the size T has in every instantiation at its address
        if (elementType is GenericParameterTypeAnalysisContext && ClosedGenericArgumentSize.Of(ClosedGenericArgumentSize.Current, elementType) is var closedSize and > 0)
            return closedSize;
        if (!elementType.IsValueType)
            return pointerSize;

        return elementType.FullName switch
        {
            "System.Boolean" or "System.Byte" or "System.SByte" => 1,
            "System.Int16" or "System.UInt16" or "System.Char" => 2,
            "System.Int32" or "System.UInt32" or "System.Single" => 4,
            "System.Int64" or "System.UInt64" or "System.Double" => 8,
            "System.IntPtr" or "System.UIntPtr" => pointerSize,
            _ => 0 // struct arrays are handled by the element-address path, which sizes them from metadata
        };
    }

    // Recovers &array[i] over struct arrays. Struct elements are never loaded outright, the compiler
    // computes their address via lea chains and calls through it. We solve the index as a linear function
    // of a local and demand an exact hit on the metadata stride, so a real load can't match by accident.
    private static void RecoverStructElementAddresses(MethodAnalysisContext method)
    {
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        var cfg = method.ControlFlowGraph!;

        var definitions = SingleDefinitions(cfg);
        var uses = CollectUses(cfg);

        foreach (var instruction in cfg.Instructions)
        {
            if (instruction.IsCall)
            {
                for (var i = 1; i < instruction.Operands.Count; i++)
                {
                    if (MatchElementAddress(instruction.Operands[i], pointerSize, definitions) is { } inlined)
                        instruction.SetOperand(i, inlined);
                }

                continue;
            }

            // a Move from memory could be a load or a lifted lea, and only the uses tell them apart
            if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable destination, MemoryOperand] })
                continue;

            if (definitions.TryGetValue(destination, out var single) && single == null)
                continue;

            if (!uses.TryGetValue(destination, out var destinationUses) || destinationUses.Count == 0
                || !destinationUses.All(u => u.Instruction.IsCall || IsMemoryBase(u.Instruction.Operands[u.OperandIndex], destination)))
                continue;

            if (MatchElementAddress(instruction.Operands[1], pointerSize, definitions) is { } address)
                // (gap-verify r6) a destination typed as the element VALUE (an AAPCS64 stack-passed HFA argument copied out of the
                // array: TaskCameraMoveBezier.OnUpdate's CubicBezier(.., _points[2], _points[3], t) reads the two Vector3 with ldr x /
                // ldr s into the outgoing area, "stores M into a V local") is the load: arr[i], not &arr[i]
                instruction.SetOperand(1, destination.Type is { IsValueType: true } valueType and not ByRefTypeAnalysisContext and not PointerTypeAnalysisContext
                    && address.Target is ArrayAccess { Array.Type: SzArrayTypeAnalysisContext { ElementType: var element } }
                    && TrivialConstructorRecovery.SameType(element, valueType) ? address.Target : address);
        }
    }

    private static AddressOf? MatchElementAddress(IOperand operand, int pointerSize, Dictionary<LocalVariable, Instruction?> definitions)
    {
        if (operand is not MemoryOperand memory
            || memory.Base is not LocalVariable { Type: SzArrayTypeAnalysisContext arrayType } array)
            return null;

        var elementType = arrayType.ElementType;
        if (!elementType.IsValueType || ElementSize(elementType, pointerSize) != 0)
            return null;

        var elementSize = MetadataElementSize(elementType, pointerSize);
        if (elementSize <= 0)
            return null;

        return StructElementIndex(memory, array, elementSize, pointerSize, definitions) is { } index
            ? new AddressOf(new ArrayAccess(array, index))
            : null;
    }

    private static bool IsMemoryBase(IOperand operand, LocalVariable local)
        => operand is MemoryOperand { Base: LocalVariable baseLocal } && ReferenceEquals(baseLocal, local);

    // (BDSP) a closed generic struct (ValueTuple<HidenWazaType,int>): its laid-out size; metadata has none for the instance
    private static long MetadataElementSize(TypeAnalysisContext elementType, int pointerSize)
        => elementType is GenericInstanceTypeAnalysisContext { IsValueType: true }
            ? ClosedGenericValueLayout.TryGet(elementType, pointerSize)?.Size
                ?? ClosedGenericValueLayout.LayoutFields(elementType, pointerSize)?.Size ?? 0  // (gap-typetail) all-float generic structs too
            : TypeSizes.UnboxedSize(elementType, pointerSize);

    private static IOperand? StructElementIndex(MemoryOperand memory, LocalVariable array, long elementSize, int pointerSize,
        Dictionary<LocalVariable, Instruction?> definitions)
    {
        var indexAffine = memory.Index is LocalVariable indexLocal
            ? ScaleBy(Evaluate(indexLocal, definitions, 0), Math.Max(memory.Scale, 1))
            : new Affine(null, 0, 0);

        if (Sum(indexAffine, new Affine(null, 0, memory.Addend)) is not { } address)
            return null;

        if (ReferenceEquals(address.Root, array))
            return null;

        var offset = address.Offset - ElementsOffset(pointerSize);

        if (address.Root != null)
            return address.Multiplier == elementSize && offset == 0 ? address.Root : null;

        return offset >= 0 && offset % elementSize == 0 ? new Immediate(offset / elementSize) : null;
    }

    // value = Multiplier * Root + Offset (a null Root means it's just a constant)
    private readonly record struct Affine(LocalVariable? Root, long Multiplier, long Offset);

    private static Affine? Evaluate(IOperand operand, Dictionary<LocalVariable, Instruction?> definitions, int depth)
    {
        if (depth > 8)
            return null;

        switch (operand)
        {
            case Immediate { Value: var value }:
                return new Affine(null, 0, value);

            case LocalVariable local:
            {
                if (!definitions.TryGetValue(local, out var definition) || definition == null)
                    return new Affine(local, 1, 0);

                return definition switch
                {
                    { OpCode: OpCode.Move, Operands: [_, MemoryOperand lea] } => EvaluateLea(lea, definitions, depth + 1),
                    { OpCode: OpCode.Move, Operands: [_, var source] } => Evaluate(source, definitions, depth + 1),
                    { OpCode: OpCode.Add, Operands: [_, var left, var right] } => Sum(Evaluate(left, definitions, depth + 1), Evaluate(right, definitions, depth + 1)),
                    { OpCode: OpCode.ShiftLeft, Operands: [_, var left, Immediate { Value: >= 0 and < 32 } shift] } => ScaleBy(Evaluate(left, definitions, depth + 1), 1L << (int)shift.Value),
                    { OpCode: OpCode.Multiply, Operands: [_, var left, Immediate factor] } => ScaleBy(Evaluate(left, definitions, depth + 1), factor.Value),
                    _ => new Affine(local, 1, 0)
                };
            }

            default:
                return null;
        }
    }

    private static Affine? EvaluateLea(MemoryOperand lea, Dictionary<LocalVariable, Instruction?> definitions, int depth)
    {
        var result = (Affine?)new Affine(null, 0, lea.Addend);

        if (lea.Base != null)
            result = Sum(result, Evaluate(lea.Base, definitions, depth));

        if (lea.Index != null)
            result = Sum(result, ScaleBy(Evaluate(lea.Index, definitions, depth), Math.Max(lea.Scale, 1)));

        return result;
    }

    private static Affine? Sum(Affine? left, Affine? right)
    {
        if (left is not { } l || right is not { } r)
            return null;

        if (l.Root != null && r.Root != null && !ReferenceEquals(l.Root, r.Root))
            return null;

        return new Affine(l.Root ?? r.Root, l.Multiplier + r.Multiplier, l.Offset + r.Offset);
    }

    private static Affine? ScaleBy(Affine? value, long factor)
        => value is { } affine ? new Affine(affine.Root, affine.Multiplier * factor, affine.Offset * factor) : null;

    // null means the local has more than one definition
    private static Dictionary<LocalVariable, Instruction?> SingleDefinitions(ISILControlFlowGraph cfg)
    {
        var definitions = new Dictionary<LocalVariable, Instruction?>();

        foreach (var instruction in cfg.Instructions)
            if (instruction.Destination is LocalVariable destination)
                definitions[destination] = definitions.ContainsKey(destination) ? null : instruction;

        return definitions;
    }

    private static Dictionary<LocalVariable, List<(Instruction Instruction, int OperandIndex)>> CollectUses(ISILControlFlowGraph cfg)
    {
        var uses = new Dictionary<LocalVariable, List<(Instruction, int)>>();

        foreach (var instruction in cfg.Instructions)
        {
            for (var i = 0; i < instruction.Operands.Count; i++)
            {
                var operand = instruction.Operands[i];

                if (ReferenceEquals(operand, instruction.Destination))
                    continue;

                foreach (var local in OperandLocals(operand))
                {
                    if (!uses.TryGetValue(local, out var sites))
                        uses[local] = sites = [];
                    sites.Add((instruction, i));
                }
            }
        }

        return uses;
    }

    private static IEnumerable<LocalVariable> OperandLocals(IOperand operand)
    {
        switch (operand)
        {
            case LocalVariable direct:
                yield return direct;
                break;
            case MemoryOperand memory:
                if (memory.Base is LocalVariable baseLocal)
                    yield return baseLocal;
                if (memory.Index is LocalVariable indexLocal)
                    yield return indexLocal;
                break;
            case AddressOf { Target: LocalVariable addressed }:
                yield return addressed;
                break;
        }
    }
}
