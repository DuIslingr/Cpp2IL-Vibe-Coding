using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-verify r9) clang merges neighbouring element loads of a byte[] / short[] whose indices it proved in range into one wider
// load: ColorTagInfo..ctor `Color = new LMSColor(param[0], param[1], param[2], param[3])` after `param.Length == 4` is one
// `ldr w8, [x20, #0x20]` (no bounds checks left) stored into the 4-byte LMSColor field - lifted as `this.Color = param[0]`
// [read 4] ("stores I4 into a V:LMSColor field", and wrong: one byte for four). When the destination is a struct whose fields
// are integral lanes exactly one element wide, one per element, covering it with no padding, and the read is exactly that wide
// at a constant index: one lane store per element, `dst.lane_i = arr[k + i]` (each with its IL bounds check - the native code
// had proven them, so they never throw where it did not).
public static class WideArrayLaneRead
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var serial = graph.Instructions.Select(i => i.Index).DefaultIfEmpty(0).Max() + 1;
        var count = 0;
        foreach (var block in graph.Blocks)
            for (var n = 0; n < block.Instructions.Count; n++)
            {
                var move = block.Instructions[n];
                if (move is not { OpCode: OpCode.Move, Operands: [var destination, ArrayAccess { Array: { Type: SzArrayTypeAnalysisContext { ElementType: var element } } array, Index: Immediate index }] }
                    || element.IsEnumType || element.FullName is not ("System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16")) continue;
                var width = (int)TypeSizes.UnboxedSize(element, 8);
                var structType = destination switch
                {
                    FieldReference f => f.Field.FieldType,
                    LocalVariable { Type: { } t } => t,
                    _ => null
                };
                if (structType == null || move.NativeReadSize <= width || PackedStructLaneRecovery.FullLanes(structType) is not { } lanes
                    || lanes.Count * width != move.NativeReadSize || TypeSizes.UnboxedSize(structType, 8) != move.NativeReadSize
                    || lanes.Select((l, i) => l.Offset == i * width && TypeSizes.UnboxedSize(l.Storage, 8) == width).Any(ok => !ok)) continue;
                var stores = lanes.Select((lane, i) => new Instruction(serial + i, OpCode.Move,
                    destination is FieldReference parent
                        ? new FieldReference(lane.Field, parent.Local, (int)lane.Offset) { Parent = parent }
                        : new FieldReference(lane.Field, (LocalVariable)destination, (int)lane.Offset),
                    new ArrayAccess(array, new Immediate(index.Value + i)))
                    { NativeAddress = move.NativeAddress, NativeReadSize = width, NativeWriteSize = width }).ToList();
                serial += stores.Count;
                block.Instructions.InsertRange(n, stores);
                move.OpCode = OpCode.Nop;
                move.SetOperands();
                move.NativeReadSize = move.NativeWriteSize = 0;
                n += stores.Count;
                count++;
            }
        return count;
    }
}
