using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-eh verify r3) A by-value struct parameter larger than 16 bytes (not an HFA) arrives as the address of the caller's copy
// (AAPCS64 B.4): its register is a pointer to the value. Reading the whole value through it - `ldr x9, [x3]; ldp .., [x3, #8]
// ...` copied into an outgoing argument slot, recovered as one full-width read `[inFldSpa]` (FieldEncount.WildWaterEncSingle
// forwarding its ENC_FLD_SPA) - is the parameter's own value: the read becomes the parameter (ldarg), the slot it was copied to
// takes the struct's type, and the calls handed that slot's address as a by-value argument receive its value. Only an exact
// read: offset 0, no index, the whole struct's width (or no recorded width); a narrower or offset read stays a field access or
// a marker.
public static class IndirectStructParameterRead
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        var count = 0;
        var trace = System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_PIECE") == method.UnderlyingPointer.ToString("X");
        foreach (var read in graph.Instructions.ToList())
        {
            if (trace && read.Operands.Count == 2 && read.Operands[1] is MemoryOperand { Base: LocalVariable pb } && method.ParameterLocals.Contains(pb))
                System.Console.Error.WriteLine($"param-read {read} read={read.NativeReadSize} write={read.NativeWriteSize} indirect={(pb.Type != null && NativeIndirectValueArgumentRecovery.IsIndirectAggregate(pb.Type))}");
            if (read is not { OpCode: OpCode.Move, Operands: [var destination, MemoryOperand { Base: LocalVariable { Type: { } type } parameter, Index: null, Addend: 0 }] }
                || !method.ParameterLocals.Contains(parameter) || parameter.IsThis || parameter.IsMethodInfo
                || parameter.IsReturnBuffer || !NativeIndirectValueArgumentRecovery.IsIndirectAggregate(type)) continue;
            var size = (int)TypeSizes.UnboxedSize(type, 8);
            if (read.NativeReadSize != 0 && read.NativeReadSize != size) continue;
            // (gap-memory r19) a full-width copy coalesced into one memory-to-memory move keeps the store's width: the whole field
            if (read.NativeWriteSize != 0 && !(read.NativeWriteSize == size && destination is FieldReference or ArrayAccess)) continue;
            if (destination is LocalVariable local)
            {
                if (local.Type != null && !TrivialConstructorRecovery.SameType(local.Type, type) || method.ParameterLocals.Contains(local)) continue;
                local.Type = type;
                read.SetOperand(1, parameter);
                read.NativeReadSize = 0;
                foreach (var call in graph.Instructions.Where(i => i.IsCall && i.Operands.Any(o => o is AddressOf { Target: LocalVariable t } && ReferenceEquals(t, local))).ToList())
                    NativeIndirectValueArgumentRecovery.Rewrite(method, call, CheckedUnboxRecovery.SupportsBinaryAgnostic(method.AppContext));
                count++;
            }
            // stored whole into a field / element of the struct's type (`this.matchingParam = p`)
            else if (destination is FieldReference { Field.FieldType: var fieldType } && TrivialConstructorRecovery.SameType(fieldType, type)
                || destination is ArrayAccess { Array.Type: SzArrayTypeAnalysisContext { ElementType: var elementType } } && TrivialConstructorRecovery.SameType(elementType, type))
            {
                read.SetOperand(1, parameter);
                read.NativeReadSize = 0;
                read.NativeWriteSize = 0;
                count++;
            }
        }
        return count;
    }
}
