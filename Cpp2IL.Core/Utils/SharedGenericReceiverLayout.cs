using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Utils;

// (gap-memory r14) The open receiver of a generic type's own method (`this` of FromToPair<T>.ctor, TaskValueControl<TValue>.ctor):
// the native body that was analysed is the code of the closed instantiations registered at the SAME address
// (FromToPair<int>.ctor = stp w1, w2, [x0]). Their layouts are the layout of the bytes this body touches, so a field at
// an offset of the open receiver is the definition field that every such instantiation places there.
// Proof: every alias at the address that instantiates this method has a closed declaring type with a complete computed
// layout (value types: ClosedGenericValueLayout.LayoutFields; classes: GenericInstanceFieldLayout.InheritedFields), and all
// of them agree on each field's offset and size. Shared (__Canon) bodies have no concrete aliases here and are not touched;
// any disagreement, an open alias or a missing layout refuses.
public static class SharedGenericReceiverLayout
{
    public static IReadOnlyList<ClosedGenericValueLayout.FieldStorage>? FieldsFor(MethodAnalysisContext? method,TypeAnalysisContext owner)
    {
        var r=Core(method,owner);
        if(System.Environment.GetEnvironmentVariable("CPP2IL_DEBUG_RECV") is {} dbg && method!=null && method.FullName.Contains(dbg))
            System.Console.Error.WriteLine($"RECV {method.FullName} owner={owner.FullName} -> "+(r==null?"null":string.Join(",",r.Select(f=>$"{f.Field.Name}@{f.Offset}/{f.Size}"))));
        return r;
    }

    private static IReadOnlyList<ClosedGenericValueLayout.FieldStorage>? Core(MethodAnalysisContext? method,TypeAnalysisContext owner)
    {
        if(method==null || method is ConcreteGenericMethodAnalysisContext || method.IsStatic
            || method.AppContext.InstructionSet is not NewArmV8InstructionSet || method.AppContext.Binary.PointerSizeBytes!=8
            || method.UnderlyingPointer==0 || method.DeclaringType is not { } declaring
            || owner is not GenericInstanceTypeAnalysisContext open || !ReferenceEquals(open.GenericType,declaring)
            || !IsSelf(open,declaring)
            || !method.AppContext.MethodsByAddress.TryGetValue(method.UnderlyingPointer,out var aliases)
            || aliases.Count(m=>ReferenceEquals(m,method))!=1)return null;
        List<(FieldAnalysisContext Base,long Offset,long Size)>? agreed=null;
        foreach(var alias in aliases.OfType<ConcreteGenericMethodAnalysisContext>().Distinct())
        {
            if(!ReferenceEquals(alias.BaseMethodContext,method))continue;
            if(alias.DeclaringType is not GenericInstanceTypeAnalysisContext closed || !ReferenceEquals(closed.GenericType,declaring)
                || closed.HasAnyGenericParameters() || closed.IsValueType!=open.IsValueType
                || !SameRegisterAbi(method,alias))return null;
            var layout=closed.IsValueType
                ? ClosedGenericValueLayout.LayoutFields(closed,8)?.Fields.Select(f=>(Base:Base(f.Field),f.Offset,f.Size)).ToList()
                : GenericInstanceFieldLayout.InheritedFields(closed)?.Select(f=>(Base:Base(f.Field),f.Offset,f.Size)).ToList();
            if(layout==null || layout.Count==0)return null;
            if(agreed==null){agreed=layout;continue;}
            if(agreed.Count!=layout.Count)return null;
            for(var i=0;i<agreed.Count;i++)
                if(!ReferenceEquals(agreed[i].Base,layout[i].Base) || agreed[i].Offset!=layout[i].Offset || agreed[i].Size!=layout[i].Size)
                    return null;
        }
        if(agreed==null || agreed.Any(f=>!ReferenceEquals(f.Base.DeclaringType,declaring)
            && f.Base.DeclaringType is {GenericParameters.Count:>0}))return null; // a generic base's fields need its own instance
        // fields of a base class are not generic instances of the open receiver: they keep their own context
        return agreed.Select(f=>new ClosedGenericValueLayout.FieldStorage(
            ReferenceEquals(f.Base.DeclaringType,declaring)?new ConcreteGenericFieldAnalysisContext(f.Base,open):f.Base,
            f.Offset,f.Size)).ToArray();
    }

    // The open body's parameters typed by T were given integer registers (X1, X2, ...); that holds for the closed code only
    // when each such parameter (and an open return) is an integer-register value there: a reference or an integral/enum
    // scalar. A float T (TaskValueControl<float>: from/to in S0/S1, onUpdate in X1) or a struct T moves everything.
    private static bool SameRegisterAbi(MethodAnalysisContext open,ConcreteGenericMethodAnalysisContext closed)
    {
        if(open.Parameters.Count!=closed.Parameters.Count)return false;
        // (gap-battleui) the open body's own parameters were placed where the closed code has them (every closed instantiation at
        // the address agreeing on plain registers): Arm64CallingConventionResolver.ClosedInstanceRegisters
        if(open.AppContext.InstructionSet.CallingConventionResolver is Arm64CallingConventionResolver arm64
            && arm64.ClosedInstanceRegisters(open) is not null)return true;
        for(var i=0;i<open.Parameters.Count;i++)
            if(open.Parameters[i].ParameterType.HasAnyGenericParameters() && !IntegerRegister(closed.Parameters[i].ParameterType))return false;
        return !open.ReturnType.HasAnyGenericParameters() || IntegerRegister(closed.ReturnType);
    }

    private static bool IntegerRegister(TypeAnalysisContext type)
        => !type.HasAnyGenericParameters() && type is not ByRefTypeAnalysisContext
            && (!type.IsValueType || TypeSizes.IsScalarValueType(type) && !BaseCallingConventionResolver.IsFloatingPoint(type));

    // the definition's own instance: FromToPair`1<T> with T = its own parameter, in order
    private static bool IsSelf(GenericInstanceTypeAnalysisContext open,TypeAnalysisContext declaring)
    {
        if(open.GenericArguments.Count!=declaring.GenericParameters.Count)return false;
        for(var i=0;i<open.GenericArguments.Count;i++)
            if(open.GenericArguments[i] is not GenericParameterTypeAnalysisContext p
                || p.Type!=LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_VAR || p.Index!=i)return false;
        return true;
    }

    private static FieldAnalysisContext Base(FieldAnalysisContext field)
        => field is ConcreteGenericFieldAnalysisContext concrete?concrete.BaseFieldContext:field;
}
