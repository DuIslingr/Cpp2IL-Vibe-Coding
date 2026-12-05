using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Analysis;

public static class NestedFieldAccess
{
    // A native byte range distinguishes a whole struct store from a scalar
    // store to its first field at exactly the same address.
    public static FieldReference? Find(TypeAnalysisContext owner,LocalVariable root,long offset,int width,MethodAnalysisContext? nativeMethod=null)
        => Find(owner,root,offset,width,null,new HashSet<TypeAnalysisContext>(),8,nativeMethod,false);

    // (gap-typetail) a field of a value in MEMORY (an array element, a ref): closed generic structs are laid out even when they
    // are all-float (ClosedGenericValueLayout.LayoutFields) - their ABI class does not matter for an address
    public static FieldReference? FindInMemory(TypeAnalysisContext owner,LocalVariable root,long offset,int width,MethodAnalysisContext? nativeMethod=null)
        => Find(owner,root,offset,width,null,new HashSet<TypeAnalysisContext>(),8,nativeMethod,false,true);

    // Taking a managed ref to a reference slot does not dereference the object
    // stored in it. Allow the exact complete slot only for address consumers;
    // ordinary memory reads retain their existing conservative contract.
    public static FieldReference? FindAddress(TypeAnalysisContext owner,LocalVariable root,long offset,int width,MethodAnalysisContext? nativeMethod=null)
        => Find(owner,root,offset,width,null,new HashSet<TypeAnalysisContext>(),8,nativeMethod,true);

    private static FieldReference? Find(TypeAnalysisContext owner,LocalVariable root,long offset,int width,FieldReference? parent,HashSet<TypeAnalysisContext> seen,int remaining,MethodAnalysisContext? nativeMethod,bool addressOnly,bool inMemory=false)
    {
        if(width<=0 || remaining<=0 || offset<0 || offset>long.MaxValue-width
            || owner.AppContext.Binary.PointerSizeBytes!=8 || !seen.Add(owner)) return null;
        if(!owner.IsValueType && root.Type is ByRefTypeAnalysisContext)return null;
        var fields=new List<(FieldAnalysisContext Field,long Offset,long Size)>();var fromReceiver=false;
        for(var type=owner;type!=null;type=type.BaseType)
        {
            if(type is GenericInstanceTypeAnalysisContext && !type.IsValueType)
            {
                var layout=GenericInstanceFieldLayout.InheritedFields(owner,allowOpenReferenceFields:owner.HasAnyGenericParameters());
                // (gap-memory r14) the open receiver of the generic class's own method: the layout of the closed
                // instantiations whose code this body is
                if(layout==null && ReferenceEquals(type,owner) && SharedGenericReceiverLayout.FieldsFor(nativeMethod,owner) is {} receiver)
                {
                    layout=receiver.Select(f=>new GenericInstanceFieldLayout.FieldStorage(f.Field,f.Offset,f.Size)).ToList();
                    fromReceiver=true;
                }
                if(layout==null)
                {
                    // (BDSP fork) The non-generic derived classes already collected carry exact
                    // metadata offsets (PlayerWork : PlayerPrefsProvider<PlayerWork>): keep them
                    // and leave only the generic base's storage unresolved - it lies below them.
                    if(fields.Count==0)return null;
                    var floor=fields.Min(f=>f.Offset);
                    fields.RemoveAll(f=>f.Offset<floor);
                    break;
                }
                fields.Clear();fields.AddRange(layout.Select(f=>(f.Field,f.Offset,f.Size)));
                break;
            }
            if(type is GenericInstanceTypeAnalysisContext && type.IsValueType)
            {
                var layout=ClosedGenericValueLayout.Fields(type,8)
                    ??(nativeMethod==null?null:SharedGenericReturnLayout.FieldsFor(nativeMethod,type))
                    // (gap-dispatch r3b) an open struct over the method's own reference-shared T (List<T>.Enumerator in shared code)
                    ??(nativeMethod==null?null:ClosedGenericValueLayout.Fields(type,8,t=>SharedGenericContext.IsReferenceShared(nativeMethod,t)))
                    ??(inMemory?ClosedGenericValueLayout.LayoutFields(type,8)?.Fields:null);
                // (gap-memory r14) the open receiver of the generic struct's own method (FromToPair<T>.ctor)
                if(layout==null && ReferenceEquals(type,owner) && SharedGenericReceiverLayout.FieldsFor(nativeMethod,type) is {} receiver)
                {layout=receiver;fromReceiver=true;}
                if(layout==null)return null;
                fields.AddRange(layout.Select(f=>(f.Field,f.Offset,f.Size)));
            }
            else fields.AddRange(type.Fields.Where(f=>!f.IsStatic
                && (f.Attributes&FieldAttributes.Literal)==0 && f.Offset>=0)
                .Select(f=>(f,(long)f.Offset,StorageSize(f.FieldType,addressOnly,inMemory))));
        }
        var matches=fields.Where(f=>f.Size>0 && offset>=f.Offset && offset+width<=f.Offset+f.Size).ToArray();
        // (gap-classmeta) an explicit layout overlays fields on the same bytes (Color32: int rgba at 0 under bytes r,g,b,a):
        // the one field occupying exactly the accessed range is those bytes (`ldr b0, [c, #3]` is c.a, not part of c.rgba)
        if(matches.Length>1 && (owner.Attributes&TypeAttributes.LayoutMask)==TypeAttributes.ExplicitLayout
            && matches.Where(f=>f.Offset==offset && f.Size==width).ToArray() is [var exact]) matches=[exact];
        if(matches.Length!=1 || matches[0].Offset>int.MaxValue) return null;
        var field=matches[0].Field;var delta=offset-matches[0].Offset;
        // Each link identifies its own storage start, not the requested leaf
        // address. Otherwise parent+child offsets count a component twice.
        var access=new FieldReference(field,root,(int)matches[0].Offset){Parent=parent};
        // A reference INSIDE a proven inline value type is an exact pointer
        // slot, not another embedded object layout. Never descend through it
        // or reinterpret a partial pointer read as a managed reference.
        // (gap-memory r14) a slot of the open receiver's layout typed by the open parameter (or any reference) is accessed
        // whole only: its storage size is the aliases' proof, its inner layout is T's and unknown here
        if(fromReceiver && (field.FieldType.HasAnyGenericParameters() || !field.FieldType.IsValueType))
            return delta==0 && width==matches[0].Size ? access : null;
        if(!field.FieldType.IsValueType)
            return (addressOnly || parent!=null || owner.IsValueType) && delta==0 && width==8 ? access : null;
        if(delta==0 && TypeSizes.UnboxedSize(field.FieldType,8)==width) return access;
        return Find(field.FieldType,root,delta,width,access,seen,remaining-1,nativeMethod,addressOnly,inMemory);
    }

    // (BDSP fork) an address consumer may also take a pointer-typed field's own slot (ref T* : in m_buffer); value reads keep
    // the old contract (no pointer fields)
    // (gap-memory r22) in memory, a closed generic struct field has its per-instantiation layout size even when all-float (a
    // FromToPair<Vector2> field of a class: TaskRadialBlurControl._center; the ABI size proof refuses HFAs)
    private static long StorageSize(TypeAnalysisContext type,bool addressOnly=false,bool inMemory=false)
    {
        if(inMemory && type is GenericInstanceTypeAnalysisContext { IsValueType: true } && !type.HasAnyGenericParameters()
            && TypeSizes.UnboxedSize(type,8) is <= 0 && ClosedGenericValueLayout.LayoutFields(type,8) is { } layout) return layout.Size;
        if(type.IsValueType) return TypeSizes.UnboxedSize(type,8);
        if(addressOnly && type is PointerTypeAnalysisContext) return 8;
        return !type.HasAnyGenericParameters() && type.Type is
            Il2CppTypeEnum.IL2CPP_TYPE_CLASS or Il2CppTypeEnum.IL2CPP_TYPE_STRING
            or Il2CppTypeEnum.IL2CPP_TYPE_OBJECT or Il2CppTypeEnum.IL2CPP_TYPE_SZARRAY
            or Il2CppTypeEnum.IL2CPP_TYPE_ARRAY or Il2CppTypeEnum.IL2CPP_TYPE_GENERICINST ? 8 : 0;
    }
}
