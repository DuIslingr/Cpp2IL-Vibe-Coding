using System.Collections.Generic;
using System.Diagnostics.CodeAnalysis;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Logging;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;
using LibCpp2IL;
using LibCpp2IL.Reflection;

namespace Cpp2IL.Core.Il2CppApiFunctions;

[SuppressMessage("ReSharper", "InconsistentNaming")]
public abstract class BaseKeyFunctionAddresses
{
    public ulong il2cpp_codegen_initialize_method; //Either this
    public ulong il2cpp_codegen_initialize_runtime_metadata; //Or this, are present, depending on metadata version, but not exported.
    public ulong il2cpp_codegen_initialize_runtime_metadata_inline; //Thunk of the above without the memory barrier, and it hands the value back. Exception handlers use it.
    public ulong il2cpp_vm_metadatacache_initializemethodmetadata; //This is thunked from the above (but only pre-27?)
    public ulong il2cpp_runtime_class_init_export; //Api function (exported)
    public ulong il2cpp_runtime_class_init_actual; //Thunked from above
    public ulong il2cpp_codegen_runtime_class_init; //Thunked TO the above, called by managed method bodies
    public ulong il2cpp_object_new; //Api Function (exported)
    public ulong il2cpp_vm_object_new; //Thunked from above
    public ulong il2cpp_codegen_object_new; //Thunked TO above
    public ulong il2cpp_array_new_specific; //Api function (exported)
    public ulong il2cpp_vm_array_new_specific; //Thunked from above
    public ulong SzArrayNew; //Thunked TO above.
    public ulong il2cpp_type_get_object; //Api function (exported)
    public ulong il2cpp_vm_reflection_get_type_object; //Thunked from above
    public ulong il2cpp_resolve_icall; //Api function (exported)
    public ulong InternalCalls_Resolve; //Thunked from above.

    public ulong il2cpp_string_new; //Api function (exported)
    public ulong il2cpp_vm_string_new; //Thunked from above
    public ulong il2cpp_string_new_wrapper; //Api function
    public ulong il2cpp_vm_string_newWrapper; //Thunked from above
    public ulong il2cpp_codegen_string_new_wrapper; //Not sure if actual name, used in ARM64 attribute gens, thunks TO above.

    public ulong il2cpp_value_box; //Api function (exported)
    public ulong il2cpp_vm_object_box; //Thunked from above

    public ulong il2cpp_object_unbox; //Api function
    public ulong il2cpp_vm_object_unbox; //Thunked from above

    public ulong il2cpp_raise_exception; //Api function (exported)
    public ulong il2cpp_vm_exception_raise; //Thunked from above
    public ulong il2cpp_codegen_raise_exception; //Thunked TO above. don't know real name.

    public ulong il2cpp_vm_object_is_inst; //Not exported, not thunked. Can be located via the Type#IsInstanceOfType icall.

    public ulong il2cpp_codegen_write_barrier; //Not exported, not thunked. Located via corlib methods which store a reference into a field. Zero if the build has write barriers disabled.

    public ulong AddrPInvokeLookup; //TODO Re-find this and fix name

    // (BDSP fork) P/Invoke string marshalling, inlined into callers of a P/Invoke along with its wrapper. Never exported; named via
    // CPP2IL_KEY_FUNCTIONS. il2cpp_codegen_marshal_string(String*) -> char* = PlatformInvoke::MarshalCSharpStringToCppString
    // (null -> null, UTF-16 -> UTF-8, MarshalAlloc::Allocate(len + 1), strcpy); il2cpp_codegen_marshal_free(void*) = if (p)
    // MarshalAlloc::Free(p). PInvokeStringMarshalRecovery folds both away around a call of the P/Invoke itself.
    public ulong il2cpp_codegen_marshal_string;
    public ulong il2cpp_codegen_marshal_free;

    // (gap-calls r8) il2cpp_codegen_marshal_delegate(MulticastDelegate*) -> Il2CppMethodPointer = PlatformInvoke::MarshalDelegate
    // (null -> null; the reverse P/Invoke wrapper's address for the delegate's method): a delegate argument of a P/Invoke. Nothing
    // is freed afterwards. PInvokeStringMarshalRecovery folds it away around a call of the P/Invoke itself.
    public ulong il2cpp_codegen_marshal_delegate;

    // (gap-calls) il2cpp_codegen_type_append_assembly_name_if_necessary(String* typeName, const char* callingAssembly) -> String*
    // = vm::Type::AppendAssemblyNameIfNecessary: what IL2CPP's il2cpp_codegen_get_type puts in front of Type.GetType(string[, bool])
    // (t = GetType(qualified); if (t == null) t = GetType(typeName)) - the calling assembly as a lookup hint. Folded to the type
    // name itself: CoreCLR's Type.GetType(string) searches the calling assembly on its own.
    public ulong il2cpp_codegen_type_append_assembly_name;

    // (gap-calls r3) il2cpp_codegen_md_array_new? = GenArrayNew(Il2CppClass* arrayClass, il2cpp_array_size_t* lengths) -> Array*:
    // `new T[a, b]` (BDSP 0x2AFB10: mov x2, xzr; b Array::NewFull(klass, lengths, lowerBounds = NULL)). MultiDimensionalArrayRecovery.
    public ulong il2cpp_codegen_md_array_new;

    public IEnumerable<KeyValuePair<string, ulong>> Pairs => resolvedAddressMap;

    protected ApplicationAnalysisContext _appContext = null!; //Always initialized before used

    protected LibCpp2IlReflectionCache ReflectionCache =>
        _appContext.LibCpp2IlContext.ReflectionCache;

    private readonly Dictionary<string, ulong> resolvedAddressMap = [];
    private readonly HashSet<ulong> resolvedAddressSet = [];

    public bool IsKeyFunctionAddress(ulong address)
    {
        return address != 0 && resolvedAddressSet.Contains(address);
    }

    private void FindExport(string name, out ulong ptr)
    {
        Logger.Verbose($"\tLooking for Exported {name} function...");
        ptr = _appContext.Binary.GetVirtualAddressOfExportedFunctionByName(name);

        Logger.VerboseNewline(ptr == 0 ? "Not found" : $"Found at 0x{ptr:X}");
    }

    public virtual void Find(ApplicationAnalysisContext applicationAnalysisContext)
    {
        // (BDSP fork) the type-test passes read Il2CppClass::typeHierarchyDepth from the verified profile's layout
        Analysis.RuntimeMetadataLayout.HierarchyDepth = applicationAnalysisContext.UnityVersion.Major == 2019 ? 0x128 : 0x120;
        _appContext = applicationAnalysisContext;
        Init(applicationAnalysisContext);

        //Try to find System.Exception (should always be there)
        TryGetInitMetadataFromException();

        //New Object
        FindExport("il2cpp_object_new", out il2cpp_object_new);

        //Type => Object
        FindExport("il2cpp_type_get_object", out il2cpp_type_get_object);

        //Resolve ICall
        FindExport("il2cpp_resolve_icall", out il2cpp_resolve_icall);

        //New String
        FindExport("il2cpp_string_new", out il2cpp_string_new);

        //New string wrapper
        FindExport("il2cpp_string_new_wrapper", out il2cpp_string_new_wrapper);

        //Box Value
        FindExport("il2cpp_value_box", out il2cpp_value_box);

        //Unbox Value
        FindExport("il2cpp_object_unbox", out il2cpp_object_unbox);

        //Raise Exception
        FindExport("il2cpp_raise_exception", out il2cpp_raise_exception);

        //Class Init
        FindExport("il2cpp_runtime_class_init", out il2cpp_runtime_class_init_export);

        //New array of fixed size
        FindExport("il2cpp_array_new_specific", out il2cpp_array_new_specific);

        //Object IsInst
        il2cpp_vm_object_is_inst = GetObjectIsInstFromSystemType();

        //GC write barrier
        il2cpp_codegen_write_barrier = GetWriteBarrier();

        AttemptInstructionAnalysisToFillGaps();

        FindThunks();
        ApplyOverrides();
        InitializeResolvedAddresses();
    }

    // CPP2IL_KEY_FUNCTIONS=<file>: "fieldName=0xADDRESS" lines (# comments) for binaries whose il2cpp API is not exported - e.g.
    // Nintendo Switch NSOs, where every lookup above that starts from an export finds nothing and every codegen helper call
    // stays unresolved. Applied after the search, so they win over (and survive) it.
    public readonly System.Collections.Generic.Dictionary<ulong, string> ExceptionHelperOverrides = new();
    // (BDSP fork) "raiser:0xADDRESS=1": a helper verified by hand never to return (it raises) - e.g. bl Raise; udf
    public readonly HashSet<ulong> KnownRaisers = new();

    // (BDSP fork) key functions the user's CPP2IL_KEY_FUNCTIONS file named: identified by hand for this binary, so a pass that
    // otherwise proves a helper by hashing its body (bodies differ per toolchain) may take the override as that proof
    public readonly HashSet<string> Overridden = new();

    private void ApplyOverrides()
    {
        var path = Cpp2IL.Core.Api.GeneratorProfile.KeyFunctions;
        if (string.IsNullOrEmpty(path))
            return;
        foreach (var raw in System.IO.File.ReadAllLines(path))
        {
            var line = raw.Split('#')[0].Trim();
            var eq = line.IndexOf('=');
            if (eq <= 0)
                continue;
            var name = line[..eq].Trim();
            var value = line[(eq + 1)..].Trim();
            // "exception:0xADDRESS=Namespace.Type": a runtime helper that builds that exception for the caller to raise (an injected
            // bounds or null check) whose native shape ThrowHelperRecovery does not recognise in this binary
            if (name.StartsWith("raiser:", System.StringComparison.Ordinal))
            {
                var raiserAt = name["raiser:".Length..].Trim();
                KnownRaisers.Add(raiserAt.StartsWith("0x", System.StringComparison.OrdinalIgnoreCase) ? System.Convert.ToUInt64(raiserAt[2..], 16) : System.Convert.ToUInt64(raiserAt));
                continue;
            }
            if (name.StartsWith("exception:", System.StringComparison.Ordinal))
            {
                var at = name["exception:".Length..].Trim();
                ExceptionHelperOverrides[at.StartsWith("0x", System.StringComparison.OrdinalIgnoreCase) ? System.Convert.ToUInt64(at[2..], 16) : System.Convert.ToUInt64(at)] = value;
                Logger.InfoNewline($"Exception helper override: {at} -> {value}", "KFA");
                continue;
            }
            var field = GetType().GetField(name, System.Reflection.BindingFlags.Public | System.Reflection.BindingFlags.Instance);
            if (field == null || field.FieldType != typeof(ulong))
            {
                Logger.WarnNewline($"Key function override: no field {name}", "KFA");
                continue;
            }
            var address = value.StartsWith("0x", System.StringComparison.OrdinalIgnoreCase)
                ? System.Convert.ToUInt64(value[2..], 16) : System.Convert.ToUInt64(value);
            field.SetValue(this, address);
            Overridden.Add(name);
            Logger.InfoNewline($"Key function override: {name} = 0x{address:X}", "KFA");
        }
        // (sp-gaps 2026-12-12) the helpers only a key file can name (no search finds them): one the file leaves out turns its passes
        // off without any other sign. Shining Pearl's file, derived from Diamond's before these five were added, lacked them all:
        // every P/Invoke wrapper that marshals a string, array or delegate stayed "Method not found" (nn.hid.Npad.SetSupportedIdType,
        // 95 AkSoundEngine methods, MessageStudio, PlayReport), `new T[a, b]` and Type.GetType's assembly hint too. Say so.
        foreach (var (name, passes) in FileOnlyKeyFunctions)
            if ((ulong)GetType().GetField(name)!.GetValue(this)! == 0)
                Logger.WarnNewline($"Key function file {path} does not name {name}: {passes} stay unresolved", "KFA");
    }

    // (sp-gaps) the key functions only CPP2IL_KEY_FUNCTIONS names, and what is left unresolved without each
    private static readonly (string Name, string Passes)[] FileOnlyKeyFunctions =
    [
        (nameof(il2cpp_codegen_marshal_string), "P/Invoke wrappers that marshal strings, arrays or delegates (PInvokeStringMarshalRecovery)"),
        (nameof(il2cpp_codegen_marshal_free), "P/Invoke wrappers that marshal strings, arrays or delegates (PInvokeStringMarshalRecovery)"),
        (nameof(il2cpp_codegen_marshal_delegate), "P/Invoke wrappers with a delegate argument"),
        (nameof(il2cpp_codegen_type_append_assembly_name), "Type.GetType calls with IL2CPP's assembly-name hint"),
        (nameof(il2cpp_codegen_md_array_new), "multi-dimensional array allocations (MultiDimensionalArrayRecovery)"),
    ];

    protected void TryGetInitMetadataFromException()
    {
        //Exception.get_Message() - first call is either to codegen_initialize_method (< v27) or codegen_initialize_runtime_metadata
        Logger.VerboseNewline("\tLooking for Type System.Exception, Method get_Message...");

        var type = ReflectionCache.GetType("Exception", "System")!;
        Logger.VerboseNewline("\t\tType Located. Ensuring method exists...");
        var targetMethod = type.Methods!.FirstOrDefault(m => m.Name == "get_Message");
        if (targetMethod != null) //Check struct contains valid data
        {
            Logger.VerboseNewline($"\t\tTarget Method Located at {targetMethod.MethodPointer}. Taking first CALL as the (version-specific) metadata initialization function...");

            var target = FindFirstCallTargetInMethod(targetMethod.MethodPointer);

            if (target == 0)
            {
                Logger.WarnNewline("Couldn't find any call instructions in the method body. This is not expected. Will not have metadata initialization function.");
                return;
            }

            if (_appContext.MetadataVersion < 27)
            {
                il2cpp_codegen_initialize_method = target;
                Logger.VerboseNewline($"\t\til2cpp_codegen_initialize_method => 0x{il2cpp_codegen_initialize_method:X}");
            }
            else
            {
                il2cpp_codegen_initialize_runtime_metadata = target;
                Logger.VerboseNewline($"\t\til2cpp_codegen_initialize_runtime_metadata => 0x{il2cpp_codegen_initialize_runtime_metadata:X}");
            }
        }
    }

    // the address the first call instruction in the method at methodVa targets, or 0 if there is none or this isn't supported
    protected virtual ulong FindFirstCallTargetInMethod(ulong methodVa) => 0;

    protected virtual void AttemptInstructionAnalysisToFillGaps()
    {
    }

    private void FindThunks()
    {
        if (il2cpp_object_new != 0)
        {
            Logger.Verbose("\tMapping il2cpp_object_new to vm::Object::New...");
            il2cpp_vm_object_new = FindFunctionThisIsAThunkOf(il2cpp_object_new, true);
            Logger.VerboseNewline($"Found at 0x{il2cpp_vm_object_new:X}");
        }

        if (il2cpp_vm_object_new != 0)
        {
            Logger.Verbose("\tLooking for il2cpp_codegen_object_new as a thunk of vm::Object::New...");

            var potentialThunks = FindAllThunkFunctions(il2cpp_vm_object_new, 16);

            //Sort by caller count in ascending order
            var list = potentialThunks.Select(ptr => (ptr, count: GetCallerCount(ptr))).ToList();
            list.SortByExtractedKey(pair => pair.count);

            //Sort in descending order - most called first
            list.Reverse();

            //Take first as the target
            il2cpp_codegen_object_new = list.FirstOrDefault().ptr;

            Logger.VerboseNewline($"Found at 0x{il2cpp_codegen_object_new:X}");
        }

        if (il2cpp_type_get_object != 0)
        {
            Logger.Verbose("\tMapping il2cpp_resolve_icall to Reflection::GetTypeObject...");
            il2cpp_vm_reflection_get_type_object = FindFunctionThisIsAThunkOf(il2cpp_type_get_object);
            Logger.VerboseNewline($"Found at 0x{il2cpp_vm_reflection_get_type_object:X}");
        }

        if (il2cpp_resolve_icall != 0)
        {
            Logger.Verbose("\tMapping il2cpp_resolve_icall to InternalCalls::Resolve...");
            InternalCalls_Resolve = FindFunctionThisIsAThunkOf(il2cpp_resolve_icall);
            Logger.VerboseNewline($"Found at 0x{InternalCalls_Resolve:X}");
        }

        if (il2cpp_string_new != 0)
        {
            Logger.Verbose("\tMapping il2cpp_string_new to String::New...");
            il2cpp_vm_string_new = FindFunctionThisIsAThunkOf(il2cpp_string_new);
            Logger.VerboseNewline($"Found at 0x{il2cpp_vm_string_new:X}");
        }

        if (il2cpp_string_new_wrapper != 0)
        {
            Logger.Verbose("\tMapping il2cpp_string_new_wrapper to String::NewWrapper...");
            il2cpp_vm_string_newWrapper = FindFunctionThisIsAThunkOf(il2cpp_string_new_wrapper);
            Logger.VerboseNewline($"Found at 0x{il2cpp_vm_string_newWrapper:X}");
        }

        if (il2cpp_vm_string_newWrapper != 0)
        {
            Logger.Verbose("\tMapping String::NewWrapper to il2cpp_codegen_string_new_wrapper...");
            il2cpp_codegen_string_new_wrapper = FindAllThunkFunctions(il2cpp_vm_string_newWrapper, 0, il2cpp_string_new_wrapper).FirstOrDefault();
            Logger.VerboseNewline($"Found at 0x{il2cpp_codegen_string_new_wrapper:X}");
        }

        if (il2cpp_value_box != 0)
        {
            Logger.Verbose("\tMapping il2cpp_value_box to Object::Box...");
            il2cpp_vm_object_box = FindFunctionThisIsAThunkOf(il2cpp_value_box);
            Logger.VerboseNewline($"Found at 0x{il2cpp_vm_object_box:X}");
        }

        if (il2cpp_object_unbox != 0)
        {
            Logger.Verbose("\tMapping il2cpp_object_unbox to Object::Unbox...");
            il2cpp_vm_object_unbox = FindFunctionThisIsAThunkOf(il2cpp_object_unbox);
            Logger.VerboseNewline($"Found at 0x{il2cpp_vm_object_unbox:X}");
        }

        if (il2cpp_raise_exception != 0)
        {
            Logger.Verbose("\tMapping il2cpp_raise_exception to il2cpp::vm::Exception::Raise...");
            il2cpp_vm_exception_raise = FindFunctionThisIsAThunkOf(il2cpp_raise_exception, true);
            Logger.VerboseNewline($"Found at 0x{il2cpp_vm_exception_raise:X}");
        }

        if (il2cpp_vm_exception_raise != 0)
        {
            Logger.Verbose("\tMapping il2cpp::vm::Exception::Raise to il2cpp_codegen_raise_exception...");
            il2cpp_codegen_raise_exception = FindAllThunkFunctions(il2cpp_vm_exception_raise, 4, il2cpp_raise_exception).FirstOrDefault();
            Logger.VerboseNewline($"Found at 0x{il2cpp_codegen_raise_exception:X}");
        }

        if (il2cpp_codegen_initialize_runtime_metadata != 0)
        {
            Logger.Verbose("\tLooking for il2cpp_codegen_initialize_runtime_metadata_inline as a thunk of the metadata init...");
            il2cpp_codegen_initialize_runtime_metadata_inline = FindAllThunkFunctions(il2cpp_codegen_initialize_runtime_metadata).FirstOrDefault();
            Logger.VerboseNewline($"Found at 0x{il2cpp_codegen_initialize_runtime_metadata_inline:X}");
        }

        if (il2cpp_runtime_class_init_export != 0)
        {
            Logger.Verbose("\tMapping il2cpp_runtime_class_init to il2cpp:vm::Runtime::ClassInit...");
            il2cpp_runtime_class_init_actual = FindFunctionThisIsAThunkOf(il2cpp_runtime_class_init_export);
            Logger.VerboseNewline($"Found at 0x{il2cpp_runtime_class_init_actual:X}");
        }

        if (il2cpp_runtime_class_init_actual != 0)
        {
            Logger.Verbose("\tLooking for il2cpp_codegen_runtime_class_init as a thunk of Runtime::ClassInit...");

            var potentialThunks = FindAllThunkFunctions(il2cpp_runtime_class_init_actual, 16, il2cpp_runtime_class_init_export)
                .Select(ptr => (ptr, count: GetCallerCount(ptr)))
                .ToList();
            potentialThunks.SortByExtractedKey(pair => pair.count);
            potentialThunks.Reverse();

            // don't clobber a value an instruction-set-specific pass already found (wasm finds no thunks here)
            if (potentialThunks.FirstOrDefault().ptr is var thunk && thunk != 0)
                il2cpp_codegen_runtime_class_init = thunk;

            Logger.VerboseNewline($"Found at 0x{il2cpp_codegen_runtime_class_init:X}");
        }

        if (il2cpp_array_new_specific != 0)
        {
            Logger.Verbose("\tMapping il2cpp_array_new_specific to vm::Array::NewSpecific...");
            il2cpp_vm_array_new_specific = FindFunctionThisIsAThunkOf(il2cpp_array_new_specific);
            Logger.VerboseNewline($"Found at 0x{il2cpp_vm_array_new_specific:X}");
        }

        if (il2cpp_vm_array_new_specific != 0)
        {
            Logger.Verbose("\tLooking for SzArrayNew as a thunk function proxying Array::NewSpecific...");
            SzArrayNew = FindAllThunkFunctions(il2cpp_vm_array_new_specific, 4, il2cpp_array_new_specific).FirstOrDefault();
            Logger.VerboseNewline($"Found at 0x{SzArrayNew:X}");
        }
    }

    protected abstract ulong GetObjectIsInstFromSystemType();

    /// <summary>
    /// Locates Il2CppCodeGenWriteBarrier, the GC write barrier emitted after every reference store into a
    /// heap object. Returns 0 where it can't be found, including builds which have write barriers disabled.
    /// </summary>
    protected virtual ulong GetWriteBarrier() => 0;

    /// <summary>
    /// Given a function at addr, find a function which serves no purpose other than to call addr.
    /// </summary>
    /// <param name="addr">The address of the function to call.</param>
    /// <param name="maxBytesBack">The maximum number of bytes to go back from any branching instructions to find the actual start of the thunk function.</param>
    /// <param name="addressesToIgnore">A list of function addresses which this function must not return</param>
    /// <returns>The address of the first function in the file which thunks addr, starts within maxBytesBack bytes of the branch, and is not contained within addressesToIgnore, else 0 if none can be found.</returns>
    protected abstract IEnumerable<ulong> FindAllThunkFunctions(ulong addr, uint maxBytesBack = 0, params ulong[] addressesToIgnore);

    /// <summary>
    /// Given a function at thunkPtr, return the address of the function that said function exists only to call.
    /// That is, given a function which performs no meaningful operations other than to call x, return the address of x.
    /// </summary>
    /// <param name="thunkPtr">The address of the thunk function</param>
    /// <param name="prioritiseCall">True to prioritise "call" statements - conditional flow transfer - over "jump" statements - unconditional flow transfer. False for the inverse.</param>
    /// <returns>The address of the thunked function, if it can be found, else 0</returns>
    protected abstract ulong FindFunctionThisIsAThunkOf(ulong thunkPtr, bool prioritiseCall = false);

    protected abstract int GetCallerCount(ulong toWhere);

    protected virtual void Init(ApplicationAnalysisContext context)
    {
        _appContext = context;
    }

    private void InitializeResolvedAddresses()
    {
        resolvedAddressMap.Clear();
        resolvedAddressSet.Clear();

        AddResolved(il2cpp_codegen_initialize_method);
        AddResolved(il2cpp_codegen_initialize_runtime_metadata);
        AddResolved(il2cpp_codegen_initialize_runtime_metadata_inline);
        AddResolved(il2cpp_vm_metadatacache_initializemethodmetadata);
        AddResolved(il2cpp_runtime_class_init_export);
        AddResolved(il2cpp_runtime_class_init_actual);
        AddResolved(il2cpp_codegen_runtime_class_init);
        AddResolved(il2cpp_object_new);
        AddResolved(il2cpp_vm_object_new);
        AddResolved(il2cpp_codegen_object_new);
        AddResolved(il2cpp_array_new_specific);
        AddResolved(il2cpp_vm_array_new_specific);
        AddResolved(SzArrayNew);
        AddResolved(il2cpp_type_get_object);
        AddResolved(il2cpp_vm_reflection_get_type_object);
        AddResolved(il2cpp_resolve_icall);
        AddResolved(InternalCalls_Resolve);

        AddResolved(il2cpp_string_new);
        AddResolved(il2cpp_vm_string_new);
        AddResolved(il2cpp_string_new_wrapper);
        AddResolved(il2cpp_vm_string_newWrapper);
        AddResolved(il2cpp_codegen_string_new_wrapper);

        AddResolved(il2cpp_value_box);
        AddResolved(il2cpp_vm_object_box);

        AddResolved(il2cpp_object_unbox);
        AddResolved(il2cpp_vm_object_unbox);

        AddResolved(il2cpp_raise_exception);
        AddResolved(il2cpp_vm_exception_raise);
        AddResolved(il2cpp_codegen_raise_exception);

        AddResolved(il2cpp_vm_object_is_inst);

        AddResolved(il2cpp_codegen_write_barrier);

        AddResolved(AddrPInvokeLookup);

        AddResolved(il2cpp_codegen_marshal_string);
        AddResolved(il2cpp_codegen_marshal_free);
        AddResolved(il2cpp_codegen_marshal_delegate);
        AddResolved(il2cpp_codegen_type_append_assembly_name);
        AddResolved(il2cpp_codegen_md_array_new);

        void AddResolved(ulong address, [CallerArgumentExpression(nameof(address))] string name = "")
        {
            resolvedAddressSet.Add(address);
            resolvedAddressMap[name] = address;
        }
    }
}
