using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using AType = AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes;
using AField = AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes;
using AMethod = AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes;

namespace Cpp2IL.Core.Tests.Analysis;

[NonParallelizable]
public class ScalarFieldLoadTypeRefinementTests
{
    sealed class Fixture
    {
        public readonly ApplicationAnalysisContext App = TestGameLoader.LoadSimple2019Game();
        public readonly InjectedTypeAnalysisContext Holder;
        public readonly TypeAnalysisContext Produced, Narrow;
        public readonly InjectedFieldAnalysisContext Field;
        public readonly LocalVariable Owner, Loaded, Sum, Flag;
        public readonly Instruction Load, Add, Check, Call;
        public readonly InjectedMethodAnalysisContext Consume, Caller;

        public Fixture(string producer = "Int32", string narrow = "Byte", bool enumConsumer = true)
        {
            var t = App.SystemTypes; var assembly = t.SystemObjectType.DeclaringAssembly;
            Produced = assembly.GetTypeByFullName("System." + producer)!;
            var scalar = assembly.GetTypeByFullName("System." + narrow)!;
            Narrow = enumConsumer ? new InjectedTypeAnalysisContext(assembly, "Fixture", "SmallKind",
                assembly.GetTypeByFullName("System.Enum"), TypeAttributes.Public) { EnumUnderlyingType = scalar } : scalar;
            Holder = new(assembly, "Fixture", "Input", t.SystemObjectType, TypeAttributes.Public);
            Field = Holder.InjectFieldContext("SignedCode", Produced, FieldAttributes.Public);
            Owner = new("owner", new(null, "owner"), Holder) { ParameterIndex = 0 };
            Loaded = new("loaded", new(null, "loaded"));
            Sum = new("sum", new(null, "sum")); Flag = new("flag", new(null, "flag"), t.SystemBooleanType);
            var width = producer is "Int64" or "UInt64" ? 8 : producer == "Byte" ? 1 : 4;
            Load = new(0, OpCode.Move, Loaded, new FieldReference(Field, Owner, 0)) { NativeReadSize = width };
            Add = new(1, OpCode.Add, Sum, Loaded, new Immediate(1)) { NativeArithmeticSize = width };
            Check = new(2, OpCode.CheckEqual, Flag, Sum, new Immediate(0)) { NativeComparisonSize = width };
            Consume = new(Holder, "Consume", t.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, [Narrow]);
            Call = new(3, OpCode.CallVoid, Consume, Loaded);
            Caller = new(Holder, "Caller", t.SystemBooleanType, MethodAttributes.Public | MethodAttributes.Static, [Holder])
            {
                ControlFlowGraph = new([Load, Add, Check, Call, new(4, OpCode.Return, Flag)]),
                Locals = [Owner, Loaded, Sum, Flag], ParameterLocals = [Owner], AnalysisWarnings = []
            };
        }
    }

    [TestCase("Int32", "Byte", true)] [TestCase("Int32", "SByte", true)]
    [TestCase("Int32", "Int16", true)] [TestCase("Int32", "UInt16", true)]
    [TestCase("Int32", "Byte", false)] [TestCase("Int32", "Int16", false)]
    [TestCase("UInt32", "Byte", true)] [TestCase("Int64", "Byte", true)]
    [TestCase("UInt64", "UInt32", false)]
    public void ActualFixpointKeepsTheFullFieldValueDespiteANarrowByValueConsumer(string producer, string narrow, bool enumConsumer)
    {
        var f = new Fixture(producer, narrow, enumConsumer);
        LocalVariables.ResolveTypesAndFields(f.Caller);
        Assert.That(f.Loaded.Type, Is.SameAs(f.Produced));
        Assert.That(f.Consume.Parameters[0].ParameterType, Is.SameAs(f.Narrow));
        Assert.That(ScalarFieldLoadTypeRefinement.Run(f.Caller), Is.Zero);
    }

    static (InjectedTypeAnalysisContext Type, InjectedMethodAnalysisContext Constructor, LocalVariable Home) ConstructorConsumer(Fixture f, bool allocated)
    {
        var t = f.App.SystemTypes;
        var type = new InjectedTypeAnalysisContext(f.Holder.DeclaringAssembly, "Fixture", "Constructed",
            allocated ? t.SystemObjectType : t.SystemValueTypeType, TypeAttributes.Public);
        type.InjectFieldContext("Code", f.Narrow, FieldAttributes.Public);
        var constructor = type.InjectMethodContext(".ctor", t.SystemVoidType, MethodAttributes.Public, f.Narrow, t.SystemInt32Type);
        var home = new LocalVariable("constructed", new(null, "constructed"), type); f.Caller.Locals.Add(home);
        var code = f.Caller.ControlFlowGraph!.Instructions.ToList();
        var index = code.IndexOf(f.Call);
        if (allocated) code.Insert(index++, new(8, OpCode.Newobj, home, type));
        code[index] = new(9, OpCode.CallVoid, constructor, allocated ? home : new AddressOf(home), f.Loaded, new Immediate(2));
        f.Caller.ControlFlowGraph = new(code);
        return (type, constructor, home);
    }

    [TestCase("Int32", false)] [TestCase("Int64", false)]
    [TestCase("Int32", true)] [TestCase("Int64", true)]
    public void ConstructorArgumentsAreValuesEvenWhenTheirSeparateReceiverIsAddressed(string producer, bool allocated)
    {
        var f = new Fixture(producer); var consumer = ConstructorConsumer(f, allocated);
        LocalVariables.ResolveTypesAndFields(f.Caller);
        Assert.That(f.Loaded.Type, Is.SameAs(f.Produced));
        Assert.That(consumer.Constructor.Parameters[0].ParameterType, Is.SameAs(f.Narrow));
        Assert.That(consumer.Home.Type, Is.SameAs(consumer.Type));
    }

    [Test]
    public void RetaggingIsIdempotentAndDoesNotMutateInstructionsOperandsOrCfg()
    {
        var f = new Fixture(); f.Loaded.Type = f.Narrow;
        var graph = f.Caller.ControlFlowGraph!; var instructions = graph.Instructions.ToArray();
        var operands = instructions.Select(i => i.Operands.ToArray()).ToArray();
        var opcodes = instructions.Select(i => i.OpCode).ToArray();
        var blocks = graph.Blocks.ToArray(); var successors = blocks.Select(b => b.Successors.ToArray()).ToArray();
        Assert.That(ScalarFieldLoadTypeRefinement.Run(f.Caller), Is.EqualTo(1));
        Assert.That(ScalarFieldLoadTypeRefinement.Run(f.Caller), Is.Zero);
        Assert.That(graph.Instructions, Is.EqualTo(instructions)); Assert.That(graph.Blocks, Is.EqualTo(blocks));
        for (var i = 0; i < instructions.Length; i++)
        {
            Assert.That(instructions[i].OpCode, Is.EqualTo(opcodes[i]));
            Assert.That(instructions[i].Operands.ToArray(), Is.EqualTo(operands[i]));
        }
        for (var i = 0; i < blocks.Length; i++) Assert.That(blocks[i].Successors, Is.EqualTo(successors[i]));
    }

    [TestCase("address")] [TestCase("byref-call")] [TestCase("pointer-call")]
    [TestCase("instance-receiver")] [TestCase("implicit-boxing")] [TestCase("explicit-boxing")]
    [TestCase("multiple-definitions")] [TestCase("implicit-clobber")]
    [TestCase("parameter")] [TestCase("parameter-list")] [TestCase("this")]
    [TestCase("return-buffer")] [TestCase("method-info")]
    [TestCase("partial-load")] [TestCase("unknown-load-width")] [TestCase("wide-load")]
    [TestCase("floating-load")] [TestCase("register-copy")]
    [TestCase("unknown-use")] [TestCase("unknown-operand")] [TestCase("unresolved-call")]
    [TestCase("phi")] [TestCase("narrow-copy")] [TestCase("wide-copy")] [TestCase("indirect-store")]
    [TestCase("partial-field-store")]
    [TestCase("unknown-arithmetic")] [TestCase("wide-arithmetic")] [TestCase("wide-call")]
    public void AmbiguousAddressedOrNominalContractsFailClosed(string shape)
    {
        var f = new Fixture(); f.Loaded.Type = f.Narrow; var t = f.App.SystemTypes;
        var code = f.Caller.ControlFlowGraph!.Instructions.ToList();
        var other = new LocalVariable("other", new(null, "other"));
        Instruction Use(IOperand value) => new(8, OpCode.CallVoid, f.Consume, value);
        switch (shape)
        {
            case "address": code.Insert(4, Use(new AddressOf(f.Loaded))); break;
            case "byref-call" or "pointer-call" or "implicit-boxing" or "wide-call":
                TypeAnalysisContext parameter = shape == "byref-call" ? new ByRefTypeAnalysisContext(f.Narrow)
                    : shape == "pointer-call" ? new PointerTypeAnalysisContext(f.Narrow)
                    : shape == "wide-call" ? t.SystemInt64Type : t.SystemObjectType;
                var target = new InjectedMethodAnalysisContext(f.Holder, "Other", t.SystemVoidType,
                    MethodAttributes.Public | MethodAttributes.Static, [parameter]);
                code.Insert(4, new(8, OpCode.CallVoid, target, shape == "byref-call" ? new AddressOf(f.Loaded) : f.Loaded)); break;
            case "instance-receiver":
                var instance = new InjectedMethodAnalysisContext(f.Narrow, "Instance", t.SystemVoidType, MethodAttributes.Public, []);
                code.Insert(4, new(8, OpCode.CallVoid, instance, f.Loaded)); break;
            case "explicit-boxing": code.Insert(4, new(8, OpCode.Box, other, f.Narrow, f.Loaded)); break;
            case "multiple-definitions": code.Insert(4, new(8, OpCode.Move, f.Loaded, new Immediate(9))); break;
            case "implicit-clobber": code.Insert(4, new(8, OpCode.Nop) { ImplicitDefinition = f.Loaded.Register }); break;
            case "parameter": f.Loaded.ParameterIndex = 1; break;
            case "parameter-list": f.Caller.ParameterLocals.Add(f.Loaded); break;
            case "this": f.Loaded.IsThis = true; break;
            case "return-buffer": f.Loaded.IsReturnBuffer = true; break;
            case "method-info": f.Loaded.IsMethodInfo = true; break;
            case "partial-load": f.Load.NativeReadSize = 1; break;
            case "unknown-load-width": f.Load.NativeReadSize = 0; break;
            case "wide-load": f.Load.NativeReadSize = 8; break;
            case "floating-load": f.Load.NativeFloatingPointSize = 4; break;
            case "register-copy": f.Load.NativeRegisterCopySize = 4; break;
            case "unknown-use": code.Insert(4, new(8, OpCode.NotImplemented, f.Loaded)); break;
            case "unknown-operand": code.Insert(4, new(8, OpCode.Move, other, new HiddenOperand(f.Loaded))); break;
            case "unresolved-call": code.Insert(4, new(8, OpCode.CallVoid, new Immediate(123), f.Loaded)); break;
            case "phi": code.Insert(4, new(8, OpCode.Phi, other, f.Loaded, new Immediate(0))); break;
            case "narrow-copy": other.Type = f.Narrow; code.Insert(4, new(8, OpCode.Move, other, f.Loaded)); break;
            case "wide-copy": other.Type = t.SystemInt64Type; code.Insert(4, new(8, OpCode.Move, other, f.Loaded)); break;
            case "indirect-store": code.Insert(4, new(8, OpCode.Move, new MemoryOperand(other), f.Loaded)); break;
            case "partial-field-store": code.Insert(4, new(8, OpCode.Move, new FieldReference(f.Field, f.Owner, 0), f.Loaded) { NativeWriteSize = 1 }); break;
            case "unknown-arithmetic": f.Add.SetOperand(2, other); break;
            case "wide-arithmetic": f.Add.NativeArithmeticSize = 8; break;
        }
        f.Caller.ControlFlowGraph = new(code);
        Assert.That(ScalarFieldLoadTypeRefinement.Run(f.Caller), Is.Zero);
        Assert.That(f.Loaded.Type, Is.SameAs(f.Narrow));
    }

    sealed record HiddenOperand(LocalVariable Value) : IOperand;

    [Test]
    public void AControlFlowBlockLabelIsNotAnUnknownValueExpression()
    {
        var f = new Fixture(); f.Loaded.Type = f.Narrow;
        var entry = new Block { ID = 0 };
        var body = new Block { ID = 1, Instructions = [f.Add, f.Check, f.Call, new(11, OpCode.Return, f.Flag)] };
        var exit = new Block { ID = 2 };
        var jump = new Instruction(10, OpCode.Jump, body);
        entry.Instructions = [f.Load, jump];
        entry.Successors = [body]; body.Predecessors = [entry]; body.Successors = [exit]; exit.Predecessors = [body];
        var graph = f.Caller.ControlFlowGraph!;
        graph.EntryBlock = entry; graph.ExitBlock = exit; graph.Blocks = [entry, body, exit];
        Assert.That(ScalarFieldLoadTypeRefinement.Run(f.Caller), Is.EqualTo(1));
        Assert.That(f.Loaded.Type, Is.SameAs(f.Produced));
        Assert.That(jump.Operands[0], Is.SameAs(body));
        Assert.That(ScalarFieldLoadTypeRefinement.Run(f.Caller), Is.Zero);
    }

    [TestCase("Byte")] [TestCase("Single")]
    public void AProducerWithoutAProvenWiderIntegralValueIsNotRetagged(string producer)
    {
        var f = new Fixture(producer); f.Loaded.Type = f.Narrow;
        Assert.That(ScalarFieldLoadTypeRefinement.Run(f.Caller), Is.Zero);
        Assert.That(f.Loaded.Type, Is.SameAs(f.Narrow));
    }

    [Test]
    public void ExplicitConversionKeepsItsSeparateNarrowHome()
    {
        var f = new Fixture(); var converted = new LocalVariable("converted", new(null, "converted"));
        var conversion = new Instruction(7, OpCode.NumericConvert, converted, f.Narrow, f.Produced, f.Loaded);
        var code = f.Caller.ControlFlowGraph!.Instructions.ToList(); code.Insert(3, conversion); f.Call.SetOperand(1, converted);
        f.Caller.Locals.Add(converted); f.Caller.ControlFlowGraph = new(code);
        LocalVariables.ResolveTypesAndFields(f.Caller);
        Assert.That(f.Loaded.Type, Is.SameAs(f.Produced)); Assert.That(converted.Type, Is.SameAs(f.Narrow));
        Assert.That(conversion.OpCode, Is.EqualTo(OpCode.NumericConvert));
        Assert.That(ScalarFieldLoadTypeRefinement.Run(f.Caller), Is.Zero);
    }

    [Test]
    public void AFieldResolvedAfterTheUseHintStillCorrectsTheStorage()
    {
        var f = new Fixture(); var field = f.Load.Operands[1];
        f.Load.SetOperand(1, new MemoryOperand(f.Owner));
        typeof(LocalVariables).GetMethod("PropagateFromCallParameters", BindingFlags.NonPublic | BindingFlags.Static)!
            .Invoke(null, [f.Caller]);
        Assert.That(f.Loaded.Type, Is.SameAs(f.Narrow));
        f.Load.SetOperand(1, field); // a later metadata pass supplies this authoritative producer
        LocalVariables.ResolveTypesAndFields(f.Caller);
        Assert.That(f.Loaded.Type, Is.SameAs(f.Produced));
    }

    [Test]
    public void AnExplicitMaskKeepsTheSeparateNarrowResultAndOriginalOperation()
    {
        var f = new Fixture(); var masked = new LocalVariable("masked", new(null, "masked"));
        var mask = new Instruction(7, OpCode.And, masked, f.Loaded, new Immediate(255)) { NativeLogicalSize = 4 };
        var code = f.Caller.ControlFlowGraph!.Instructions.ToList(); code.Insert(3, mask); f.Call.SetOperand(1, masked);
        f.Caller.Locals.Add(masked); f.Caller.ControlFlowGraph = new(code);
        LocalVariables.ResolveTypesAndFields(f.Caller);
        Assert.That(f.Loaded.Type, Is.SameAs(f.Produced)); Assert.That(masked.Type, Is.SameAs(f.Narrow));
        Assert.That(mask.OpCode, Is.EqualTo(OpCode.And)); Assert.That(((Immediate)mask.Operands[2]).Value, Is.EqualTo(255));
    }

    [Test]
    public void AWordSourceViewDoesNotForceTheRawFieldIntoTheConsumerEnum()
    {
        var f = new Fixture(); var t = f.App.SystemTypes;
        var view = new LocalVariable("wordView", new(null, "wordView"));
        var conversion = new Instruction(7, OpCode.NumericConvert, view, t.SystemUInt32Type, t.SystemUInt64Type, f.Loaded)
            { NativeIntegerSourceView = true };
        var code = f.Caller.ControlFlowGraph!.Instructions.ToList(); code.Insert(1, conversion); f.Add.SetOperand(1, view);
        f.Caller.Locals.Add(view); f.Caller.ControlFlowGraph = new(code);
        LocalVariables.ResolveTypesAndFields(f.Caller);
        Assert.That(f.Loaded.Type, Is.SameAs(f.Produced)); Assert.That(view.Type, Is.SameAs(t.SystemUInt32Type));
        Assert.That(conversion.NativeIntegerSourceView, Is.True);
    }

    [Test]
    public void ADefinitionOnOnlyOneIncomingEdgeCannotRetagAJoinedUse()
    {
        var f = new Fixture(); f.Loaded.Type = f.Narrow;
        var entry = new Block { ID = 0 }; var left = new Block { ID = 1, Instructions = [f.Load] };
        var right = new Block { ID = 2 }; var join = new Block { ID = 3, Instructions = [f.Add, f.Check, f.Call] };
        var exit = new Block { ID = 4 };
        entry.Successors = [left, right]; left.Predecessors = [entry]; right.Predecessors = [entry];
        left.Successors = [join]; right.Successors = [join]; join.Predecessors = [left, right];
        join.Successors = [exit]; exit.Predecessors = [join];
        var graph = f.Caller.ControlFlowGraph!; graph.EntryBlock = entry; graph.ExitBlock = exit;
        graph.Blocks = [entry, left, right, join, exit];
        Assert.That(ScalarFieldLoadTypeRefinement.Run(f.Caller), Is.Zero);
    }

    [TestCase("Int32", "static")] [TestCase("Int64", "static")]
    [TestCase("Int32", "value-constructor")] [TestCase("Int64", "value-constructor")]
    [TestCase("Int32", "newobj")] [TestCase("Int64", "newobj")]
    public void GeneratedAndJittedIlKeepsTheSentinelWhileOnlyTheFormalEnumArgumentNarrows(string producer, string consumerKind)
    {
        var f = new Fixture(producer);
        var constructed = consumerKind == "static" ? default : ConstructorConsumer(f, consumerKind == "newobj");
        LocalVariables.ResolveTypesAndFields(f.Caller);
        var assembly = new AssemblyDefinition("ScalarStorage" + Guid.NewGuid().ToString("N"), new Version(1, 0));
        var module = new ModuleDefinition("ScalarStorage.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var holder = new TypeDefinition("Fixture", "Input", AType.Public, module.CorLibTypeFactory.Object.Type);
        var kind = new TypeDefinition("Fixture", "SmallKind", AType.Public | AType.Sealed,
            new TypeReference(module, module.CorLibTypeFactory.CorLibScope, "System", "Enum"));
        kind.Fields.Add(new("value__", AField.Public | AField.SpecialName | (AField)FieldAttributes.RTSpecialName, new FieldSignature(module.CorLibTypeFactory.Byte)));
        module.TopLevelTypes.Add(holder); module.TopLevelTypes.Add(kind);
        f.Holder.PutExtraData("AsmResolverType", holder); f.Narrow.PutExtraData("AsmResolverType", kind);
        var runtime = ModuleDefinition.FromFile(typeof(int).Assembly.Location);
        foreach (var name in new[] { "Int32", "UInt32", "Int64", "UInt64", "Boolean", "Void", "Byte" })
            f.App.SystemTypes.SystemObjectType.DeclaringAssembly.GetTypeByFullName("System." + name)!
                .PutExtraData("AsmResolverType", runtime.GetAllTypes().Single(t => t.FullName == "System." + name));
        var wide = producer == "Int64";
        var field = new FieldDefinition("SignedCode", AField.Public,
            new FieldSignature(wide ? module.CorLibTypeFactory.Int64 : module.CorLibTypeFactory.Int32));
        var last = new FieldDefinition("Last", AField.Public | AField.Static, new FieldSignature(module.CorLibTypeFactory.Int32));
        holder.Fields.Add(field); holder.Fields.Add(last); f.Field.PutExtraData("AsmResolverField", field);
        if (consumerKind == "static")
        {
            var consume = new MethodDefinition("Consume", AMethod.Public | AMethod.Static,
                MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [kind.ToTypeSignature(true)]));
            holder.Methods.Add(consume); consume.CilMethodBody = new CilMethodBody();
            consume.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); consume.CilMethodBody.Instructions.Add(CilOpCodes.Stsfld, last);
            consume.CilMethodBody.Instructions.Add(CilOpCodes.Ret); f.Consume.PutExtraData("AsmResolverMethod", consume);
        }
        else
        {
            var allocated = consumerKind == "newobj";
            var value = new TypeDefinition("Fixture", "Constructed", AType.Public | AType.Sealed,
                allocated ? module.CorLibTypeFactory.Object.Type
                    : new TypeReference(module, module.CorLibTypeFactory.CorLibScope, "System", "ValueType"));
            module.TopLevelTypes.Add(value); constructed.Type.PutExtraData("AsmResolverType", value);
            var code = new FieldDefinition("Code", AField.Public, new FieldSignature(kind.ToTypeSignature(true))); value.Fields.Add(code);
            var constructor = new MethodDefinition(".ctor", AMethod.Public | AMethod.SpecialName | (AMethod)MethodAttributes.RTSpecialName,
                MethodSignature.CreateInstance(module.CorLibTypeFactory.Void, [kind.ToTypeSignature(true), module.CorLibTypeFactory.Int32]));
            value.Methods.Add(constructor); constructor.CilMethodBody = new CilMethodBody(); var il = constructor.CilMethodBody.Instructions;
            if (allocated)
            {
                il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Call, module.DefaultImporter.ImportMethod(typeof(object).GetConstructor(Type.EmptyTypes)!));
            }
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Stfld, code);
            il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Stsfld, last); il.Add(CilOpCodes.Ret);
            constructed.Constructor.PutExtraData("AsmResolverMethod", constructor);
        }
        var run = new MethodDefinition("Run", AMethod.Public | AMethod.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Boolean, [holder.ToTypeSignature(false)]));
        holder.Methods.Add(run); IlGenerator.GenerateIl(f.Caller, run);
        using var stream = new MemoryStream(); module.Write(stream);
        var generated = Assembly.Load(stream.ToArray()).GetType("Fixture.Input")!; var method = generated.GetMethod("Run")!;
        RuntimeHelpers.PrepareMethod(method.MethodHandle);
        var input = RuntimeHelpers.GetUninitializedObject(generated);
        var values = new List<long> { -1, -257, 0, 255, 256, 257, int.MinValue, int.MaxValue };
        if (wide) values.AddRange([long.MinValue, long.MaxValue, 1L << 32]);
        foreach (var value in values)
        {
            generated.GetField("SignedCode")!.SetValue(input, wide ? (object)value : (int)value);
            Assert.That(method.Invoke(null, [input]), Is.EqualTo(value == -1), "full-word sentinel: " + value);
            Assert.That(generated.GetField("Last")!.GetValue(null), Is.EqualTo(unchecked((byte)value)), "callee byte boundary");
        }
        Assert.That(run.CilMethodBody!.LocalVariables[f.Caller.Locals.IndexOf(f.Loaded)].VariableType.FullName, Is.EqualTo("System." + producer));
        Assert.That(f.Consume.Parameters[0].ParameterType, Is.SameAs(f.Narrow));
    }
}
