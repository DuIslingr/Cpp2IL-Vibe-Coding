using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class IntegerFieldBitJoinTests
{
    private static (MethodAnalysisContext Method, LocalVariable Bits, Instruction First, Instruction Second,
        Instruction Product, Instruction IntegerRead) Fixture(string shape)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        BitCastValueRecovery.InjectPlayerCorlibMembers(app);
        var t = app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(t.SystemObjectType.DeclaringAssembly, "Test", "RawFieldJoin",
            t.SystemObjectType, TypeAttributes.Public);
        var a = owner.InjectFieldContext("A", t.SystemInt32Type, FieldAttributes.Public); a.Offset = 16;
        var b = owner.InjectFieldContext("B", t.SystemInt32Type, FieldAttributes.Public); b.Offset = 20;
        var method = owner.InjectMethodContext("Read", t.SystemSingleType, MethodAttributes.Public | MethodAttributes.Static);
        var receiver = new LocalVariable("receiver", new(null, "receiver"), owner);
        var condition = new LocalVariable("condition", new(null, "condition"), t.SystemBooleanType);
        var bits = new LocalVariable("bits", new(null, "bits"), t.SystemInt32Type);
        var product = new LocalVariable("product", new(null, "product"), t.SystemSingleType);
        var integer = new LocalVariable("integer", new(null, "integer"), t.SystemInt32Type);
        method.ParameterLocals = [receiver, condition];
        method.Locals.AddRange([receiver, condition, bits, product, integer]);
        var first = new Instruction(1, OpCode.Move, bits, new FieldReference(a, receiver, a.Offset)) { NativeReadSize = 4 };
        var second = new Instruction(3, OpCode.Move, bits, new FieldReference(b, receiver, b.Offset)) { NativeReadSize = 4 };
        var multiply = new Instruction(6, OpCode.Multiply, product, new FloatLiteral(28f), bits) { NativeFloatingPointSize = 4 };
        var integerRead = new Instruction(7, OpCode.Add, integer, bits, new Immediate(1));
        var branch = new Instruction(0, OpCode.ConditionalJump, second, condition);
        var jump = new Instruction(2, OpCode.Jump, multiply);
        var instructions = new List<Instruction> { branch, first, jump, second };
        if (shape == "constant") second.SetOperand(1, new Immediate(8));
        if (shape == "numeric")
        {
            second.OpCode = OpCode.NumericConvert;
            second.SetOperands(bits, t.SystemInt32Type, t.SystemSingleType, new FloatLiteral(8f));
        }
        if (shape == "wide") second.NativeReadSize = 8;
        if (shape == "integer-view") second.NativeIntegerSourceView = true;
        if (shape == "parameter") { bits.ParameterIndex = 2; method.ParameterLocals.Add(bits); }
        if (shape == "addressed") instructions.Add(new(4, OpCode.CallVoid, new StringLiteral("MayWrite"), new AddressOf(bits)));
        if (shape == "integer-only")
        {
            multiply.SetOperands(integer, new Immediate(28), bits);
            multiply.NativeFloatingPointSize = 0;
        }
        instructions.Add(multiply); instructions.Add(integerRead); instructions.Add(new(8, OpCode.Return, product));
        method.ControlFlowGraph = new(instructions);
        return (method, bits, first, second, multiply, integerRead);
    }

    [Test]
    public void RawFieldDefinitionsOnBothBranchesAreReinterpretedAtTheFloatConsumerOnly()
    {
        var f = Fixture("valid");
        Assert.That(BitCastValueRecovery.IntegerFieldBitsToFloat(f.Method), Is.EqualTo(1));
        var call = f.Method.ControlFlowGraph!.Instructions.Single(i => i.OpCode == OpCode.Call);
        Assert.That(((MethodAnalysisContext)call.Operands[0]).Name, Is.EqualTo("Int32BitsToSingle"));
        Assert.That(f.Product.Operands[2], Is.SameAs(call.Operands[1]));
        Assert.That(f.IntegerRead.Operands[1], Is.SameAs(f.Bits));
        Assert.That(f.Bits.Type!.FullName, Is.EqualTo("System.Int32"));
        Assert.That(f.First.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(f.Second.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(BitCastValueRecovery.IntegerFieldBitsToFloat(f.Method), Is.Zero);
    }

    [TestCase(8f)]
    [TestCase(2f)]
    [TestCase(-0.25f)]
    public void RecoveredCallUsesTheBitsRatherThanTheNumericIntegerValue(float value)
    {
        var f = Fixture("valid");
        Assert.That(BitCastValueRecovery.IntegerFieldBitsToFloat(f.Method), Is.EqualTo(1));
        var call = f.Method.ControlFlowGraph!.Instructions.Single(i => i.OpCode == OpCode.Call);
        var runtime = typeof(BitConverter).GetMethod(((MethodAnalysisContext)call.Operands[0]).Name,
            BindingFlags.Public | BindingFlags.Static, [typeof(int)])!;
        var restored = (float)runtime.Invoke(null, [BitConverter.SingleToInt32Bits(value)])!;
        Assert.That(28f * restored / 30f, Is.EqualTo(28f * value / 30f));
    }

    [TestCase("constant")]
    [TestCase("numeric")]
    [TestCase("wide")]
    [TestCase("integer-view")]
    [TestCase("parameter")]
    [TestCase("addressed")]
    [TestCase("integer-only")]
    public void MixedOrWritableDefinitionsAndIntegerConsumersAreNotReinterpreted(string shape)
    {
        var f = Fixture(shape);
        var original = f.Product.Operands.ToArray();
        Assert.That(BitCastValueRecovery.IntegerFieldBitsToFloat(f.Method), Is.Zero);
        Assert.That(f.Product.Operands, Is.EqualTo(original));
        Assert.That(f.Method.ControlFlowGraph!.Instructions.Any(i => i.OpCode == OpCode.Call), Is.False);
    }
}
