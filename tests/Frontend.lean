import Noctium.Frontend
open scoped Noctium

noctium_circuit arithmeticRelation where
  public expected : Native
  private secret : Native
  let square : Native := mul(secret, secret)
  assert eq(square, expected), "square does not match expected"
  output result : Native := expected
end

noctium_contract ArithmeticContract where
  cell value : Native
  map seen : Native => Bool
  entry apply uses arithmeticRelation where
    read value as old
    assert eq(old, expected), "old does not match expected"
    assert missing(seen[result]), "seen already contains this key"
    insert seen[result] := true
  end
end

#guard arithmeticRelation.inputs.length == 2
#guard ArithmeticContract.entrypoints.length == 1

/-- error: unknown Noctium value 'missing' -/
#guard_msgs in
noctium_circuit unknownValue where
  output result : Native := missing
end

/-- error: Noctium expression type mismatch. Expected Native, found Bool.
help: Supply a Native expression here. -/
#guard_msgs in
noctium_circuit wrongType where
  public flag : Bool
  output result : Native := flag
end

/-- error: duplicate Noctium value 'same' -/
#guard_msgs in
noctium_circuit duplicateInput where
  public same : Native
  private same : Native
end

noctium_contract PrivateRelease where
  cell value : Native
  entry leak uses arithmeticRelation where
    write value := disclose(secret)
  end
end

/-- error: missing requires a declared state map, found 'value'. -/
#guard_msgs in
noctium_contract WrongStateKind where
  cell value : Native
  entry leak uses arithmeticRelation where
    assert missing(value[expected]), "value already contains this key"
  end
end

#guard arithmeticRelation.inputs.map (·.visibility) == [Noctium.Visibility.public, Noctium.Visibility.private]
#guard arithmeticRelation.span.line == 4

/-- error: duplicate Noctium output 'value' -/
#guard_msgs in
noctium_circuit shadowInput where
  public value : Native
  output value : Native := value
end

/-- error: Noctium expression type mismatch. Expected Bool, found Native.
help: Use a Bool condition, for example eq(value, 0) for a number. -/
#guard_msgs in
noctium_circuit wrongSelectCondition where
  public value : Native
  output result : Native := select(value, 1, 2)
end

namespace Qualified
noctium_circuit relation where
  public x : Native
  output result : Native := x
end
noctium_contract contractValue where
  entry invoke uses relation where
  end
end
#guard relation.name == "Qualified.relation"
#guard contractValue.name == "Qualified.contractValue"
end Qualified

noctium_circuit commandInputs where
  public target : Bytes32
  public selector : Bytes32
  public binding : Native
  public quantity : UInt 64
  public balance : UInt 128
  public flag : Bool
end

noctium_contract CommandOrder where
  sealed cell fixedValue : Native
  cell mutableValue : Native
  constructor() where
    initialize fixedValue := 7
  end
  entry issue uses commandInputs where
    claimContractCall(target, selector, binding)
    mintShielded(target, quantity)
    mintUnshielded(selector, quantity)
    receiveUnshielded(target, balance)
    incUnshieldedInputs(selector, balance, flag)
    incUnshieldedOutputs(target, balance, flag)
    claimShielded(nullifier, target)
    claimShielded(receive, selector)
    claimShielded(spend, target)
  end
end

#guard CommandOrder.state.map (·.«sealed») == [Bool.true, Bool.false]

private def expectedCommands : List Noctium.Effect := [
  .claimContractCall (.ref "target") (.ref "selector") (.ref "binding"),
  .mintShielded (.ref "target") (.ref "quantity"),
  .mintUnshielded (.ref "selector") (.ref "quantity"),
  .incUnshieldedInputs (.ref "target") (.ref "balance") (.bool Bool.true),
  .incUnshieldedInputs (.ref "selector") (.ref "balance") (.ref "flag"),
  .incUnshieldedOutputs (.ref "target") (.ref "balance") (.ref "flag"),
  .claimShielded .nullifier (.ref "target"),
  .claimShielded .receive (.ref "selector"),
  .claimShielded .spend (.ref "target")]

#guard reprStr (CommandOrder.entrypoints.flatMap (·.effects)) == reprStr expectedCommands

/-- error: State 'marker' is already declared.
help: Give each state declaration a unique name and update its uses. -/
#guard_msgs in
noctium_contract RepeatedState where
  cell marker : Native
  cell marker : Bool
end

/-- error: Entry 'issue' is already declared.
help: Give each entry a unique name and update its callers. -/
#guard_msgs in
noctium_contract RepeatedEntrypoint where
  entry issue uses commandInputs where
  end
  entry issue uses commandInputs where
  end
end

/-- error: The constructor sets 'marker' twice.
help: Combine both initial values in one 'initialize marker' statement. -/
#guard_msgs in
noctium_contract RepeatedInitializer where
  cell marker : Native
  constructor() where
    initialize marker := 1
    initialize marker := 2
  end
end

/-- error: Noctium expression type mismatch; use an explicit narrowing cast. Expected UInt 8, found UInt 16.
help: Widen the destination or check the range with cast(UInt 8, value). -/
#guard_msgs in
noctium_circuit implicitNarrowing where
  public wide : UInt 16
  output narrow : UInt 8 := wide
end

/-- error: readable witness type narrowing needs an explicit cast -/
#guard_msgs in
noctium_witness_circuit readableImplicitNarrowing where
  public wide : UInt 16
  output narrow : UInt 8 := wide
end

noctium_circuit emptyCall where
end

noctium_contract QueryTarget where
  entry ping uses emptyCall arguments [] where
  end
end

noctium_contract QueryCaller where
  entry invoke uses commandInputs where
    claimContractCall(target, callCommitment(QueryTarget, "ping", binding, [], []))
  end
end

#guard match (QueryCaller.entrypoints.flatMap (·.effects) : List Noctium.Effect) with
  | [.claimContractCall (.ref "target") (.bytes32Literal digest) _] =>
    digest == Noctium.EntryPointHash.hash "ping"
  | _ => Bool.false

/-- error: byte string length exceeds the maximum of 16777216 -/
#guard_msgs in
noctium_witness_circuit readableOversizedInput where
  public payload : Bytes 16777217
end

/-- error: readable witness expression type mismatch -/
#guard_msgs in
noctium_witness_circuit readableWrongType where
  public flag : Bool
  output result : Native := flag
end

/-- error: packBytes element requires an unsigned type within UInt8 -/
#guard_msgs in
noctium_witness_circuit readableBooleanByte where
  public flag : Bool
  output result : Bytes 1 := packBytes(flag)
end

/-- error: mixed Field and UInt conditional arms require an explicit Field cast -/
#guard_msgs in
noctium_witness_circuit readableMixedConditional where
  public fieldValue : Native
  public amount : UInt 8
  output selected : Native := if true then amount else fieldValue
end

/-- error: byte string length exceeds the maximum of 16777216 -/
#guard_msgs in
noctium_witness_circuit readableOversizedLiteral where
  let huge := bytes(16777217, "")
  output result : Bool := true
end

/-- error: byte literal exceeds the materialization budget -/
#guard_msgs in
noctium_witness_circuit readablePaddingBudget where
  output huge : Bytes 16777216 := bytes(16777216, "x")
end

/-- error: transientHashValue requires Native, Bool or UInt -/
#guard_msgs in
noctium_witness_circuit readableHashBytes where
  public raw : Bytes 1
  output digest : Native := transientHashValue(raw)
end

/-- error: toBytes requires Native or UInt -/
#guard_msgs in
noctium_witness_circuit readableBoolEncoding where
  public flag : Bool
  output encoded : Bytes 1 := toBytes(flag, 1)
end

/-- error: duplicate readable witness value 'flag' -/
#guard_msgs in
noctium_witness_circuit repeatedReadableInput where
  public flag : Bool
  private flag : Bool
  output result : Bool := true
end

/-- error: positional pattern requires 2 positions -/
#guard_msgs in
noctium_witness_circuit shortBytePattern where
  public raw : Bytes 2 as [first]
  output result : Bool := true
end

/-- error: positional pattern requires a tuple, vector or fixed bytes -/
#guard_msgs in
noctium_witness_circuit scalarPattern where
  public raw : Native as [first]
  output result : Bool := true
end

/-- error: ed25519Verify message exceeds 1024 bytes -/
#guard_msgs in
noctium_witness_circuit readableOversizedMessage where
  private message : Bytes 1025
  private r : Curve25519Point
  private s : Curve25519Scalar
  private key : Curve25519Point
  output valid : Bool := disclose(ed25519Verify(message, r, s, key))
end

/-- error: serialize requires a byte length from 34 through 1024 -/
#guard_msgs in
noctium_circuit missingVersionByte where
  public raw : Bytes32
  output result : Bytes 33 := serialize(raw, 33)
end

/-- error: toBytes requires Native or UInt -/
#guard_msgs in
noctium_witness_circuit readableTupleEncoding where
  public value : UInt 8
  output encoded : Bytes 1 := toBytes(tuple(value), 1)
end

/-- error: byte string length exceeds the maximum of 16777216 -/
#guard_msgs in
noctium_circuit oversizedByteLiteral where
  output result : Bytes 1 := bytes(16777217, "")
end
