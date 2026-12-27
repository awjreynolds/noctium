import Noctium.Frontend
import Noctium.EntryPointHash

open scoped Noctium

noctium_circuit unshieldedMintRecipientInputs where
  public domain : Bytes32
  public amount : UInt 64
  public isContract : Bool
  public recipient : Bytes32
  public enabled : Bool
end

noctium_circuit unshieldedMintReceiveInputs where
  public color : Bytes32
  public amount : UInt 128
  public enabled : Bool
end

noctium_contract NativeUnshieldedMintRecipient where
  entry mint uses unshieldedMintRecipientInputs where
    when enabled mintUnshieldedTo(domain, amount, isContract, recipient) as mintedColor
    return color : Bytes32 := disclose(mintedColor)
  end
  entry acceptMint uses unshieldedMintReceiveInputs where
    when enabled receiveUnshielded(color, amount)
  end
end

noctium_circuit privateMintAmount where
  public domain : Bytes32
  private amount : UInt 64
  public recipient : Bytes32
end

/-- undisclosed private parameter 'amount' -/
#guard_msgs (substring := true) in
noctium_contract UndisclosedUnshieldedMint where
  entry mint uses privateMintAmount where
    mintUnshieldedTo(domain, amount, false, recipient) as mintedColor
  end
end

noctium_circuit mintConditionInputs where
  public flag : Bool
  public small : UInt 8
  public amount : UInt 64
  public recipient : Bytes32
end

/-! The stored color repeats the domain under the condition. A name that the domain binds must not
change the condition or the domain. -/

noctium_contract MintDomainHidesCondition where
  cell color : Bytes32
  entry mint uses mintConditionInputs where
    when flag mintUnshieldedTo(let flag := false in toBytes(sub(small, 1), 32), amount, false,
      recipient) as minted
    write color := minted
  end
end

noctium_witness_circuit mintDomainOutput where
  public flag : Bool
  public small : UInt 8
  public amount : UInt 64
  public recipient : Bytes32
  output domain : Bytes32 := let flag := false in toBytes(sub(small, 1), 32)
  output minted : UInt 64 := amount
end

noctium_contract MintDomainOutputHidesCondition where
  cell color : Bytes32
  entry mint uses mintDomainOutput where
    when flag mintUnshieldedTo(domain, minted, false, recipient) as result
    write color := result
  end
end

noctium_witness_circuit guardedMintDomainOutput where
  public flag : Bool
  public small : UInt 8
  public amount : UInt 64
  public recipient : Bytes32
  output domain : Bytes32 := if flag then
    let flag := false in toBytes(sub(small, 1), 32) else bytes32("")
  output minted : UInt 64 := amount
end

noctium_contract GuardedMintDomainOutputHidesCondition where
  cell color : Bytes32
  entry mint uses guardedMintDomainOutput where
    when flag mintUnshieldedTo(domain, minted, false, recipient) as result
    write color := result
  end
end

open Noctium

private def digest (bytes : List Nat) : List Nat :=
  (EntryPointHash.sha256Bytes ⟨(bytes.map UInt8.ofNat).toArray⟩).map UInt8.toNat

private def storedColor (contract : Contract) (flag : _root_.Bool) (small : Nat) :
    Except String (List Nat) := do
  let some form := contract.entrypoints.head? | throw "missing mint"
  let context : EvalContext := {
    modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "not used"
    ownContractAddress := some (List.replicate 32 5)
    persistentHash32 := fun bytes => .ok (digest bytes)}
  let inputs : EvalEnv := [("flag", .bool flag), ("small", .uint 255 small),
    ("amount", .uint (2 ^ 64 - 1) 1), ("recipient", .bytes 32 (List.replicate 32 7))]
  let (_, state) ← form.run context inputs {cells := [("color", .bytes 32 (List.replicate 32 9))]}
  let some (.bytes 32 color) := state.cells.lookup "color" | throw "missing stored color"
  let domain := (small - 1) :: List.replicate 31 0
  unless state.unshieldedMints == (if flag then [(domain, 1)] else []) do throw "wrong mint"
  return color

private def activeColor := digest ("midnight:derive_token".toList.map Char.toNat ++
  List.replicate 11 0 ++ [3] ++ List.replicate 31 0 ++ List.replicate 32 5)

private def underflow : Except String (List Nat) → _root_.Bool
  | .error message => message == "unsigned subtraction underflow"
  | .ok _ => Bool.false

#guard [MintDomainHidesCondition, MintDomainOutputHidesCondition, GuardedMintDomainOutputHidesCondition].all fun contract =>
  (storedColor contract .true 4).toOption == some activeColor &&
    underflow (storedColor contract .true 0) &&
    (storedColor contract .false 4).toOption == some (List.replicate 32 0)

#guard (storedColor MintDomainHidesCondition .false 0).toOption == some (List.replicate 32 0)
#guard underflow (storedColor MintDomainOutputHidesCondition .false 0)
#guard (storedColor GuardedMintDomainOutputHidesCondition .false 0).toOption ==
  some (List.replicate 32 0)
