import Noctium.Frontend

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

open Noctium in
private def storedColor (contract : Contract) (flag : _root_.Bool) (small : Nat) :
    Option (List Nat) := do
  let form ← contract.entrypoints.head?
  let effect ← form.effects.getLast?
  let .writeCell _ (.bytes 32) color := effect | none
  -- The hash input is a prefix, the domain and the address. This stand-in returns the domain.
  let context : EvalContext := {
    modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "not used"
    persistentHash32 := fun bytes => .ok ((bytes.drop 32).take 32)}
  (color.eval context [("flag", .bool flag), ("small", .uint 255 small), ("amount", .uint 0 0),
    ("noctium_mint_self_0", .bytes 32 (List.replicate 32 5))]).toOption

private def expectedColor (first : Nat) : Option (List Nat) := some (first :: List.replicate 31 0)

#guard [MintDomainHidesCondition, MintDomainOutputHidesCondition].all fun contract =>
  storedColor contract .true 4 == expectedColor 3 && storedColor contract .true 0 == none &&
    storedColor contract .false 4 == expectedColor 0 &&
    storedColor contract .false 0 == expectedColor 0
