import Noctium.Backend.Impact
import Noctium.Disclosure
import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit typedBookedCoinOwners where
  public owner : Native
  public listOwner : Bool
end

noctium_circuit typedBookedCoinInputs where
  public owner : Native
  public listOwner : Bool
  public key : Native
  public byteKey : Bytes32
  public nonce : Bytes32
  public color : Bytes32
  public amount : UInt 128
  public isContract : Bool
  public recipient : Bytes32
end

noctium_circuit opaqueBookedCoinInputs where
  public binaryKey : OpaqueBytes
  public textKey : OpaqueString
  public nonce : Bytes32
  public color : Bytes32
  public amount : UInt 128
  public isContract : Bool
  public recipient : Bytes32
end

noctium_contract TypedBookedCoinKeys where
  tree fieldCoins : Native => struct Coin {
    nonce : Bytes32
    color : Bytes32
    value : UInt 128
    mtIndex : UInt 64
  }
  tree byteCoins : Bytes32 => struct Coin {
    nonce : Bytes32
    color : Bytes32
    value : UInt 128
    mtIndex : UInt 64
  }
  tree nestedCoins : Native => Native => struct Coin {
    nonce : Bytes32
    color : Bytes32
    value : UInt 128
    mtIndex : UInt 64
  }
  tree coinSets : Native => Set struct Coin {
    nonce : Bytes32
    color : Bytes32
    value : UInt 128
    mtIndex : UInt 64
  }
  tree coinLists : Bool => List struct Coin {
    nonce : Bytes32
    color : Bytes32
    value : UInt 128
    mtIndex : UInt 64
  }

  tree recordCoins : struct BookingKey {
    group : Native
    active : Bool
    tag : Bytes 2
  } => struct Coin {
    nonce : Bytes32
    color : Bytes32
    value : UInt 128
    mtIndex : UInt 64
  }
  tree opaqueCoins : OpaqueBytes => struct Coin {
    nonce : Bytes32
    color : Bytes32
    value : UInt 128
    mtIndex : UInt 64
  }
  tree textCoins : OpaqueString => struct Coin {
    nonce : Bytes32
    color : Bytes32
    value : UInt 128
    mtIndex : UInt 64
  }

  entry setup uses typedBookedCoinOwners where
    reset nestedCoins[owner]
    reset coinSets[owner]
    reset coinLists[listOwner]
  end

  entry store uses typedBookedCoinInputs where
    insertShieldedCoinMap(fieldCoins, key, nonce, color, amount, isContract, recipient)
    insertShieldedCoinMap(byteCoins, byteKey, nonce, color, amount, isContract, recipient)
    insertShieldedCoinMap(nestedCoins[owner], key, nonce, color, amount, isContract, recipient)
    insertShieldedCoinSet(coinSets[owner], nonce, color, amount, isContract, recipient)
    pushFrontCoin(coinLists[listOwner], nonce, color, amount, isContract, recipient)
    insertShieldedCoinMap(recordCoins, fields(key, listOwner, bytes(2, "AB")),
      nonce, color, amount, isContract, recipient)
  end

  entry storeList uses typedBookedCoinInputs where
    pushFrontCoin(coinLists[listOwner], nonce, color, amount, isContract, recipient)
  end

  entry storeSet uses typedBookedCoinInputs where
    insertShieldedCoinSet(coinSets[owner], nonce, color, amount, isContract, recipient)
  end

  entry storeOpaque uses opaqueBookedCoinInputs where
    insertShieldedCoinMap(opaqueCoins, binaryKey, nonce, color, amount, isContract, recipient)
    insertShieldedCoinMap(textCoins, textKey, nonce, color, amount, isContract, recipient)
  end
end

private def store : Entrypoint :=
  (TypedBookedCoinKeys.entrypoints.find? (·.name == "store")).getD
    {name := "missing", circuit := {name := "missing"}}

#guard (store.validate Capabilities.source TypedBookedCoinKeys.state).isOk
#guard (Disclosure.entrypoint store).isOk

-- The first group indexes the selected container. The next Map group pushes
-- the supplied key separately from the nonce used for the commitment.
#guard match Backend.Impact.lower TypedBookedCoinKeys.state store with
  | .ok plan =>
    let widths := plan.operations.filterMap fun op =>
      match op with
      | .insertShieldedCoinMap 0 (.scalar (.field (.ref "key"))) _ _ _ _ _ _ []
      | .insertShieldedCoinMap 1 (.scalar (.bytes32 (.ref "byteKey"))) _ _ _ _ _ _ []
      | .insertShieldedCoinMap 2 (.scalar (.field (.ref "key"))) _ _ _ _ _ _ [.field (.ref "owner")] =>
        some ((op.fieldGroups.map List.length).take 2)
      | .insertShieldedCoinMap 5 (.record _ [_, _, _]) _ _ _ _ _ _ [] =>
        some ((op.fieldGroups.map List.length).take 2)
      | .insertShieldedCoinSetTo 3 _ _ _ _ _ _ [.field (.ref "owner")]
      | .listPushFrontCoinTo 4 [.field (.select (.ref "listOwner") _ _)] _ _ _ _ _ _ _ =>
        some ((op.fieldGroups.map List.length).take 1)
      | _ => none
    widths == [[4, 5], [4, 6], [7, 5], [7], [7], [4, 9]]
  | .error _ => Bool.false

-- Bool and Native share field alignment, but are distinct declared key types.
private def mismatchedKey (state : String) : List StateDecl :=
  TypedBookedCoinKeys.state.map fun decl =>
    if decl.name == state then
      match decl.kind with
      | .tree (.map key value) =>
        {decl with kind := .tree (.map (if key == .bool then .native else .bool) value)}
      | _ => decl
    else decl

#guard ["fieldCoins", "byteCoins", "nestedCoins", "coinSets", "coinLists"].all fun state =>
  let wrong := mismatchedKey state
  match store.validate Capabilities.source wrong, Backend.Impact.lower wrong store with
  | .error source, .error plan =>
    source.message.contains "key type mismatch" && plan.message.contains "key type mismatch"
  | _, _ => Bool.false

/-- error: Noctium expression type mismatch -/
#guard_msgs in
noctium_contract MismatchedBookingKey where
  tree coins : Native => struct Coin {
    nonce : Bytes32
    color : Bytes32
    value : UInt 128
    mtIndex : UInt 64
  }
  entry store uses typedBookedCoinInputs where
    insertShieldedCoinMap(coins, byteKey, nonce, color, amount, isContract, recipient)
  end
end

-- Six parents use the native cached rebuild. Each index uses its own prefix,
-- and each push uses the width of the next key.
#guard match Backend.Impact.lower TypedBookedCoinKeys.state store with
  | .ok plan => plan.operations.any fun op =>
    match op with
    | .insertShieldedCoinMap 0 (.scalar key) nonce color amount tag recipient commitment [] =>
      let parents := (List.replicate 3 [key, Backend.Impact.Aligned.bytes32 (.ref "byteKey")]).flatten
      let deep := Backend.Impact.Op.insertShieldedCoinMap 0 (.scalar key) nonce color amount
        tag recipient commitment parents
      deep.fieldGroups.map List.length ==
        [1, 6, 5, 11, 1, 2, 1, 25, 5, 1, 1, 1,
         1, 21, 6, 1, 1, 1, 1, 18, 5, 1, 1, 1,
         1, 14, 6, 1, 1, 1, 1, 11, 5, 1, 1, 1,
         1, 7, 6, 1, 1, 1, 1, 4, 5, 1, 1, 1,
         5, 1, 1]
    | _ => Bool.false
  | .error _ => Bool.false

-- Record fields use the declared order. A normal record write must never
-- supply the qualified coin's tree index directly.
private def changedRecordWrite (ordinary : _root_.Bool) : Entrypoint :=
  {store with effects := store.effects.map fun effect =>
    match effect with
    | .insertShieldedCoinRecordMap state fields nonce color amount tag recipient keys =>
      if ordinary then
        .writeRecordMapComposite state (.«structure» "TypedBookedCoinKeys.Coin") fields
          [.mk (.bytes 32) nonce, .mk (.bytes 32) color, .mk (.uint (2 ^ 128 - 1)) amount,
           .mk (.uint (2 ^ 64 - 1)) (.uint (2 ^ 64 - 1) 0)] keys
      else .insertShieldedCoinRecordMap state fields.reverse nonce color amount tag recipient keys
    | _ => effect}

#guard [(Bool.false, "record Map key field type mismatch"),
        (Bool.true, "shielded coin records require their specialized write effect")].all fun (ordinary, message) =>
  let changed := changedRecordWrite ordinary
  match changed.validate Capabilities.source TypedBookedCoinKeys.state,
      Backend.Impact.lower TypedBookedCoinKeys.state changed with
  | .error source, .error plan =>
    source.message.contains message && plan.message.contains message
  | _, _ => Bool.false

#guard TypedBookedCoinKeys.state.any fun decl =>
  match decl.kind with
  | .tree schema@(.recordMapComposite ..) =>
    (schema.bookedRecordMapKeyFields 14).isOk && !(schema.bookedRecordMapKeyFields 15).isOk
  | _ => Bool.false

#guard !(LedgerValueType.map .opaqueString (.scalar .native) |>.validate Capabilities.source).isOk

-- Check the record operation on its own so the preceding scalar writes
-- cannot account for rejection of a private field.
#guard
  let inputs := store.circuit.inputs.map fun input =>
    if input.name == "key" then {input with visibility := .«private»} else input
  let recordOnly := {store with
    circuit := {store.circuit with inputs}
    effects := store.effects.drop 5
    effectSpans := store.effectSpans.drop 5
    effectGuards := [none]}
  match Disclosure.entrypoint recordOnly with
  | .error diagnostic => diagnostic.message.contains "undisclosed private"
  | .ok _ => Bool.false
