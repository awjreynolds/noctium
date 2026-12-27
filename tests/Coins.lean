import Noctium.Compiler

open scoped Noctium
open Noctium

noctium_circuit depositInputs where
  private offered : OfferedCoin
  private key : Bytes32
end

noctium_circuit drainInputs where
  private key : Bytes32
end

noctium_circuit payInputs where
  private key : Bytes32
  private changeKey : Bytes32
  private amount : UInt 128
  private isContract : Bool
  private recipient : Bytes32
end

noctium_circuit payAnyoneInputs where
  private key : Bytes32
  private partKey : Bytes32
  private changeKey : Bytes32
  private amount : UInt 128
  private isContract : Bool
  private recipient : Bytes32
end

noctium_circuit splitInputs where
  private key : Bytes32
  private partKey : Bytes32
  private changeKey : Bytes32
  private amount : UInt 128
end

noctium_circuit mergeInputs where
  private first : Bytes32
  private second : Bytes32
  private result : Bytes32
end

noctium_circuit forwardInputs where
  private offered : OfferedCoin
  private amount : UInt 128
  private recipient : Bytes32
end

noctium_circuit twoPartInputs where
  private first : OfferedCoin
  private offered : OfferedCoin
  private amount : UInt 128
  private recipient : Bytes32
end

noctium_circuit payReceivedInputs where
  private offered : OfferedCoin
  private partKey : Bytes32
  private changeKey : Bytes32
  private amount : UInt 128
  private isContract : Bool
  private recipient : Bytes32
end

noctium_circuit mintInputs where
  private domain : Bytes32
  private nonce : Bytes32
  private amount : UInt 64
  private isContract : Bool
  private recipient : Bytes32
end

noctium_contract Coins where
  cell balance : UInt 128
  cell pot : Coin
  tree coins : Bytes32 => Coin
  list queue : Coin
  set bag : Coin

  entry deposit uses depositInputs arguments [offered, key] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    insert coins[disclose(key)] := coin
    read balance as before
    write balance := cast(UInt 128, add(before, coin_value))
  end

  entry store uses depositInputs arguments [offered, key] where
    receiveCoin(disclose(offered), anyColor) as coin
    write pot := coin
    pushFront queue := coin
    insert bag[coin]
  end

  entry pay uses payInputs where
    read coins[disclose(key)] as coin
    remove coins[disclose(key)]
    sendCoin(coin, contractOrUser(disclose(isContract), disclose(recipient)), disclose(amount))
      as (sent, change)
    when change_isSome insert coins[disclose(changeKey)] := change
    return sent
    return change
  end

  entry payAnyone uses payAnyoneInputs where
    read coins[disclose(key)] as coin
    remove coins[disclose(key)]
    sendCoin(coin, contractOrUser(disclose(isContract), disclose(recipient)), disclose(amount))
      as (sent, change)
    when sent_isOwn insert coins[disclose(partKey)] := sent
    when change_isSome insert coins[disclose(changeKey)] := change
    return sent
    return change
  end

  entry payAndForget uses payInputs where
    read coins[disclose(key)] as coin
    remove coins[disclose(key)]
    sendCoin(coin, contractOrUser(disclose(isContract), disclose(recipient)), disclose(amount))
      as (sent, change)
    discard sent
    when change_isSome insert coins[disclose(changeKey)] := change
    return sent
  end

  entry merge uses mergeInputs where
    read coins[disclose(first)] as a
    read coins[disclose(second)] as b
    remove coins[disclose(first)]
    remove coins[disclose(second)]
    mergeCoins(a, b) as merged
    insert coins[disclose(result)] := merged
  end

  entry forward uses forwardInputs arguments [offered, amount, recipient] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    sendCoin(coin, contractOrUser(true, disclose(recipient)), disclose(amount)) as (sent, change)
    if change_isSome then {
      write pot := change
    } else {}
  end

  entry split uses splitInputs where
    read coins[disclose(key)] as coin
    remove coins[disclose(key)]
    readSelf as own
    sendCoin(coin, own, disclose(amount)) as (part, change)
    insert coins[disclose(partKey)] := part
    when change_isSome insert coins[disclose(changeKey)] := change
  end

  entry inTwoParts uses twoPartInputs arguments [first, offered, amount, recipient] where
    receiveCoin(disclose(first), nativeToken()) as kept
    write pot := kept
    checkpoint
    receiveCoin(disclose(offered), nativeToken()) as coin
    sendCoin(coin, contractOrUser(false, disclose(recipient)), disclose(amount)) as (sent, change)
    when change_isSome insert coins[bytes32("held")] := change
  end

  entry readBack uses depositInputs arguments [offered, key] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    write pot := coin
    checkpoint
    read pot as stored
    insert coins[disclose(key)] := stored
  end

  entry throughCell uses forwardInputs arguments [offered, amount, recipient] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    write pot := coin
    read pot as stored
    sendCoin(stored, contractOrUser(true, disclose(recipient)), disclose(amount))
      as (sent, change)
    if change_isSome then {
      write pot := change
    } else {}
  end

  entry throughMap uses forwardInputs arguments [offered, amount, recipient] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    insert coins[bytes32("held")] := coin
    read coins[bytes32("held")] as stored
    remove coins[bytes32("held")]
    sendCoin(stored, contractOrUser(true, disclose(recipient)), disclose(amount))
      as (sent, change)
    when change_isSome insert coins[bytes32("held")] := change
  end

  entry throughList uses forwardInputs arguments [offered, amount, recipient] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    pushFront queue := coin
    head queue as stored
    popFront queue
    sendCoin(stored, contractOrUser(true, disclose(recipient)), disclose(amount))
      as (sent, change)
    if change_isSome then {
      pushFront queue := change
    } else {}
  end

  entry collect uses depositInputs arguments [offered, key] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    member coins[bytes32("pot")] as found
    if found then {
      read coins[bytes32("pot")] as before
      remove coins[bytes32("pot")]
      mergeCoins(before, coin) as merged
      insert coins[bytes32("pot")] := merged
    } else {
      insert coins[bytes32("pot")] := coin
    }
  end

  entry payReceived uses payReceivedInputs
      arguments [offered, partKey, changeKey, amount, isContract, recipient] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    sendCoin(coin, contractOrUser(disclose(isContract), disclose(recipient)), disclose(amount))
      as (sent, change)
    when sent_isOwn insert coins[disclose(partKey)] := sent
    when change_isSome insert coins[disclose(changeKey)] := change
    return sent
    return change
  end

  entry mergeReceived uses depositInputs arguments [offered, key] where
    receiveCoin(disclose(offered), anyColor) as coin
    read coins[disclose(key)] as before
    remove coins[disclose(key)]
    mergeCoins(before, coin) as merged
    insert coins[disclose(key)] := merged
    return merged
  end

  entry bagTwice uses depositInputs arguments [offered, key] where
    receiveCoin(disclose(offered), anyColor) as coin
    insert bag[coin]
    insert bag[coin]
  end

  entry burn uses depositInputs arguments [offered, key] where
    receiveCoin(disclose(offered), anyColor) as coin
    sendCoin(coin, shieldedBurnKey(), coin_value) as (sent, change)
    discard change
  end

  entry passOn uses depositInputs arguments [offered, key] where
    readCaller as (present, isContract, caller, user)
    assert present, "present must hold"
    assert isContract, "isContract must hold"
    receiveCoin(disclose(offered), anyColor) as coin
    sendCoin(coin, caller, coin_value) as (sent, change)
    discard change
  end

  entry mint uses mintInputs where
    mintCoin(disclose(domain), disclose(amount), disclose(nonce)) as coin
    write pot := coin
  end

  entry mintTo uses mintInputs where
    mintCoinTo(disclose(domain), disclose(amount), disclose(nonce),
      contractOrUser(disclose(isContract), disclose(recipient))) as paid
    return paid
  end

  entry mintToAnyone uses mintInputs where
    mintCoinTo(disclose(domain), disclose(amount), disclose(nonce),
      contractOrUser(disclose(isContract), disclose(recipient))) as paid
    if paid_isOwn then {
      write pot := paid
    } else {}
    return paid
  end

  entry drain uses drainInputs where
    headOrDefault queue as (found, coin)
    if found then {
      popFront queue
      insert coins[disclose(key)] := coin
    } else {}
  end
end

noctium_circuit vaultInputs where
  private owner : Bytes32
  private key : Bytes32
  private offered : OfferedCoin
end

noctium_circuit ownerInputs where
  private owner : Bytes32
end

noctium_contract Vaults where
  tree vaults : Bytes32 => Bytes32 => Coin

  entry openVault uses ownerInputs where
    insert vaults[disclose(owner)] := emptyMap
  end

  entry fill uses vaultInputs arguments [owner, key, offered] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    insert vaults[disclose(owner)][disclose(key)] := coin
  end
end

noctium_circuit placeInputs where
  private owner : Bytes32
  private place : Bytes32
end

noctium_contract Nested where
  cell pot : Coin
  tree queues : Bytes32 => List Coin
  tree rows : Bytes32 => Bytes32 => List Coin
  tree bags : Bytes32 => Set Coin

  entry openNested uses placeInputs where
    reset queues[disclose(owner)]
    insert rows[disclose(owner)] := emptyMap
    reset rows[disclose(owner)][disclose(place)]
    reset bags[disclose(owner)]
  end

  entry intoNested uses vaultInputs arguments [owner, key, offered] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    pushFront queues[disclose(owner)] := coin
    pushFront rows[disclose(owner)][disclose(key)] := coin
    insert bags[disclose(owner)][coin]
  end

  entry fromQueue uses placeInputs where
    head queues[disclose(owner)] as first
    popFront queues[disclose(owner)]
    member bags[disclose(owner)][first] as present
    assert present, "present must hold"
    remove bags[disclose(owner)][first]
    write pot := first
  end

  entry fromRow uses placeInputs where
    head rows[disclose(owner)][disclose(place)] as first
    popFront rows[disclose(owner)][disclose(place)]
    write pot := first
  end
end

noctium_circuit ownedInputs where
  private number : Native
  private flag : Bool
  private offered : OfferedCoin
end

noctium_contract Owned where
  tree queues : Native => List Coin
  tree bags : Bool => Set Coin

  entry openOwned uses ownedInputs arguments [number, flag, offered] where
    reset queues[disclose(number)]
    reset bags[disclose(flag)]
  end

  entry intoOwned uses ownedInputs arguments [number, flag, offered] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    pushFront queues[disclose(number)] := coin
    insert bags[disclose(flag)][coin]
  end
end

noctium_circuit keyedInputs where
  private owner : Bytes32
  private index : UInt 16
  private offered : OfferedCoin
end

noctium_contract Keyed where
  tree byRecord : struct Place { owner : Bytes32 index : UInt 16 } => Coin
  tree byOwner : Bytes32 => struct Place { owner : Bytes32 index : UInt 16 } => Coin
  tree byPath : Bytes32 => Bytes32 => struct Place { owner : Bytes32 index : UInt 16 } => Coin
  tree three : Bytes32 => Bytes32 => Bytes32 => Coin
  tree four : Bytes32 => Bytes32 => Bytes32 => Bytes32 => Coin

  entry intoRecord uses keyedInputs arguments [owner, index, offered] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    insert byRecord[fields(disclose(owner), disclose(index))] := coin
  end

  entry intoOwner uses keyedInputs arguments [owner, index, offered] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    insert byOwner[disclose(owner)][fields(disclose(owner), disclose(index))] := coin
  end

  entry intoPath uses keyedInputs arguments [owner, index, offered] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    insert byPath[disclose(owner)][disclose(owner)][fields(disclose(owner), disclose(index))] :=
      coin
  end

  entry intoThree uses keyedInputs arguments [owner, index, offered] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    insert three[disclose(owner)][disclose(owner)][disclose(owner)] := coin
  end

  entry intoFour uses keyedInputs arguments [owner, index, offered] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    insert four[disclose(owner)][disclose(owner)][disclose(owner)][disclose(owner)] := coin
  end
end

noctium_circuit keyKindInputs where
  private field : Native
  private flag : Bool
  private small : UInt 8
  private short : Bytes 2
  private long : Bytes 40
  private place : JubjubPoint
  private scalar : Curve25519Scalar
  private point : Secp256k1Point
end

noctium_circuit keyKindOffer where
  private field : Native
  private flag : Bool
  private small : UInt 8
  private short : Bytes 2
  private long : Bytes 40
  private place : JubjubPoint
  private scalar : Curve25519Scalar
  private point : Secp256k1Point
  private offered : OfferedCoin
end

noctium_contract KeyKinds where
  tree byField : Native => Coin
  tree byFlag : Bool => Coin
  tree bySmall : UInt 8 => Coin
  tree byShort : Bytes 2 => Coin
  tree byLong : Bytes 40 => Coin
  tree byRecord : struct Kinds {
    field : Native
    flag : Bool
    small : UInt 8
    short : Bytes 2
    place : JubjubPoint
  } => Coin
  tree byScalar : Curve25519Scalar => Coin
  tree byPoint : Secp256k1Point => Coin

  entry intoKinds uses keyKindOffer
      arguments [field, flag, small, short, long, place, scalar, point, offered] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    insert byField[disclose(field)] := coin
    insert byFlag[disclose(flag)] := coin
    insert bySmall[disclose(small)] := coin
    insert byShort[disclose(short)] := coin
    insert byLong[disclose(long)] := coin
    insert byRecord[fields(
      disclose(field), disclose(flag), disclose(small), disclose(short), disclose(place))] := coin
    insert byScalar[disclose(scalar)] := coin
    insert byPoint[disclose(point)] := coin
  end

  entry fromKinds uses keyKindInputs where
    read byField[disclose(field)] as fieldCoin
    remove byField[disclose(field)]
    read byFlag[disclose(flag)] as flagCoin
    remove byFlag[disclose(flag)]
    read bySmall[disclose(small)] as smallCoin
    remove bySmall[disclose(small)]
    read byShort[disclose(short)] as shortCoin
    remove byShort[disclose(short)]
    read byLong[disclose(long)] as longCoin
    remove byLong[disclose(long)]
    read byRecord[fields(
      disclose(field), disclose(flag), disclose(small), disclose(short),
      disclose(place))] as recordCoin
    remove byRecord[fields(
      disclose(field), disclose(flag), disclose(small), disclose(short), disclose(place))]
    read byScalar[disclose(scalar)] as scalarCoin
    remove byScalar[disclose(scalar)]
    read byPoint[disclose(point)] as pointCoin
    remove byPoint[disclose(point)]
    assert eq(flagCoin_nonce, fieldCoin_nonce), "flagCoin_nonce does not match fieldCoin_nonce"
    assert eq(smallCoin_nonce, fieldCoin_nonce), "smallCoin_nonce does not match fieldCoin_nonce"
    assert eq(shortCoin_nonce, fieldCoin_nonce), "shortCoin_nonce does not match fieldCoin_nonce"
    assert eq(longCoin_nonce, fieldCoin_nonce), "longCoin_nonce does not match fieldCoin_nonce"
    assert eq(recordCoin_nonce, fieldCoin_nonce), "recordCoin_nonce does not match fieldCoin_nonce"
    assert eq(scalarCoin_nonce, fieldCoin_nonce), "scalarCoin_nonce does not match fieldCoin_nonce"
    assert eq(pointCoin_nonce, fieldCoin_nonce), "pointCoin_nonce does not match fieldCoin_nonce"
    sendCoin(fieldCoin, contractOrUser(false, fieldCoin_nonce), fieldCoin_value) as (sent, change)
    discard change
  end
end

noctium_circuit deepestInputs where
  private offered : OfferedCoin
  private first : UInt 8
  private second : UInt 8
  private third : UInt 8
  private fourth : UInt 8
  private fifth : UInt 8
  private sixth : UInt 8
  private seventh : UInt 8
  private eighth : UInt 8
  private ninth : UInt 8
  private tenth : UInt 8
  private eleventh : UInt 8
  private twelfth : UInt 8
  private thirteenth : UInt 8
  private key : UInt 8
end

noctium_contract DeepestCoins where
  tree coins : UInt 8 => UInt 8 => UInt 8 => UInt 8 => UInt 8 => UInt 8 => UInt 8 =>
    UInt 8 => UInt 8 => UInt 8 => UInt 8 => UInt 8 => UInt 8 => UInt 8 => Coin
  tree queues : UInt 8 => UInt 8 => UInt 8 => UInt 8 => UInt 8 => UInt 8 => UInt 8 =>
    UInt 8 => UInt 8 => UInt 8 => UInt 8 => UInt 8 => UInt 8 => List Coin
  tree bags : UInt 8 => UInt 8 => UInt 8 => UInt 8 => UInt 8 => UInt 8 => UInt 8 =>
    UInt 8 => UInt 8 => UInt 8 => UInt 8 => UInt 8 => UInt 8 => Set Coin

  entry intoMap uses deepestInputs
      arguments [offered, first, second, third, fourth, fifth, sixth, seventh, eighth, ninth, tenth,
      eleventh, twelfth, thirteenth, key] where
    receiveCoin(disclose(offered), anyColor) as coin
    insert coins[disclose(first)][disclose(second)][disclose(third)][disclose(fourth)]
      [disclose(fifth)][disclose(sixth)][disclose(seventh)][disclose(eighth)][disclose(ninth)]
      [disclose(tenth)][disclose(eleventh)][disclose(twelfth)][disclose(thirteenth)]
      [disclose(key)] := coin
  end

  entry intoList uses deepestInputs
      arguments [offered, first, second, third, fourth, fifth, sixth, seventh, eighth, ninth, tenth,
      eleventh, twelfth, thirteenth, key] where
    receiveCoin(disclose(offered), anyColor) as coin
    pushFront queues[disclose(first)][disclose(second)][disclose(third)][disclose(fourth)]
      [disclose(fifth)][disclose(sixth)][disclose(seventh)][disclose(eighth)][disclose(ninth)]
      [disclose(tenth)][disclose(eleventh)][disclose(twelfth)][disclose(thirteenth)] := coin
  end

  entry intoSet uses deepestInputs
      arguments [offered, first, second, third, fourth, fifth, sixth, seventh, eighth, ninth, tenth,
      eleventh, twelfth, thirteenth, key] where
    receiveCoin(disclose(offered), anyColor) as coin
    insert bags[disclose(first)][disclose(second)][disclose(third)][disclose(fourth)]
      [disclose(fifth)][disclose(sixth)][disclose(seventh)][disclose(eighth)][disclose(ninth)]
      [disclose(tenth)][disclose(eleventh)][disclose(twelfth)][disclose(thirteenth)][coin]
  end
end

noctium_circuit binaryKeyInputs where
  private binary : OpaqueBytes
  private offered : OfferedCoin
end

noctium_contract BinaryKey where
  tree byBinary : OpaqueBytes => Coin

  entry intoBinary uses binaryKeyInputs where
    receiveCoin(disclose(offered), nativeToken()) as coin
    insert byBinary[disclose(binary)] := coin
  end
end

private def selected (name : String) : Entrypoint :=
  ((Coins.entrypoints ++ Vaults.entrypoints ++ Keyed.entrypoints).find? (·.name == name)).getD {name := "missing", circuit := {name := "missing"}}

#guard Coins.entrypoints.all fun ep => (Disclosure.entrypoint ep).isOk &&
  (ep.validate Capabilities.source Coins.state).isOk
#guard Keyed.entrypoints.all fun ep => (Disclosure.entrypoint ep).isOk &&
  (ep.validate Capabilities.source Keyed.state).isOk
#guard Nested.entrypoints.all fun ep => (Disclosure.entrypoint ep).isOk &&
  (ep.validate Capabilities.source Nested.state).isOk
#guard Owned.entrypoints.all fun ep => (Disclosure.entrypoint ep).isOk &&
  (ep.validate Capabilities.source Owned.state).isOk
#guard Vaults.entrypoints.all fun ep => (Disclosure.entrypoint ep).isOk &&
  (ep.validate Capabilities.source Vaults.state).isOk

private def claims (name : String) : List String :=
  match Backend.Impact.lower Coins.state (selected name) with
  | .error message => [message.message]
  | .ok plan => plan.operations.filterMap fun operation => match operation with
    | .shielded action .. => some action.name
    | .claimShielded kind _ => some kind.name
    | .mintShielded .. => some "mint"
    | _ => none

#guard (selected "pay").returnViews.map (fun view => (view.name, view.fields.length)) ==
  [("sent", 5), ("change", 6)]
#guard claims "deposit" == ["receiveShielded"]
#guard claims "pay" == ["spendShieldedInput", "outputShielded", "outputShielded", "receive"]
#guard claims "split" ==
  ["spendShieldedInput", "outputShielded", "receive", "outputShielded", "receive"]
#guard claims "merge" ==
  ["spendShieldedInput", "spendShieldedInput", "outputShielded", "receive"]
#guard claims "inTwoParts" ==
  ["receiveShielded", "receiveShielded", "spendShieldedInput", "outputShielded", "outputShielded",
    "receive"]
#guard claims "mint" == ["mint", "outputShielded", "receive"]
#guard claims "mintTo" == ["mint", "outputShielded"]

private def context : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "no hash is evaluated here"}

private def color (byte : Nat) : Value := .bytes 32 (byte :: List.replicate 30 0 ++ [byte])

private def oneSided (first last : Nat) : Value := .bytes 32 (first :: List.replicate 30 0 ++ [last])

private def amount (value : Nat) : Value := .uint (2 ^ 128 - 1) value

private def shown (value : Except String α) (show_ : α → String) : String :=
  match value with
  | .ok value => show_ value
  | .error message => message

private def outcome (name : String) (env : EvalEnv) : List String :=
  let entry_ := selected name
  entry_.effects.mapIdx (fun index effect =>
    (effect, (entry_.effectGuards[index]?).join)) |>.filterMap fun (effect, guard) =>
    let active : Except String _root_.Bool := match guard with
      | none => .ok _root_.Bool.true
      | some guard => guard.eval context env
    let result := match effect with
      | .require condition => some s!"require {shown (condition.eval context env) toString}"
      | .shielded action _ color amount _ => some <| " ".intercalate [action.name,
          shown (color.eval context env) fun bytes => toString (bytes.getLastD 0),
          shown (amount.eval context env) toString]
      | .claimShielded kind _ => some s!"claim {kind.name}"
      | _ => none
    match active with
    | .ok _root_.Bool.true => result
    | .ok _root_.Bool.false => none
    | .error message => some message

private def self : String × Value := ("noctium_if_local_0", color 9)

private def newKey : String × Value := ("noctium_coin_key_1", .bool _root_.Bool.false)

private def usedKey : String × Value := ("noctium_coin_key_1", .bool _root_.Bool.true)

private def depositOf (byte value : Nat) : EvalEnv := [self,
  ("offered_nonce", color 1), ("offered_color", color byte), ("offered_value", amount value),
  ("key", color 7)]

#guard outcome "deposit" (newKey :: depositOf 0 5) ==
  ["require true", "receiveShielded 0 5", "require true"]
#guard outcome "deposit" (newKey :: depositOf 1 5) ==
  ["require false", "receiveShielded 1 5", "require true"]
#guard outcome "deposit" (usedKey :: depositOf 0 5) ==
  ["require true", "receiveShielded 0 5", "require false"]
#guard [(1, 0), (0, 1)].all fun (first, last) =>
  (outcome "deposit" (newKey :: ("offered_color", oneSided first last) :: depositOf 0 5)).head? ==
    some "require false"
#guard outcome "store" (depositOf 1 (2 ^ 128 - 1)) ==
  [s!"receiveShielded 1 {2 ^ 128 - 1}"]

private def mergeOf (a b other : Nat) : EvalEnv := [self, newKey,
  ("a_nonce", color 1), ("a_color", color 3), ("a_value", amount a),
  ("b_nonce", color 2), ("b_color", color other), ("b_value", amount b)]

#guard outcome "merge" (mergeOf 5 6 3) ==
  ["require true", "spendShieldedInput 3 5", "spendShieldedInput 3 6", "outputShielded 3 11",
    "claim receive", "require true"]
#guard outcome "merge" (mergeOf 5 6 4) ==
  ["require false", "spendShieldedInput 3 5", "spendShieldedInput 4 6", "outputShielded 3 11",
    "claim receive", "require true"]
#guard outcome "merge" (mergeOf (2 ^ 128 - 2) 1 3) ==
  ["require true", s!"spendShieldedInput 3 {2 ^ 128 - 2}", "spendShieldedInput 3 1",
    s!"outputShielded 3 {2 ^ 128 - 1}", "claim receive", "require true"]
#guard (outcome "merge" (mergeOf (2 ^ 128 - 1) 1 3)).contains
  "outputShielded 3 scalar conversion exceeds unsigned bound"

#guard [(1, 0), (0, 1)].all fun (first, last) =>
  (outcome "merge" (("a_color", oneSided 0 0) :: ("b_color", oneSided first last) ::
    mergeOf 5 6 3)).head? == some "require false"

#guard [_root_.Bool.false, _root_.Bool.true].all fun used =>
  outcome "openVault" [("noctium_coin_key_0", .bool used), ("owner", color 1)] ==
    [s!"require {!used}"]
#guard ["intoRecord", "intoOwner", "intoPath", "intoThree", "intoFour"].all fun name =>
  [_root_.Bool.false, _root_.Bool.true].all fun used =>
    outcome name (("noctium_coin_key_1", .bool used) :: ("owner", color 1) ::
      ("index", .uint (2 ^ 16 - 1) 3) :: depositOf 0 5) ==
      ["require true", "receiveShielded 0 5", s!"require {!used}"]
#guard outcome "fill" (newKey :: ("owner", color 1) :: depositOf 0 5) ==
  ["require true", "receiveShielded 0 5", "require true"]
#guard outcome "fill" (usedKey :: ("owner", color 1) :: depositOf 0 5) ==
  ["require true", "receiveShielded 0 5", "require false"]

private def payOf (paid : Nat) (isContract : _root_.Bool) (recipient : Nat) : EvalEnv := [self,
  newKey, ("coin_nonce", color 1), ("coin_color", color 3), ("coin_value", amount 5),
  ("amount", amount paid), ("isContract", .bool isContract), ("recipient", color recipient)]

#guard outcome "pay" (payOf 2 _root_.Bool.false 9) ==
  ["spendShieldedInput 3 5", "require true", "outputShielded 3 2", "outputShielded 3 3",
    "claim receive", "require true"]
#guard outcome "pay" (payOf 2 _root_.Bool.true 8) == outcome "pay" (payOf 2 _root_.Bool.false 9)
#guard outcome "pay" (payOf 2 _root_.Bool.true 9) ==
  ["spendShieldedInput 3 5", "require false", "outputShielded 3 2", "outputShielded 3 3",
    "claim receive", "require true"]
#guard outcome "pay" (payOf 5 _root_.Bool.false 4) ==
  ["spendShieldedInput 3 5", "require true", "outputShielded 3 5"]
#guard (outcome "pay" (payOf 6 _root_.Bool.false 4)).contains "unsigned subtraction underflow"

#guard [(_root_.Bool.false, 9), (_root_.Bool.true, 8)].all fun (isContract, recipient) =>
  ["payAnyone", "payAndForget"].all fun name =>
    outcome name (("noctium_coin_key_2", .bool _root_.Bool.false) ::
      payOf 2 isContract recipient) ==
      ["spendShieldedInput 3 5", "outputShielded 3 2", "outputShielded 3 3", "claim receive",
        "require true"]
#guard outcome "payAnyone" (("noctium_coin_key_2", .bool _root_.Bool.false) ::
    payOf 2 _root_.Bool.true 9) ==
  ["spendShieldedInput 3 5", "outputShielded 3 2", "claim receive", "outputShielded 3 3",
    "claim receive", "require true", "require true"]
#guard outcome "payAndForget" (payOf 2 _root_.Bool.true 9) ==
  ["spendShieldedInput 3 5", "outputShielded 3 2", "claim receive", "outputShielded 3 3",
    "claim receive", "require true"]

private def mintOf (isContract : _root_.Bool) (recipient : Nat) : EvalEnv := [self,
  ("domain", color 5), ("nonce", color 1), ("amount", .uint (2 ^ 64 - 1) 5),
  ("isContract", .bool isContract), ("recipient", color recipient)]

#guard [(_root_.Bool.true, 9), (_root_.Bool.true, 8), (_root_.Bool.false, 9)].all
  fun (isContract, recipient) =>
    (outcome "mintTo" (mintOf isContract recipient)).head? ==
      some s!"require {!(isContract && recipient == 9)}"

#guard [(_root_.Bool.true, 9), (_root_.Bool.true, 8), (_root_.Bool.false, 9)].all
  fun (isContract, recipient) =>
    (outcome "mintToAnyone" (mintOf isContract recipient)).contains "claim receive" ==
      (isContract && recipient == 9)

private def paidToContract (name : String) : List (Option _root_.Bool) :=
  (selected name).effects.filterMap fun effect => match effect with
    | .shielded (.output isContract) .. => some (isContract.eval context []).toOption
    | _ => none

#guard paidToContract "burn" == [some _root_.Bool.false]
#guard paidToContract "passOn" == [some _root_.Bool.true]
#guard paidToContract "split" == [some _root_.Bool.true, some _root_.Bool.true]

noctium_contract WholePayment where
  entry payAll uses depositInputs arguments [offered, key] where
    receiveCoin(disclose(offered), anyColor) as coin
    sendCoin(coin, contractOrUser(false, disclose(key)), coin_value) as (sent, change)
    return change
  end
end

#guard WholePayment.entrypoints.any fun ep =>
  match ep.returns with
  | {ty := .native, value := .cast .native (.bool _root_.Bool.false), ..} :: fields =>
    fields.length == 5 && fields.all fun returned =>
      match returned with
      | {ty := .native, value := .select (.bool _root_.Bool.false) _ (.native 0), ..} =>
        _root_.Bool.true
      | _ => _root_.Bool.false
  | _ => _root_.Bool.false

private def paymentNonces : List String :=
  (selected "pay").effects.filterMap fun
    | .shielded _ nonce _ _ _ => some (reprStr nonce)
    | _ => none

#guard paymentNonces == [reprStr (Expr.ref "coin_nonce" : Expr (.bytes 32)),
  reprStr (Wire.shieldedOutputNonce (.ref "coin_nonce")),
  reprStr (Wire.shieldedChangeNonce (.ref "coin_nonce"))]
