import Noctium.Compiler

open scoped Noctium
open Noctium

noctium_circuit creditInputs where
  private domain : Bytes32
  private minted : UInt 64
  private a : OfferedCoin
  private b : OfferedCoin
  private second : Bool
end

noctium_circuit twoCoins where
  private domain : Bytes32
  private minted : UInt 64
  private a : OfferedCoin
  private b : OfferedCoin
end

noctium_circuit oneCoin where
  private domain : Bytes32
  private minted : UInt 64
  private a : OfferedCoin
end

noctium_circuit payees where
  private recipient : Bytes32
end

noctium_circuit payAndReceiveInputs where
  private domain : Bytes32
  private minted : UInt 64
  private b : OfferedCoin
  private paid : UInt 128
  private toContract : Bool
  private recipient : Bytes32
end

noctium_circuit splitAndReceiveInputs where
  private domain : Bytes32
  private minted : UInt 64
  private b : OfferedCoin
  private paid : UInt 128
end

noctium_circuit mintTwiceInputs where
  private domain : Bytes32
  private a : Bytes32
  private b : Bytes32
end

noctium_circuit twoPartsInputs where
  private domain : Bytes32
  private before : UInt 64
  private a : OfferedCoin
  private aKey : Bytes32
  private after : UInt 64
  private b : OfferedCoin
  private bKey : Bytes32
end

noctium_circuit keepInputs where
  private domain : Bytes32
  private minted : UInt 64
  private a : OfferedCoin
  private b : OfferedCoin
  private c : OfferedCoin
  private owner : Bytes32
  private index : UInt 16
end

noctium_circuit spendKeptInputs where
  private b_nonce : Bytes32
  private b_color : Bytes32
  private b_value : UInt 128
  private recipient : Bytes32
end

noctium_circuit spendPlacedInputs where
  private owner : Bytes32
  private index : UInt 16
  private recipient : Bytes32
end

noctium_circuit noInputs where
end

noctium_circuit readBackInputs where
  private domain : Bytes32
  private minted : UInt 64
  private a : OfferedCoin
  private aKey : Bytes32
  private bKey : Bytes32
end

noctium_circuit throughInputs where
  private domain : Bytes32
  private minted : UInt 64
  private b : OfferedCoin
  private paid : UInt 128
  private recipient : Bytes32
end

noctium_circuit mintOutInputs where
  private domain : Bytes32
  private nonce : Bytes32
  private amount : UInt 64
  private recipient : Bytes32
end

noctium_circuit takeInputs where
  private offered : OfferedCoin
end

noctium_circuit passOnInputs where
  private domain : Bytes32
  private minted : UInt 64
  private b : OfferedCoin
  private recipient : Bytes32
  private opening : Native
end

noctium_circuit paySavedInputs where
  private pays : Bool
  private recipient : Bytes32
end

noctium_circuit payReceivedInputs where
  private domain : Bytes32
  private minted : UInt 64
  private b : OfferedCoin
  private pays : Bool
  private recipient : Bytes32
end

private def receiveEach : Helpers.Program := {
  declarations := [
    {id := ⟨0, 0⟩, name := "receiveEach",
      parameters := [⟨"first", .bytes 32⟩, ⟨"second", .bytes 32⟩, ⟨"third", .bytes 32⟩],
      result := .unit, body := [
        .forRange "i" 0 3 [
          .claimShielded .receive (.disclose {} (.ite (.eq (.ref "i") (.native 0)) (.ref "first")
            (.ite (.eq (.ref "i") (.native 1)) (.ref "second") (.ref "third"))))],
        .return none]}]
  exports := [{name := "receiveEach", target := ⟨0, 0⟩, inputs := [
    {name := "first", ty := .bytes 32, visibility := .private},
    {name := "second", ty := .bytes 32, visibility := .private},
    {name := "third", ty := .bytes 32, visibility := .private}]}]
}

noctium_contract CoinInbox where
  cell held : Coin

  entry take uses takeInputs arguments [offered] where
    receiveCoin(disclose(offered), anyColor) as coin
    write held := coin
  end
end

noctium_contract CoinClaims where
  cell credited : UInt 128
  tree coins : Bytes32 => Coin
  tree others : Bytes32 => Coin
  cell work : UInt 64

  entry credit uses creditInputs arguments [domain, minted, a, b, second] where
    mintShielded(disclose(domain), disclose(minted))
    receiveCoin(disclose(a), anyColor) as first
    discard first
    write credited := first_value
    if disclose(second) then {
      receiveCoin(disclose(b), anyColor) as next
      discard next
      write credited := cast(UInt 128, add(first_value, next_value))
    } else {}
  end

  entry store uses twoCoins arguments [domain, minted, a, b] where
    mintShielded(disclose(domain), disclose(minted))
    receiveCoin(disclose(a), anyColor) as first
    insert coins[bytes32("first")] := first
    receiveCoin(disclose(b), anyColor) as next
    insert others[bytes32("second")] := next
  end

  entry storeTwice uses oneCoin arguments [domain, minted, a] where
    mintShielded(disclose(domain), disclose(minted))
    receiveCoin(disclose(a), anyColor) as first
    remove coins[bytes32("first")]
    remove others[bytes32("second")]
    insert coins[bytes32("first")] := first
    insert others[bytes32("second")] := first
  end

  entry payBoth uses payees where
    read coins[bytes32("first")] as first
    read others[bytes32("second")] as next
    sendCoin(first, contractOrUser(false, disclose(recipient)), first_value) as (sentA, changeA)
    discard changeA
    sendCoin(next, contractOrUser(false, disclose(recipient)), next_value) as (sentB, changeB)
    discard changeB
  end

  entry mergeBoth uses payees where
    read coins[bytes32("first")] as first
    read others[bytes32("second")] as next
    mergeCoins(first, next) as merged
    insert coins[bytes32("merged")] := merged
  end

  entry mergeReceived uses oneCoin arguments [domain, minted, a] where
    mintShielded(disclose(domain), disclose(minted))
    receiveCoin(disclose(a), anyColor) as next
    read coins[bytes32("merged")] as first
    remove coins[bytes32("merged")]
    mergeCoins(first, next) as merged
    insert coins[bytes32("merged")] := merged
  end

  entry payAndReceive uses payAndReceiveInputs
      arguments [domain, minted, b, paid, toContract, recipient] where
    mintShielded(disclose(domain), disclose(minted))
    read coins[bytes32("first")] as first
    sendCoin(first, contractOrUser(disclose(toContract), disclose(recipient)), disclose(paid))
      as (sent, change)
    when change_isSome insert coins[bytes32("change")] := change
    receiveCoin(disclose(b), anyColor) as next
    insert others[bytes32("late")] := next
  end

  entry splitAndReceive uses splitAndReceiveInputs arguments [domain, minted, b, paid] where
    mintShielded(disclose(domain), disclose(minted))
    read coins[bytes32("first")] as first
    readSelf as own
    sendCoin(first, own, disclose(paid)) as (part, change)
    discard part
    discard change
    receiveCoin(disclose(b), anyColor) as next
    insert others[bytes32("late")] := next
  end

  entry mintTwice uses mintTwiceInputs where
    mintCoin(disclose(domain), uint(5), disclose(a)) as first
    insert coins[bytes32("first")] := first
    mintCoin(disclose(domain), uint(5), disclose(b)) as next
    insert others[bytes32("second")] := next
  end

  entry twoParts uses twoPartsInputs arguments [domain, before, a, aKey, after, b, bKey] where
    mintShielded(disclose(domain), disclose(before))
    receiveCoin(disclose(a), anyColor) as first
    insert coins[disclose(aKey)] := first
    checkpoint
    mintShielded(disclose(domain), disclose(after))
    receiveCoin(disclose(b), anyColor) as next
    insert others[disclose(bKey)] := next
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
  end

  entry readBack uses readBackInputs arguments [domain, minted, a, aKey, bKey] where
    mintShielded(disclose(domain), disclose(minted))
    receiveCoin(disclose(a), anyColor) as coin
    insert coins[disclose(aKey)] := coin
    checkpoint
    read coins[disclose(aKey)] as stored
    insert others[disclose(bKey)] := stored
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
    write work := 1 write work := 1 write work := 1 write work := 1 write work := 1
  end

  entry through uses throughInputs arguments [domain, minted, b, paid, recipient] where
    mintShielded(disclose(domain), disclose(minted))
    receiveCoin(disclose(b), anyColor) as coin
    insert coins[bytes32("through")] := coin
    read coins[bytes32("through")] as stored
    remove coins[bytes32("through")]
    sendCoin(stored, contractOrUser(false, disclose(recipient)), disclose(paid)) as (sent, change)
    when change_isSome insert coins[bytes32("through")] := change
  end

  entry mintOut uses mintOutInputs where
    mintCoinTo(disclose(domain), disclose(amount), disclose(nonce),
      contractOrUser(false, disclose(recipient))) as paid
  end
end

noctium_contract CoinPlaces where
  list queue : Coin
  set bag : Coin
  tree places : Bytes32 => struct Place { owner : Bytes32 index : UInt 16 } => Coin
  cell pot : Coin

  entry keep uses keepInputs arguments [domain, minted, a, b, c, owner, index] where
    mintShielded(disclose(domain), disclose(minted))
    receiveCoin(disclose(a), anyColor) as first
    pushFront queue := first
    write pot := first
    receiveCoin(disclose(b), anyColor) as next
    insert bag[next]
    receiveCoin(disclose(c), anyColor) as third
    insert places[disclose(owner)] := emptyMap
    insert places[disclose(owner)][fields(disclose(owner), disclose(index))] := third
  end

  entry spendKept uses spendKeptInputs where
    head queue as first
    popFront queue
    sendCoin(first, contractOrUser(false, disclose(recipient)), first_value) as (sentA, changeA)
    discard changeA
    knownCoin(fields(disclose(b_nonce), disclose(b_color), disclose(b_value))) as next
    member bag[next] as present
    assert present, "present must hold"
    remove bag[next]
    sendCoin(next, contractOrUser(false, disclose(recipient)), next_value) as (sentB, changeB)
    discard changeB
  end

  entry spendPlaced uses spendPlacedInputs where
    read places[disclose(owner)][fields(disclose(owner), disclose(index))] as coin
    remove places[disclose(owner)][fields(disclose(owner), disclose(index))]
    sendCoin(coin, contractOrUser(false, disclose(recipient)), coin_value) as (sent, change)
    discard change
  end

  entry spendPot uses payees where
    read pot as coin
    sendCoin(coin, contractOrUser(false, disclose(recipient)), coin_value) as (sent, change)
    discard change
  end

  entry resetPot uses noInputs where
    reset pot
  end
end

noctium_contract CoinConditions where
  tree saved : Bytes32 => Coin

  entry save uses oneCoin arguments [domain, minted, a] where
    mintShielded(disclose(domain), disclose(minted))
    receiveCoin(disclose(a), anyColor) as coin
    insert saved[bytes32("saved")] := coin
  end

  entry paySaved uses paySavedInputs arguments [pays, recipient] where
    read saved[bytes32("saved")] as coin
    if disclose(pays) then {
      remove saved[bytes32("saved")]
      sendCoin(coin, contractOrUser(false, disclose(recipient)), coin_value) as (sent, change)
      discard change
    } else {}
  end

  entry payReceived uses payReceivedInputs arguments [domain, minted, b, pays, recipient] where
    mintShielded(disclose(domain), disclose(minted))
    receiveCoin(disclose(b), anyColor) as coin
    if disclose(pays) then {
      sendCoin(coin, contractOrUser(false, disclose(recipient)), coin_value) as (sent, change)
      discard change
    } else {
      insert saved[bytes32("saved")] := coin
    }
  end
end

noctium_contract CoinRelay where
  entry passOn uses passOnInputs arguments [domain, minted, b, recipient, opening] where
    mintShielded(disclose(domain), disclose(minted))
    receiveCoin(disclose(b), anyColor) as coin
    sendCoin(coin, contractOrUser(true, disclose(recipient)), coin_value) as (sent, change)
    discard change
    claimContractCall(disclose(recipient), disclose(callCommitment(CoinInbox, "take", opening,
      [offered := fields(sent_nonce, sent_color, sent_value)], [])))
  end

  entry receiveEach from receiveEach entry "receiveEach" end
end

private def wholeClaims (contract : Contract) (name : String) (pays : _root_.Bool) :
    Option (List (String × _root_.Bool)) := do
  let ep ← contract.entrypoints.find? (·.name == name)
  let ctx : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}
  let claims := ep.effects.zipIdx.filterMap fun (effect, index) =>
    match effect with
    | .shielded action .. => some (action.name, ep.effectGuardAt index)
    | .claimShielded kind _ => some (kind.name, ep.effectGuardAt index)
    | _ => none
  claims.mapM fun (action, guard) => do
    let active ← match guard with
      | none => some _root_.Bool.true
      | some condition => (condition.eval ctx [("pays", .bool pays)]).toOption
    pure (action, active)

private def paymentClaims (active : _root_.Bool) :=
  [("spendShieldedInput", active), ("outputShielded", active)]

#guard wholeClaims CoinPlaces "spendPot" _root_.Bool.false == some (paymentClaims _root_.Bool.true)
#guard wholeClaims CoinClaims "payBoth" _root_.Bool.false == some (paymentClaims _root_.Bool.true ++ paymentClaims _root_.Bool.true)
#guard [_root_.Bool.true, _root_.Bool.false].all fun active =>
  wholeClaims CoinConditions "paySaved" active == some (paymentClaims active) &&
  wholeClaims CoinConditions "payReceived" active ==
    some (("receiveShielded", _root_.Bool.true) :: paymentClaims active)

private def hashCount (contract : Contract) (name : String) : Option Nat := do
  let ep ← contract.entrypoints.find? (·.name == name)
  let program ← (Backend.Zkir.lowerEntrypoint contract.state ep).toOption
  let rows ← (Backend.Native.arrayField program "instructions").toOption
  pure (rows.toList.countP (Backend.Native.opcode · == "persistent_hash"))

#guard hashCount CoinClaims "payAndReceive" == some 4
#guard hashCount CoinClaims "mergeBoth" == some 3
#guard hashCount CoinClaims "mintTwice" == some 4
#guard hashCount CoinClaims "splitAndReceive" == some 4
#guard hashCount CoinPlaces "spendKept" == some 4
#guard hashCount CoinConditions "paySaved" == some 2
