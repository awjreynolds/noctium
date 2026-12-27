import Noctium.Compiler

open scoped Noctium
open Noctium

noctium_circuit offers where
  private offered : OfferedCoin
  private key : Bytes32
  private amount : UInt 128
  private flag : Bool
end

/-- stores a Coin. Give the name of a coin -/
#guard_msgs (substring := true) in
noctium_contract PlainName where
  tree coins : Bytes32 => Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    insert coins[disclose(key)] := disclose(key)
  end
end

/-- a Coin state supports -/
#guard_msgs (substring := true) in
noctium_contract PlainRecord where
  tree coins : Bytes32 => Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    insert coins[disclose(key)] := fields(disclose(key), disclose(key), disclose(amount))
  end
end

/-- a Coin state supports -/
#guard_msgs (substring := true) in
noctium_contract PlainRecordCell where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    write pot := fields(disclose(key), disclose(key), disclose(amount))
  end
end

/-- a Coin state supports -/
#guard_msgs (substring := true) in
noctium_contract PlainRecordList where
  list queue : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    pushFront queue := fields(disclose(key), disclose(key), disclose(amount))
  end
end

/-- a Coin state supports -/
#guard_msgs (substring := true) in
noctium_contract PlainRecordSet where
  set bag : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    insert bag[fields(disclose(key), disclose(key), disclose(amount))]
  end
end

/-- a Coin state supports -/
#guard_msgs (substring := true) in
noctium_contract DefaultCoin where
  tree coins : Bytes32 => Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    insertDefault coins[disclose(key)]
  end
end

/-- 'offered' is not a Coin -/
#guard_msgs (substring := true) in
noctium_contract OfferedAsCoin where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    write pot := offered
  end
end

/-- 'note' is not a Coin -/
#guard_msgs (substring := true) in
noctium_contract ReadOfPlainRecord where
  cell pot : Coin
  tree notes : Bytes32 => struct Note {
    nonce : Bytes32
    color : Bytes32
    value : UInt 128
  }

  entry call uses offers arguments [offered, key, amount, flag] where
    read notes[disclose(key)] as note
    write pot := note
  end
end

/-- 'key' is not a Coin -/
#guard_msgs (substring := true) in
noctium_contract SendPlainName where
  entry call uses offers arguments [offered, key, amount, flag] where
    sendCoin(key, contractOrUser(true, disclose(key)), disclose(amount)) as (sent, change)
  end
end

/-- 'key' is not a Coin -/
#guard_msgs (substring := true) in
noctium_contract MergePlainName where
  entry call uses offers arguments [offered, key, amount, flag] where
    mergeCoins(key, offered) as merged
  end
end

/-- was paid out -/
#guard_msgs (substring := true) in
noctium_contract SentAsCoin where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    sendCoin(coin, contractOrUser(true, disclose(key)), disclose(amount)) as (sent, change)
    discard change
    write pot := sent
  end
end

/-- was paid out -/
#guard_msgs (substring := true) in
noctium_contract SentToUserAsCoin where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    sendCoin(coin, contractOrUser(false, disclose(key)), disclose(amount)) as (sent, change)
    discard change
    write pot := sent
  end
end

/-- was paid out -/
#guard_msgs (substring := true) in
noctium_contract MintedForOthers where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    mintCoinTo(disclose(key), uint(1), disclose(key), contractOrUser(true, disclose(key))) as paid
    write pot := paid
  end
end

/-- unknown Noctium value 'offered_value' -/
#guard_msgs (substring := true) in
noctium_contract OfferedValue where
  cell pot : Coin
  cell total : UInt 128

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    write pot := coin
    write total := disclose(offered_value)
  end
end

/-- unknown Noctium value 'offered_color' -/
#guard_msgs (substring := true) in
noctium_contract OfferedColorAsAccepted where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), disclose(offered_color)) as coin
    write pot := coin
  end
end

/-- receiveCoin takes an OfferedCoin input -/
#guard_msgs (substring := true) in
noctium_contract ReceiveOther where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(key, nativeToken()) as coin
    write pot := coin
  end
end

/-- 'anyColor' is also the name of a value -/
#guard_msgs (substring := true) in
noctium_contract BoundAnyColor where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    tokenBalanceLt(nativeToken(), true, uint(1)) as anyColor
    receiveCoin(disclose(offered), anyColor) as coin
    write pot := coin
  end
end

/-- coin 'coin' is not used on every path -/
#guard_msgs (substring := true) in
noctium_contract UnusedReceive where
  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
  end
end

/-- coin 'coin' has no record at this checkpoint -/
#guard_msgs (substring := true) in
noctium_contract StoredAfterCheckpoint where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    checkpoint
    write pot := coin
  end
end

/-- coin 'coin' has no record at this checkpoint -/
#guard_msgs (substring := true) in
noctium_contract StoredAfterOneCheckpoint where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    when disclose(flag) checkpoint
    write pot := coin
  end
end

/-- coin 'change' has no record at this checkpoint -/
#guard_msgs (substring := true) in
noctium_contract ChangeAfterCheckpoint where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    read pot as stored
    sendCoin(stored, contractOrUser(false, disclose(key)), disclose(amount)) as (sent, change)
    checkpoint
    when change_isSome write pot := change
  end
end

/-- coin 'coin' is from before the checkpoint -/
#guard_msgs (substring := true) in
noctium_contract SpentAfterCheckpoint where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    write pot := coin
    checkpoint
    sendCoin(coin, contractOrUser(false, disclose(key)), disclose(amount)) as (sent, change)
    when change_isSome write pot := change
  end
end

/-- coin 'coin' is from before the checkpoint -/
#guard_msgs (substring := true) in
noctium_contract SpentAfterTwoCheckpoints where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    write pot := coin
    when disclose(flag) checkpoint
    when disclose(flag) checkpoint
    sendCoin(coin, contractOrUser(false, disclose(key)), disclose(amount)) as (sent, change)
    when change_isSome write pot := change
  end
end

/-- coin 'coin' is from before the checkpoint -/
#guard_msgs (substring := true) in
noctium_contract SpentAfterThenCheckpoint where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    write pot := coin
    if disclose(flag) then {
      checkpoint
    } else {}
    sendCoin(coin, contractOrUser(false, disclose(key)), disclose(amount)) as (sent, change)
    when change_isSome write pot := change
  end
end

/-- coin 'coin' is from before the checkpoint -/
#guard_msgs (substring := true) in
noctium_contract SpentAfterElseCheckpoint where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    write pot := coin
    if disclose(flag) then {} else {
      checkpoint
    }
    sendCoin(coin, contractOrUser(false, disclose(key)), disclose(amount)) as (sent, change)
    when change_isSome write pot := change
  end
end

/-- coin 'coin' was discarded -/
#guard_msgs (substring := true) in
noctium_contract SpentAfterThenDiscard where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    write pot := coin
    if disclose(flag) then {
      discard coin
    } else {}
    sendCoin(coin, contractOrUser(false, disclose(key)), disclose(amount)) as (sent, change)
    when change_isSome write pot := change
  end
end

/-- coin 'coin' was discarded -/
#guard_msgs (substring := true) in
noctium_contract SpentAfterElseDiscard where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    write pot := coin
    if disclose(flag) then {} else {
      discard coin
    }
    sendCoin(coin, contractOrUser(false, disclose(key)), disclose(amount)) as (sent, change)
    when change_isSome write pot := change
  end
end

noctium_contract SpentAfterPlainArms where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    write pot := coin
    if disclose(flag) then {
      reset pot
    } else {}
    sendCoin(coin, contractOrUser(false, disclose(key)), disclose(amount)) as (sent, change)
    when change_isSome write pot := change
  end
end

noctium_contract ReceivedAfterArmCheckpoint where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    write pot := coin
    if disclose(flag) then {
      checkpoint
    } else {}
    receiveCoin(disclose(offered), nativeToken()) as other
    sendCoin(other, contractOrUser(false, disclose(key)), disclose(amount)) as (sent, change)
    when change_isSome write pot := change
  end
end

/-- coin 'coin' is from before the checkpoint -/
#guard_msgs (substring := true) in
noctium_contract SpentAfterNestedCheckpoint where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    write pot := coin
    if disclose(flag) then {
      if disclose(flag) then {} else {
        checkpoint
      }
    } else {}
    sendCoin(coin, contractOrUser(false, disclose(key)), disclose(amount)) as (sent, change)
    when change_isSome write pot := change
  end
end

/-- coin 'coin' was discarded -/
#guard_msgs (substring := true) in
noctium_contract SpentAfterNestedDiscard where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    write pot := coin
    if disclose(flag) then {
      if disclose(flag) then {} else {
        discard coin
      }
    } else {}
    sendCoin(coin, contractOrUser(false, disclose(key)), disclose(amount)) as (sent, change)
    when change_isSome write pot := change
  end
end

/-- coin 'coin' is from before the checkpoint -/
#guard_msgs (substring := true) in
noctium_contract SpentAfterBothArmCheckpoints where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    write pot := coin
    if disclose(flag) then {
      checkpoint
    } else {
      checkpoint
    }
    sendCoin(coin, contractOrUser(false, disclose(key)), disclose(amount)) as (sent, change)
    when change_isSome write pot := change
  end
end

noctium_contract SpentInSecondArm where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    write pot := coin
    if disclose(flag) then {
      checkpoint
    } else {
      sendCoin(coin, contractOrUser(false, disclose(key)), disclose(amount)) as (sent, change)
      when change_isSome write pot := change
    }
  end
end

noctium_contract SpentBeforeBothArmCheckpoints where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    sendCoin(coin, contractOrUser(false, disclose(key)), disclose(amount)) as (sent, change)
    when change_isSome write pot := change
    if disclose(flag) then {
      checkpoint
    } else {
      checkpoint
    }
  end
end

noctium_contract OneCoinInEachArm where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    if disclose(flag) then {
      receiveCoin(disclose(offered), nativeToken()) as first
      write pot := first
      checkpoint
    } else {
      receiveCoin(disclose(offered), nativeToken()) as second
      write pot := second
      checkpoint
    }
    receiveCoin(disclose(offered), nativeToken()) as coin
    sendCoin(coin, contractOrUser(false, disclose(key)), disclose(amount)) as (sent, change)
    when change_isSome write pot := change
  end
end

noctium_contract DiscardedInOneArm where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    if disclose(flag) then {
      discard coin
    } else {
      write pot := coin
    }
  end
end

/-- coin 'coin' is from before the checkpoint -/
#guard_msgs (substring := true) in
noctium_contract MergedSecondAfterCheckpoint where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    write pot := coin
    checkpoint
    receiveCoin(disclose(offered), nativeToken()) as other
    mergeCoins(other, coin) as merged
    write pot := merged
  end
end

noctium_contract StateCoinSpentAfterCheckpoint where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    read pot as stored
    checkpoint
    sendCoin(stored, contractOrUser(false, disclose(key)), disclose(amount)) as (sent, change)
    when change_isSome write pot := change
  end
end

/-- coin 'coin' is from before the checkpoint -/
#guard_msgs (substring := true) in
noctium_contract MergedAfterCheckpoint where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    write pot := coin
    checkpoint
    receiveCoin(disclose(offered), nativeToken()) as other
    mergeCoins(coin, other) as merged
    write pot := merged
  end
end

/-- coin 'coin' is not used on every path -/
#guard_msgs (substring := true) in
noctium_contract OnlyCredited where
  cell total : UInt 128

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    write total := coin_value
  end
end

/-- coin 'change' is not used on every path -/
#guard_msgs (substring := true) in
noctium_contract UnusedChange where
  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    sendCoin(coin, contractOrUser(true, disclose(key)), disclose(amount)) as (sent, change)
  end
end

/-- coin 'merged' is not used on every path -/
#guard_msgs (substring := true) in
noctium_contract UnusedMerge where
  cell left : Coin
  cell right : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    read left as a
    read right as b
    mergeCoins(a, b) as merged
  end
end

/-- coin 'coin' is not used on every path -/
#guard_msgs (substring := true) in
noctium_contract UnusedMint where
  entry call uses offers arguments [offered, key, amount, flag] where
    mintCoin(disclose(key), uint(1), disclose(key)) as coin
  end
end

/-- coin 'coin' is not used on every path -/
#guard_msgs (substring := true) in
noctium_contract OneArm where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    if disclose(flag) then {
      write pot := coin
    } else {}
  end
end

/-- coin 'coin' is not used on every path -/
#guard_msgs (substring := true) in
noctium_contract OtherArm where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    if disclose(flag) then {} else {
      write pot := coin
    }
  end
end

/-- coin 'coin' is not used on every path -/
#guard_msgs (substring := true) in
noctium_contract WhenOther where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    when disclose(flag) write pot := coin
  end
end

/-- coin 'coin' is not used on every path -/
#guard_msgs (substring := true) in
noctium_contract LostInsideArm where
  entry call uses offers arguments [offered, key, amount, flag] where
    if disclose(flag) then {
      receiveCoin(disclose(offered), nativeToken()) as coin
    } else {}
  end
end

/-- coin 'coin' is not used on every path -/
#guard_msgs (substring := true) in
noctium_contract LostInsideOtherArm where
  entry call uses offers arguments [offered, key, amount, flag] where
    if disclose(flag) then {} else {
      receiveCoin(disclose(offered), nativeToken()) as coin
    }
  end
end

/-- the contract may not hold coin 'change' -/
#guard_msgs (substring := true) in
noctium_contract ChangeUnderOther where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    sendCoin(coin, contractOrUser(true, disclose(key)), disclose(amount)) as (sent, change)
    when disclose(flag) write pot := change
  end
end

/-- the contract may not hold coin 'change' -/
#guard_msgs (substring := true) in
noctium_contract ChangeAlways where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    sendCoin(coin, contractOrUser(true, disclose(key)), disclose(amount)) as (sent, change)
    write pot := change
  end
end

/-- the contract may not hold coin 'change' -/
#guard_msgs (substring := true) in
noctium_contract ChangeInElse where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    sendCoin(coin, contractOrUser(true, disclose(key)), disclose(amount)) as (sent, change)
    if change_isSome then {
      discard change
    } else {
      write pot := change
    }
  end
end

/-- the contract may not hold coin 'first' -/
#guard_msgs (substring := true) in
noctium_contract OptionalHead where
  cell pot : Coin
  list queue : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    headOrDefault queue as (found, first)
    write pot := first
  end
end

/-- coin 'coin' was discarded -/
#guard_msgs (substring := true) in
noctium_contract UsedAfterDiscard where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    discard coin
    write pot := coin
  end
end

/-- coin 'coin' was discarded -/
#guard_msgs (substring := true) in
noctium_contract ReturnedAfterDiscard where
  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    discard coin
    return coin
  end
end

/-- 'key' is not a Coin -/
#guard_msgs (substring := true) in
noctium_contract DiscardPlain where
  entry call uses offers arguments [offered, key, amount, flag] where
    discard key
  end
end

/-- unknown statement 'forget' -/
#guard_msgs (substring := true) in
noctium_contract OtherWord where
  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    forget coin
  end
end

/-- cannot be merged with itself -/
#guard_msgs (substring := true) in
noctium_contract SelfMerge where
  cell left : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    read left as a
    mergeCoins(a, a) as merged
    write left := merged
  end
end

/-- Read a coin under a condition inside `if` -/
#guard_msgs (substring := true) in
noctium_contract ConditionalRead where
  cell left : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    when disclose(flag) read left as a
  end
end

/-- For raw bytes use contractOrUser -/
#guard_msgs (substring := true) in
noctium_contract RawRecipient where
  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    sendCoin(coin, disclose(key), disclose(amount)) as (sent, change)
    discard change
  end
end

/-- already has an address type -/
#guard_msgs (substring := true) in
noctium_contract TypedRecipient where
  entry call uses offers arguments [offered, key, amount, flag] where
    readSelf as own
    receiveCoin(disclose(offered), nativeToken()) as coin
    sendCoin(coin, contractOrUser(false, own), disclose(amount)) as (sent, change)
    discard change
  end
end

/-- the caller chooses this color, so every color passes -/
#guard_msgs (substring := true) in
noctium_contract CallerColor where
  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), disclose(key)) as coin
    discard coin
  end
end

/-- the caller chooses this color, so every color passes -/
#guard_msgs (substring := true) in
noctium_contract SameColorAsAccepted where
  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(fields(disclose(key), disclose(key), disclose(amount)), disclose(key)) as coin
    discard coin
  end
end

/-- the caller chooses this color, so every color passes -/
#guard_msgs (substring := true) in
noctium_contract CopiedCallerColor where
  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), copyValue(disclose(key))) as coin
    discard coin
  end
end

/-- the caller chooses this color, so every color passes -/
#guard_msgs (substring := true) in
noctium_contract CallerDomain where
  entry call uses offers arguments [offered, key, amount, flag] where
    readSelf as own
    receiveCoin(disclose(offered), tokenType(disclose(key), own)) as coin
    discard coin
  end
end

/-- the caller chooses this color, so every color passes -/
#guard_msgs (substring := true) in
noctium_contract CallerToken where
  entry call uses offers arguments [offered, key, amount, flag] where
    readCaller as (present, isContract, caller, user)
    receiveCoin(disclose(offered), tokenType(bytes32("token"), caller)) as coin
    discard coin
  end
end

/-- the caller chooses this color, so every color passes -/
#guard_msgs (substring := true) in
noctium_contract ReceivedColor where
  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), anyColor) as first
    receiveCoin(fields(disclose(key), first_color, disclose(amount)), first_color) as coin
    discard first
    discard coin
  end
end

noctium_circuit computedColor where
  private offered : OfferedCoin
  private key : Bytes32
  output accepted : Bytes32 := copyValue(disclose(key))
end

/-- the caller chooses this color, so every color passes -/
#guard_msgs (substring := true) in
noctium_contract ComputedColor where
  entry call uses computedColor arguments [offered, key] where
    receiveCoin(disclose(offered), accepted) as coin
    discard coin
  end
end

noctium_contract KnownColors where
  cell accepted : Bytes32
  cell pot : Coin
  tree colors : Bytes32 => struct Accepted { color : Bytes32 }

  entry stored uses offers arguments [offered, key, amount, flag] where
    read accepted as color
    receiveCoin(disclose(offered), color) as coin
    discard coin
  end

  entry listed uses offers arguments [offered, key, amount, flag] where
    read colors[disclose(key)] as listed
    receiveCoin(disclose(offered), listed_color) as coin
    discard coin
  end

  entry minted uses offers arguments [offered, key, amount, flag] where
    readSelf as own
    receiveCoin(disclose(offered), tokenType(bytes32("token"), own)) as coin
    discard coin
  end

  entry held uses offers arguments [offered, key, amount, flag] where
    read pot as before
    receiveCoin(disclose(offered), before_color) as coin
    mergeCoins(before, coin) as merged
    write pot := merged
  end
end

/-- coin 'part' is not used on every path -/
#guard_msgs (substring := true) in
noctium_contract LostPart where
  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    readSelf as own
    sendCoin(coin, own, disclose(amount)) as (part, change)
    discard change
  end
end

/-- coin 'part' is not used on every path -/
#guard_msgs (substring := true) in
noctium_contract LostCopiedPart where
  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    readSelf as own
    sendCoin(coin, copyValue(own), disclose(amount)) as (part, change)
    discard change
  end
end

/-- this is the contract's own address. Use mintCoin -/
#guard_msgs (substring := true) in
noctium_contract MintedToItself where
  entry call uses offers arguments [offered, key, amount, flag] where
    readSelf as own
    mintCoinTo(disclose(key), uint(1), disclose(key), own) as paid
  end
end

/-- coin 'coin' is not used on every path -/
#guard_msgs (substring := true) in
noctium_contract SetMemberIsNoUse where
  set bag : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    member bag[coin] as found
  end
end

/-- coin 'coin' is not used on every path -/
#guard_msgs (substring := true) in
noctium_contract SetRemoveIsNoUse where
  set bag : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    remove bag[coin]
  end
end

/-- the contract may not hold coin 'sent' -/
#guard_msgs (substring := true) in
noctium_contract PaidWithoutQuestion where
  cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    sendCoin(coin, contractOrUser(disclose(flag), disclose(key)), disclose(amount)) as (sent, change)
    discard change
    if sent_isOwn then {
      write pot := sent
    } else {}
    write pot := sent
  end
end

/-- coin 'sent' is not used on every path -/
#guard_msgs (substring := true) in
noctium_contract PaidInOneArm where
  tree coins : Bytes32 => Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    sendCoin(coin, contractOrUser(disclose(flag), disclose(key)), disclose(amount)) as (sent, change)
    discard change
    if disclose(flag) then {
      when sent_isOwn insert coins[disclose(key)] := sent
    } else {}
  end
end

/-- coin 'sent' is not used on every path -/
#guard_msgs (substring := true) in
noctium_contract PaidOnlyAsked where
  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    sendCoin(coin, contractOrUser(disclose(flag), disclose(key)), disclose(amount)) as (sent, change)
    discard change
    assert sent_isOwn, "sent_isOwn must hold"
  end
end

/-- coin 'paid' is not used on every path -/
#guard_msgs (substring := true) in
noctium_contract MintedOnlyAsked where
  entry call uses offers arguments [offered, key, amount, flag] where
    mintCoinTo(disclose(key), uint(1), disclose(key), contractOrUser(disclose(flag), disclose(key))) as paid
    assert paid_isOwn, "paid_isOwn must hold"
  end
end

/-- coin 'sent' is not used on every path -/
#guard_msgs (substring := true) in
noctium_contract PaidOnlyReturned where
  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    sendCoin(coin, contractOrUser(disclose(flag), disclose(key)), disclose(amount)) as (sent, change)
    discard change
    assert sent_isOwn, "sent_isOwn must hold"
    return sent
  end
end

noctium_contract ReturnedCoin where
  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    return coin
  end
end

/-- unknown Noctium value 'offered_value' -/
#guard_msgs (substring := true) in
noctium_circuit readsAnOfferedCoin where
  private offered : OfferedCoin
  output value : UInt 128 := disclose(offered_value)
end

/-- unknown Noctium value 'stored_mtIndex' -/
#guard_msgs (substring := true) in
noctium_contract IndexOfStoredCoin where
  list queue : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    pushFront queue := coin
    head queue as stored
    popFront queue
    pushFront queue := stored
    return index : UInt 64 := stored_mtIndex
  end
end

/-- a constructor cannot store a coin -/
#guard_msgs (substring := true) in
noctium_contract ConstructedCoin where
  cell pot : Coin
  constructor(key : Bytes32, amount : UInt 128) where
    initialize pot := fields(key, key, amount)
  end
end

/-- undisclosed private parameter 'offered_nonce' -/
#guard_msgs (substring := true) in
noctium_contract PrivateOffer where
  tree coins : Bytes32 => Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(offered, nativeToken()) as coin
    insert coins[disclose(key)] := coin
  end
end

/-- undisclosed private parameter 'key' -/
#guard_msgs (substring := true) in
noctium_contract PrivateKey where
  tree coins : Bytes32 => Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    insert coins[key] := coin
  end
end

/-- undisclosed private parameter 'amount' -/
#guard_msgs (substring := true) in
noctium_contract PrivateAmount where
  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    sendCoin(coin, contractOrUser(false, disclose(key)), amount) as (sent, change)
    discard change
  end
end

/-- undisclosed private parameter 'key' -/
#guard_msgs (substring := true) in
noctium_contract PrivateRecipient where
  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    sendCoin(coin, contractOrUser(false, key), disclose(amount)) as (sent, change)
    discard change
  end
end

/-- undisclosed private control from parameter 'flag' -/
#guard_msgs (substring := true) in
noctium_contract PrivateGuard where
  entry call uses offers arguments [offered, key, amount, flag] where
    if flag then {
      receiveCoin(disclose(offered), nativeToken()) as coin
      discard coin
    } else {}
  end
end

/-- Noctium expression type mismatch -/
#guard_msgs (substring := true) in
noctium_contract WrongKey where
  tree coins : UInt 64 => Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    insert coins[disclose(key)] := coin
  end
end

/-- unknown nominal UInt type 'Coin' -/
#guard_msgs (substring := true) in
noctium_contract SealedCoin where
  sealed cell pot : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    write pot := coin
  end
end

/-- duplicate Noctium value 'coin_nonce' -/
#guard_msgs (substring := true) in
noctium_contract UsedName where
  entry call uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    sendCoin(coin, contractOrUser(false, disclose(key)), disclose(amount)) as (coin, change)
    discard change
  end
end

/-- a member of 'bag' is a Coin. Give the name of a coin that the contract holds -/
#guard_msgs (substring := true) in
noctium_contract RawMember where
  set bag : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    member bag[disclose(key)] as present
  end
end

/-- a member of 'bag' is a Coin. Give the name of a coin that the contract holds -/
#guard_msgs (substring := true) in
noctium_contract RawRemoval where
  set bag : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    remove bag[disclose(key)]
  end
end

/-- a member of 'bag' is a Coin. Give the name of a coin that the contract holds -/
#guard_msgs (substring := true) in
noctium_contract RawInsert where
  set bag : Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    insert bag[disclose(key)]
  end
end

/-- a member of 'bags' is a Coin. Give the name of a coin that the contract holds -/
#guard_msgs (substring := true) in
noctium_contract RawNestedMember where
  tree bags : Bytes32 => Set Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    member bags[disclose(key)][disclose(key)] as present
  end
end

/-- a member of 'bags' is a Coin. Give the name of a coin that the contract holds -/
#guard_msgs (substring := true) in
noctium_contract RawNestedRemoval where
  tree bags : Bytes32 => Set Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    remove bags[disclose(key)][disclose(key)]
  end
end

/-- a member of 'bags' is a Coin. Give the name of a coin that the contract holds -/
#guard_msgs (substring := true) in
noctium_contract RawNestedInsert where
  tree bags : Bytes32 => Set Coin

  entry call uses offers arguments [offered, key, amount, flag] where
    insert bags[disclose(key)][disclose(key)]
  end
end

noctium_circuit unsupportedKeys where
  private binary : OpaqueBytes
end

/-- state 'coins' uses a Map or Set key unsupported by the native runtime -/
#guard_msgs (substring := true) in
noctium_contract OrdinaryRecordKeyRefusal where
  tree coins : OpaqueBytes => struct Receipt { amount : UInt 64 }

  entry check uses unsupportedKeys where
    member coins[disclose(binary)] as found
  end
end

private def storing (statement : Helpers.Statement) : Helpers.Program := {
  declarations := [{
    id := ⟨0, 0⟩
    name := "store"
    parameters := [⟨"key", .bytes 32⟩]
    body := [statement, .return none]}]
  exports := [{
    name := "store", target := ⟨0, 0⟩,
    inputs := [{name := "key", ty := .bytes 32, visibility := .public}]}]
}

private def cellHelper := storing (.writeCell "pot" (.bytes 32) (.ref "key"))

private def mapHelper := storing (.writeMap "coins" (.bytes 32) (.bytes 32) (.ref "key") (.ref "key"))

/-- state 'pot' is not a scalar cell -/
#guard_msgs (substring := true) in
noctium_contract HelperWritesCell where
  cell pot : Coin

  entry store from cellHelper entry "store" end
end

/-- state 'pot' is not a scalar cell -/
#guard_msgs (substring := true) in
noctium_contract HelperConstructsCell where
  cell pot : Coin

  constructor from cellHelper entry "store"

  entry call uses offers arguments [offered, key, amount, flag] where
  end
end

/-- ledger map 'coins' type mismatch -/
#guard_msgs (substring := true) in
noctium_contract HelperWritesMap where
  tree coins : Bytes32 => Coin

  entry store from mapHelper entry "store" end
end

/-- ledger map 'coins' type mismatch -/
#guard_msgs (substring := true) in
noctium_contract HelperConstructsMap where
  tree coins : Bytes32 => Coin

  constructor from mapHelper entry "store"

  entry call uses offers arguments [offered, key, amount, flag] where
  end
end

/-- map or set path exceeds the native insertion depth -/
#guard_msgs (substring := true) in
noctium_contract TooDeepMap where
  tree coins : Bool => Bool => Bool => Bool => Bool => Bool => Bool => Bool => Bool => Bool =>
    Bool => Bool => Bool => Bool => Bool => Coin

  entry intoMap uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), anyColor) as coin
    insert coins[disclose(flag)][disclose(flag)][disclose(flag)][disclose(flag)][disclose(flag)]
      [disclose(flag)][disclose(flag)][disclose(flag)][disclose(flag)][disclose(flag)]
      [disclose(flag)][disclose(flag)][disclose(flag)][disclose(flag)][disclose(flag)] := coin
  end
end

/-- record Set path exceeds the native insertion depth -/
#guard_msgs (substring := true) in
noctium_contract TooDeepSet where
  tree bags : Bool => Bool => Bool => Bool => Bool => Bool => Bool => Bool => Bool => Bool =>
    Bool => Bool => Bool => Bool => Set Coin

  entry intoSet uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), anyColor) as coin
    insert bags[disclose(flag)][disclose(flag)][disclose(flag)][disclose(flag)][disclose(flag)]
      [disclose(flag)][disclose(flag)][disclose(flag)][disclose(flag)][disclose(flag)]
      [disclose(flag)][disclose(flag)][disclose(flag)][disclose(flag)][coin]
  end
end

/-- List paths support at most 13 map keys -/
#guard_msgs (substring := true) in
noctium_contract TooDeepList where
  tree queues : Bool => Bool => Bool => Bool => Bool => Bool => Bool => Bool => Bool => Bool =>
    Bool => Bool => Bool => Bool => List Coin

  entry intoList uses offers arguments [offered, key, amount, flag] where
    receiveCoin(disclose(offered), anyColor) as coin
    pushFront queues[disclose(flag)][disclose(flag)][disclose(flag)][disclose(flag)]
      [disclose(flag)][disclose(flag)][disclose(flag)][disclose(flag)][disclose(flag)]
      [disclose(flag)][disclose(flag)][disclose(flag)][disclose(flag)][disclose(flag)] := coin
  end
end

noctium_interface TokenDesk where
  entry color accepts [] yields [color : Bytes32]
end

noctium_interface TokenOffice where
  entry desk accepts [] yields [desk : ContractRef TokenDesk]
end

noctium_circuit deskCall where
  private offered : OfferedCoin
  public desk : ContractRef TokenDesk
  public office : ContractRef TokenOffice
  public pick : Bool
end

set_option hygiene false in
/-- A contract that takes the accepted color from these steps. -/
local macro "desk_color " name:ident " where " steps:nlstatement* " accepts " color:nlexpr " done" :
    command => `(
  noctium_contract $name where
    cell stored : ContractRef TokenDesk
    cell storedOffice : ContractRef TokenOffice
    entry call uses deskCall where
      read stored as own
      read storedOffice as ownOffice
      $steps*
      receiveCoin(disclose(offered), $color) as coin
      discard coin
    end
  end)

/-- the caller chooses this color, so every color passes -/
#guard_msgs (substring := true) in
desk_color CallerDesk where let c := call desk.color() accepts c done

/-- the caller chooses this color, so every color passes -/
#guard_msgs (substring := true) in
desk_color CallerDeskAlias where
  let chosen := disclose(desk)
  let c := call chosen.color()
  let again := c
  accepts disclose(again) done

/-- the caller chooses this color, so every color passes -/
#guard_msgs (substring := true) in
desk_color CallerDeskPartner where
  let answer := call office.desk()
  let partner := disclose(answer)
  let c := call partner.color()
  accepts c done

/-- the caller chooses this color, so every color passes -/
#guard_msgs (substring := true) in
desk_color ChosenDesk where
  let either := select(pick, desk, own)
  let c := call either.color()
  accepts tokenType(c, c) done

/-- the caller chooses this color, so every color passes -/
#guard_msgs (substring := true) in
desk_color CallerDeskChoice where
  let c := call desk.color()
  let d := call own.color()
  accepts ite(pick, c, d) done

/-- the caller chooses this color, so every color passes -/
#guard_msgs (substring := true) in
desk_color CallerDeskMint where
  let c := call desk.color()
  mintUnshieldedTo(c, uint(1), true, c) as minted
  accepts minted done

desk_color StoredDesk where
  let answer := call ownOffice.desk()
  let partner := disclose(answer)
  let c := call partner.color()
  accepts c done

desk_color UnusedCallerDesk where
  let c := call desk.color()
  let d := call own.color()
  accepts d done
