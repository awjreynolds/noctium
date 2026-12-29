import Noctium.Compiler

/-! A named value keeps the address type of its bytes at every width. The bytes can come back as a
recipient through any number of names. A value with no single address type is refused. -/

open scoped Noctium
open Noctium

private def addressCodec (id : String) : Helpers.Wire.Codec := {
  payload := .structure id
  frameBytes := 32
  composites := {structures := [{id, fields := [{name := "bytes", type := .bytes 32}]}]}
}

private def contractAddressWire := addressCodec "Noctium.Midnight.ContractAddress"

private def labelWire : Helpers.Wire.Codec := {
  payload := .structure "Label"
  frameBytes := 2
  composites := {structures := [{id := "Label", fields := [
    {name := "value", type := .scalar (.uint 255)}, {name := "next", type := .scalar (.uint 255)}]}]}
}

noctium_circuit addressNames where
  public pick : Bool
  public color : Bytes32
  public plain : Bytes32
  public low : Bytes 16
end

set_option hygiene false in
/-- A contract that computes a recipient in these steps and spends to it. -/
local macro "spend_named " name:ident " where " steps:nlstatement* " pays " tag:nlexpr
    " to " recipient:nlexpr " done" : command => `(
  noctium_contract $name where
    cell total : Native
    entry spend uses addressNames where
      readCaller as (present, isContract, callerContract, user)
      readSelf as own
      $steps*
      claimUnshieldedCoinSpend(color, 5, true, $tag, $recipient)
    end
  end)

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in spend_named InlineHalves where
  pays false to concatBytes(sliceBytes(own, 0, 16), sliceBytes(own, 16, 32)) done

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in spend_named NamedHalves where
  let first := sliceBytes(own, 0, 16)
  let second := sliceBytes(own, 16, 32)
  pays false to concatBytes(first, second) done

/-- error: claimUnshieldedCoinSpend tag must be false for UserAddress -/
#guard_msgs in spend_named InlinePair where
  pays true to sliceBytes(concatBytes(user, user), 0, 32) done

/-- error: claimUnshieldedCoinSpend tag must be false for UserAddress -/
#guard_msgs in spend_named NamedPair where
  let pair := concatBytes(user, user)
  let again := pair
  pays true to sliceBytes(again, 0, 32) done

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in spend_named NamedFrame where
  let framed := serialize(own, 40)
  pays false to deserialize(Bytes32, framed) done

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in spend_named NamedByte where
  let first := byteAt(own, 0)
  let wider := cast(Native, first)
  pays false to concatBytes(toBytes(wider, 1), sliceBytes(own, 1, 32)) done

/-- error: claimUnshieldedCoinSpend cannot determine one address type for this value -/
#guard_msgs in spend_named InlineNumber where
  pays false to concatBytes(toBytes(fromBytes(UInt 128, sliceBytes(own, 0, 16)), 16),
    sliceBytes(own, 16, 32)) done

/-- error: claimUnshieldedCoinSpend cannot determine one address type for this value -/
#guard_msgs in spend_named NamedNumber where
  let number := fromBytes(UInt 128, sliceBytes(own, 0, 16))
  let rest := sliceBytes(own, 16, 32)
  pays false to concatBytes(toBytes(number, 16), rest) done

/-- error: claimUnshieldedCoinSpend cannot determine one address type for this value -/
#guard_msgs in spend_named NamedNative where
  let number := degradeToNative(own)
  pays false to upgradeFromNative(number) done

/-- error: claimUnshieldedCoinSpend cannot determine one address type for this value -/
#guard_msgs in spend_named ConstantPrefix where
  pays false to sliceBytes(concatBytes(foreignToBytes(secp256k1Base(0)), own), 32, 64) done

/-- error: claimUnshieldedCoinSpend cannot determine one address type for this value -/
#guard_msgs in spend_named NamedChoice where
  let first := select(pick, sliceBytes(own, 0, 16), low)
  pays false to concatBytes(first, sliceBytes(own, 16, 32)) done

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in spend_named NamedCoinField where
  knownCoin(fields(own, color, uint(5))) as coin
  discard coin
  pays false to coin_nonce done

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in spend_named NamedInBranch where
  let first := sliceBytes(own, 0, 16)
  if pick then {
    let second := sliceBytes(own, 16, 32)
    claimUnshieldedCoinSpend(color, 5, true, false, concatBytes(first, second))
  } else { checkpoint }
  pays true to own done

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in spend_named NamedInLoop where
  let first := sliceBytes(own, 0, 16)
  for i in 0 ..< 2 do
    let second := sliceBytes(own, 16, 32)
    claimUnshieldedCoinSpend(color, 5, true, false, concatBytes(first, second))
  end
  pays true to own done

spend_named SameTypeStaysAccepted where
  let first := sliceBytes(own, 0, 16)
  let second := sliceBytes(own, 16, 32)
  pays true to concatBytes(first, second) done

spend_named PlainNamesStayAccepted where
  let pair := concatBytes(plain, plain)
  let number := fromBytes(UInt 128, low)
  let digest := sha512(own)
  let framed := serialize(plain, 40)
  let first := byteAt(plain, 0)
  knownCoin(fields(plain, color, uint(5))) as coin
  discard coin
  claimUnshieldedCoinSpend(color, 5, true, pick, sliceBytes(pair, 0, 32))
  claimUnshieldedCoinSpend(color, 5, true, pick, concatBytes(toBytes(number, 16), low))
  claimUnshieldedCoinSpend(color, 5, true, pick, sliceBytes(digest, 0, 32))
  claimUnshieldedCoinSpend(color, 5, true, pick, deserialize(Bytes32, framed))
  claimUnshieldedCoinSpend(color, 5, true, pick, coin_nonce)
  claimUnshieldedCoinSpend(color, 5, true, pick,
    concatBytes(toBytes(first, 1), sliceBytes(plain, 1, 32)))
  pays pick to concatBytes(low, sliceBytes(own, 16, 32)) done

noctium_circuit wideOutputs where
  public color : Bytes32
  let key : Bytes32 := shieldedBurnKey()
  let lead : UInt 8 := byteAt(key, 0)
  output pair : Bytes 64 := concatBytes(key, color)
  output first : Bytes 16 := sliceBytes(key, 0, 16)
  output rest : Bytes 16 := sliceBytes(key, 16, 32)
  output number : UInt 8 := lead
end

noctium_witness_circuit oneFrame using contractAddressWire where
  private target : Payload contractAddressWire
  public color : Bytes32
  output framed : Bytes 34 := disclose(serialize(encode(contractAddressWire, target), 34))
end

noctium_witness_circuit groupedFrame using contractAddressWire where
  public color : Bytes32
  private target : Payload contractAddressWire
  let encoded := encode(contractAddressWire, target)
  output framed : Bytes 34 := disclose(serialize(encoded, 34))
  output clear : Bytes 16 := sliceBytes(color, 0, 16)
end

noctium_witness_circuit viewedParts using contractAddressWire, labelWire where
  public color : Bytes32
  private target : Payload contractAddressWire
  let encoded := encode(contractAddressWire, target)
  output lead : UInt 8 := disclose(byteAt(encoded, 0))
  output rest : Bytes 31 := disclose(sliceBytes(encoded, 1, 32))
  output marker := disclose(record(Payload labelWire, {
    value := byteAt(encoded, 0), next := byteAt(encoded, 1)}))
  output clear : Bytes 1 := sliceBytes(color, 0, 1)
end

noctium_witness_circuit foldedFrame using contractAddressWire where
  public color : Bytes32
  private target : Payload contractAddressWire
  let encoded := encode(contractAddressWire, target)
  let last := fold(color, [vector(color, encoded)], fun held item => packBytes(..item))
  output framed : Bytes 34 := disclose(serialize(last, 34))
end

set_option hygiene false in
local macro "output_spend " name:ident " from " circuit:ident " pays " tag:nlexpr " to "
    target:nlexpr " done" : command => `(
  noctium_contract $name where
    cell total : Native
    entry spend uses $circuit where
      claimUnshieldedCoinSpend(color, 5, true, $tag, $target)
    end
  end)

/-- error: claimUnshieldedCoinSpend cannot use a ZswapCoinPublicKey recipient -/
#guard_msgs in output_spend WideOutput from wideOutputs pays false to sliceBytes(pair, 0, 32) done

/-- error: claimUnshieldedCoinSpend cannot use a ZswapCoinPublicKey recipient -/
#guard_msgs in output_spend NarrowOutputs from wideOutputs pays false to concatBytes(first, rest) done

/-- error: claimUnshieldedCoinSpend cannot use a ZswapCoinPublicKey recipient -/
#guard_msgs in output_spend NumberOutput from wideOutputs pays false to
  concatBytes(toBytes(number, 1), concatBytes(sliceBytes(first, 1, 16), rest)) done

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in output_spend OneFrame from oneFrame pays false to sliceBytes(framed, 2, 34) done

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in output_spend GroupedFrame from groupedFrame pays false to
  deserialize(Bytes32, framed) done

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in output_spend ViewedParts from viewedParts pays false to
  concatBytes(toBytes(lead, 1), rest) done

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in output_spend ViewedLeaf from viewedParts pays false to
  concatBytes(toBytes(cast(UInt 8, result.marker.value), 1),
    concatBytes(toBytes(cast(UInt 8, result.marker.next), 1), sliceBytes(rest, 1, 31))) done

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in output_spend FoldedFrame from foldedFrame pays false to
  sliceBytes(framed, 2, 34) done

output_spend WideOutputColor from wideOutputs pays false to sliceBytes(pair, 32, 64) done
output_spend OneFrameAsContract from oneFrame pays true to sliceBytes(framed, 2, 34) done
output_spend GroupedClear from groupedFrame pays false to concatBytes(clear, clear) done
output_spend ViewedClear from viewedParts pays false to concatBytes(clear, rest) done

noctium_uint_type RecipientScore := UInt 8

noctium_circuit scoredRecipient where
  public color : Bytes32
  public rest : Bytes 31
  public score : RecipientScore
end

#guard_msgs in noctium_contract ScoredRecipient where
  cell total : Native
  entry spend uses scoredRecipient where
    claimUnshieldedCoinSpend(color, 5, true, false, concatBytes(toBytes(score, 1), rest))
  end
end
