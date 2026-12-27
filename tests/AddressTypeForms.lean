import Noctium.Frontend

/-! An address type follows a value through every expression form that returns the value. A form
that computes new bytes gives raw Bytes32. A value with no single address type is refused.
Compact 0.38.0 refuses each mismatch below too. -/

open scoped Noctium

noctium_circuit addressFormInputs where
  public pick : Bool
  public color : Bytes32
  public plain : Bytes32
end

noctium_contract AddressTypeForms where
  cell total : Native

  entry throughForms uses addressFormInputs where
    readCaller as (present, isContract, contractId, userId)
    readSelf as me
    claimUnshieldedCoinSpend(color, 5, true, true, copyValue(me))
    claimUnshieldedCoinSpend(color, 5, true, true, select(pick, me, contractId))
    claimUnshieldedCoinSpend(color, 5, true, true, ite(pick, disclose(me), copyValue(me)))
    claimUnshieldedCoinSpend(color, 5, true, true, let y := me in y)
    claimUnshieldedCoinSpend(color, 5, true, true, assert(pick, "pick must hold", me))
    claimUnshieldedCoinSpend(color, 5, true, false, copyValue(userId))
    claimUnshieldedCoinSpend(color, 5, true, false, let y := userId in select(pick, y, userId))
    claimUnshieldedCoinSpend(color, 5, true, true, sliceBytes(serialize(me, 34), 2, 34))
    claimUnshieldedCoinSpend(color, 5, true, true, deserialize(Bytes32, serialize(me, 34)))
    claimUnshieldedCoinSpend(color, 5, true, false, deserialize(Bytes32, serialize(userId, 42)))
    claimUnshieldedCoinSpendTo(color, 5, true, publicAddressContract(copyValue(me)))
    claimUnshieldedCoinSpendTo(color, 5, true, publicAddressUser(let y := userId in y))
  end

  entry rawForms uses addressFormInputs where
    readSelf as me
    claimUnshieldedCoinSpend(color, 5, true, pick, plain)
    claimUnshieldedCoinSpend(color, 5, true, pick, select(pick, plain, color))
    claimUnshieldedCoinSpend(color, 5, true, pick, let me := plain in me)
    claimUnshieldedCoinSpend(color, 5, true, pick, persistentHash32(me))
    claimUnshieldedCoinSpend(color, 5, true, pick, bytes32("recipient"))
    claimUnshieldedCoinSpend(color, 5, true, pick, default(Bytes32))
    claimUnshieldedCoinSpend(color, 5, true, pick, deserialize(Bytes32, serialize(plain, 34)))
    claimUnshieldedCoinSpend(color, 5, true, pick, sliceBytes(serialize(pick, 34), 0, 32))
    claimUnshieldedCoinSpend(color, 5, true, pick, sliceBytes(serialize(me, 34), 0, 32))
    claimUnshieldedCoinSpend(color, 5, true, pick, deserialize(Bytes32, serialize(pick, 34)))
    claimUnshieldedCoinSpend(color, 5, true, pick,
      deserialize(Bytes32, serialize(sliceBytes(me, 0, 31), 34)))
  end
end

#guard (AddressTypeForms.validate Noctium.Capabilities.source).isOk

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in
noctium_contract SelfCopyRefused where
  cell total : Native
  entry spend uses addressFormInputs where
    readSelf as me
    claimUnshieldedCoinSpend(color, 5, true, false, copyValue(me))
  end
end

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in
noctium_contract SelfSelectRefused where
  cell total : Native
  entry spend uses addressFormInputs where
    readSelf as me
    claimUnshieldedCoinSpend(color, 5, true, false, select(pick, me, me))
  end
end

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in
noctium_contract SelfIteRefused where
  cell total : Native
  entry spend uses addressFormInputs where
    readSelf as me
    claimUnshieldedCoinSpend(color, 5, true, false, ite(pick, me, me))
  end
end

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in
noctium_contract SelfLetRefused where
  cell total : Native
  entry spend uses addressFormInputs where
    readSelf as me
    claimUnshieldedCoinSpend(color, 5, true, false, let y := me in y)
  end
end

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in
noctium_contract SelfLetShadowRefused where
  cell total : Native
  entry spend uses addressFormInputs where
    readSelf as me
    claimUnshieldedCoinSpend(color, 5, true, false, let plain := me in plain)
  end
end

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in
noctium_contract SelfAssertRefused where
  cell total : Native
  entry spend uses addressFormInputs where
    readSelf as me
    claimUnshieldedCoinSpend(color, 5, true, false, assert(pick, "pick must hold", me))
  end
end

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in
noctium_contract SelfSerializeRefused where
  cell total : Native
  entry spend uses addressFormInputs where
    readSelf as me
    claimUnshieldedCoinSpend(color, 5, true, false, sliceBytes(serialize(me, 34), 2, 34))
  end
end

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in
noctium_contract SelfDeserializeRefused where
  cell total : Native
  entry spend uses addressFormInputs where
    readSelf as me
    claimUnshieldedCoinSpend(color, 5, true, false, deserialize(Bytes32, serialize(me, 34)))
  end
end

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in
noctium_contract SelfFrameRefused where
  cell total : Native
  entry spend uses addressFormInputs where
    readSelf as me
    claimUnshieldedCoinSpend(color, 5, true, false, deserialize(Bytes32, serialize(me, 42)))
  end
end

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in
noctium_contract SelfRejoinedRefused where
  cell total : Native
  entry spend uses addressFormInputs where
    readSelf as me
    claimUnshieldedCoinSpend(color, 5, true, false, deserialize(Bytes 32,
      concatBytes(serialize(sliceBytes(me, 0, 20), 22), sliceBytes(me, 20, 32))))
  end
end

/-- error: claimUnshieldedCoinSpend tag must be false for UserAddress -/
#guard_msgs in
noctium_contract UserCopyRefused where
  cell total : Native
  entry spend uses addressFormInputs where
    readCaller as (present, isContract, contractId, userId)
    claimUnshieldedCoinSpend(color, 5, true, true, copyValue(userId))
  end
end

/-- error: claimUnshieldedCoinSpend tag must be false for UserAddress -/
#guard_msgs in
noctium_contract UserSelectRefused where
  cell total : Native
  entry spend uses addressFormInputs where
    readCaller as (present, isContract, contractId, userId)
    claimUnshieldedCoinSpend(color, 5, true, true, select(pick, userId, userId))
  end
end

/-- error: claimUnshieldedCoinSpend tag must be false for UserAddress -/
#guard_msgs in
noctium_contract UserIteRefused where
  cell total : Native
  entry spend uses addressFormInputs where
    readCaller as (present, isContract, contractId, userId)
    claimUnshieldedCoinSpend(color, 5, true, true, ite(pick, userId, userId))
  end
end

/-- error: claimUnshieldedCoinSpend tag must be false for UserAddress -/
#guard_msgs in
noctium_contract UserLetRefused where
  cell total : Native
  entry spend uses addressFormInputs where
    readCaller as (present, isContract, contractId, userId)
    claimUnshieldedCoinSpend(color, 5, true, true, let y := userId in y)
  end
end

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in
noctium_contract CallerCopyRefused where
  cell total : Native
  entry spend uses addressFormInputs where
    readCaller as (present, isContract, contractId, userId)
    claimUnshieldedCoinSpend(color, 5, true, false, copyValue(contractId))
  end
end

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in
noctium_contract CallerSelectRefused where
  cell total : Native
  entry spend uses addressFormInputs where
    readCaller as (present, isContract, contractId, userId)
    claimUnshieldedCoinSpend(color, 5, true, false, select(pick, contractId, contractId))
  end
end

/-- error: claimUnshieldedCoinSpend cannot determine one address type for this value -/
#guard_msgs in
noctium_contract MixedSelectRefused where
  cell total : Native
  entry spend uses addressFormInputs where
    readCaller as (present, isContract, contractId, userId)
    claimUnshieldedCoinSpend(color, 5, true, true, select(pick, contractId, userId))
  end
end

/-- error: claimUnshieldedCoinSpend cannot determine one address type for this value -/
#guard_msgs in
noctium_contract MixedIteRefused where
  cell total : Native
  entry spend uses addressFormInputs where
    readCaller as (present, isContract, contractId, userId)
    claimUnshieldedCoinSpend(color, 5, true, true, ite(pick, contractId, userId))
  end
end

/-- error: claimUnshieldedCoinSpend cannot determine one address type for this value -/
#guard_msgs in
noctium_contract RawSelectRefused where
  cell total : Native
  entry spend uses addressFormInputs where
    readCaller as (present, isContract, contractId, userId)
    claimUnshieldedCoinSpend(color, 5, true, true, select(pick, plain, contractId))
  end
end

/-- error: claimUnshieldedCoinSpend cannot determine one address type for this value -/
#guard_msgs in
noctium_contract RawIteRefused where
  cell total : Native
  entry spend uses addressFormInputs where
    readCaller as (present, isContract, contractId, userId)
    claimUnshieldedCoinSpend(color, 5, true, true, ite(pick, userId, plain))
  end
end

/-- error: claimUnshieldedCoinSpend cannot determine one address type for this value -/
#guard_msgs in
noctium_contract MixedLetRefused where
  cell total : Native
  entry spend uses addressFormInputs where
    readCaller as (present, isContract, contractId, userId)
    claimUnshieldedCoinSpend(color, 5, true, true, let y := select(pick, contractId, userId) in y)
  end
end

/--
error: Noctium expression type mismatch. Expected Bytes32, found Native.
help: Supply a Bytes32 value. For a map key, match the type before =>.
-/
#guard_msgs in
noctium_contract ByteOfNumberRefused where
  cell total : Native
  entry spend uses addressFormInputs where
    readCaller as (present, isContract, contractId, userId)
    claimUnshieldedCoinSpend(color, 5, true, true, fromBytes(Native, plain))
  end
end

/-- error: claimUnshieldedCoinSpend cannot determine one address type for this value -/
#guard_msgs in
noctium_contract MixedMintRefused where
  cell total : Native
  entry spend uses addressFormInputs where
    readCaller as (present, isContract, contractId, userId)
    mintUnshieldedTo(color, 5, true, select(pick, contractId, userId)) as minted
  end
end

/-- error: PublicAddress.contract cannot determine one address type for this value -/
#guard_msgs in
noctium_contract MixedToRefused where
  cell total : Native
  entry spend uses addressFormInputs where
    readCaller as (present, isContract, contractId, userId)
    claimUnshieldedCoinSpendTo(color, 5, true, publicAddressContract(select(pick, contractId, userId)))
  end
end

/-- error: PublicAddress.user requires a nominal UserAddress value -/
#guard_msgs in
noctium_contract RawToRefused where
  cell total : Native
  entry spend uses addressFormInputs where
    readSelf as me
    claimUnshieldedCoinSpendTo(color, 5, true, publicAddressUser(copyValue(plain)))
  end
end

/-- error: a UserAddress cannot hold a shielded coin. Use the user's ZswapCoinPublicKey -/
#guard_msgs in
noctium_contract CoinToUserAddressRefused where
  entry spend uses addressFormInputs where
    readCaller as (present, isContract, contractId, userId)
    receiveCoin(fields(plain, color, uint(5)), anyColor) as coin
    sendCoin(coin, copyValue(userId), uint(5)) as (sent, change)
    discard change
  end
end

/-- error: a coin recipient cannot determine one address type for this value -/
#guard_msgs in
noctium_contract CoinToMixedAddressRefused where
  entry spend uses addressFormInputs where
    readCaller as (present, isContract, contractId, userId)
    receiveCoin(fields(plain, color, uint(5)), anyColor) as coin
    sendCoin(coin, select(pick, contractId, userId), uint(5)) as (sent, change)
    discard change
  end
end
