-- SPDX-License-Identifier: MIT
-- Copyright (c) 2025 Zeppelin Group Ltd
-- Adapted from OpenZeppelin Compact Contracts, ConfidentialFungibleToken.
-- Reference: f85f1a23685c6bbedfc8c2589ae3aa128aff7c46.
import Noctium.Frontend

open scoped Noctium

namespace OpenZeppelinPort

noctium_witness freshSeed() : Bytes32
noctium_witness plaintextBalance(c1 : JubjubPoint, c2 : JubjubPoint) : UInt 248

noctium_private_state Wallet where
  cell accountSecret : Bytes32
  cell encryptionSecret : Bytes32
end

noctium_witness_circuit registerAccount where
  read private Wallet.accountSecret as accountSecret
  read private Wallet.encryptionSecret as encryptionSecret
  public accountId : Bytes32
  public pk : JubjubPoint
  let identity : JubjubPoint := jubjubFromCoordinates(0, 1)
  let derivedAccountId : Bytes32 := persistentHash32(accountSecret)
  let encryptionScalar : JubjubScalar := reduceToJubjubScalar(degradeToNative(
    persistentHashVector32([bytes32("ElGamal:secretToScalar"), encryptionSecret])))
  let derivedPk : JubjubPoint := jubjubMulGenerator(encryptionScalar)
  assert eq(accountId, derivedAccountId), "accountId does not match derivedAccountId"
  assert eq(pk, derivedPk), "pk does not match derivedPk"
  assert eq(eq(derivedPk, identity), false), "derivedPk is the identity"
  output result.keyX : Native := disclose(jubjubX(derivedPk))
  output result.keyY : Native := disclose(jubjubY(derivedPk))
end

noctium_witness_circuit creditPending expose checkedCircuit where
  private recipient : Bytes32
  private value : UInt 128
  public recipientPk : JubjubPoint
  public previousC1X : Native
  public previousC1Y : Native
  public previousC2X : Native
  public previousC2Y : Native
  public epoch : UInt 64
  let seed : Bytes32 := witness freshSeed()
  let key : JubjubPoint := recipientPk
  let previousC1 : JubjubPoint := jubjubFromCoordinates(previousC1X, previousC1Y)
  let previousC2 : JubjubPoint := jubjubFromCoordinates(previousC2X, previousC2Y)
  let valueField : Native := cast(Native, value)
  let valuePoint : JubjubPoint := jubjubMulGenerator(reduceToJubjubScalar(valueField))
  let countHash : Bytes32 := persistentHashNative(cast(Native, epoch))
  let balanceR : JubjubScalar := reduceToJubjubScalar(degradeToNative(
    persistentHashVector32([seed, bytes32("credit_balance"), recipient, countHash])))
  let memoR : JubjubScalar := reduceToJubjubScalar(degradeToNative(
    persistentHashVector32([seed, bytes32("credit_memo"), recipient, countHash])))
  assert eq(eq(jubjubScalarToNative(balanceR), 0), false), "balanceR must be nonzero"
  assert eq(eq(jubjubScalarToNative(memoR), 0), false), "memoR must be nonzero"
  assert eq(eq(recipient, bytes32("")), false), "empty recipient"
  let nextC1 : JubjubPoint := jubjubAdd(previousC1, jubjubMulGenerator(balanceR))
  let nextC2 : JubjubPoint := jubjubAdd(
    jubjubAdd(previousC2, valuePoint), jubjubMul(key, balanceR))
  let ephemeral : JubjubPoint := jubjubMulGenerator(memoR)
  let shared : JubjubPoint := jubjubMul(key, memoR)
  let memoDigest : Bytes32 := persistentHashPoint(shared)
  let memoMask : Native := degradeToNative(persistentHashVector32([
    memoDigest, bytes32("OZ_CFT_ecdh_memo_v1")]))
  let memoValue : Native := add(valueField, memoMask)
  output result.nextC1X : Native := disclose(jubjubX(nextC1))
  output result.nextC1Y : Native := disclose(jubjubY(nextC1))
  output result.nextC2X : Native := disclose(jubjubX(nextC2))
  output result.nextC2Y : Native := disclose(jubjubY(nextC2))
  output result.memoX : Native := disclose(jubjubX(ephemeral))
  output result.memoY : Native := disclose(jubjubY(ephemeral))
  output result.memoAmount : Native := disclose(memoValue)
end

noctium_witness_circuit sweepPending where
  read private Wallet.accountSecret as accountSecret
  read private Wallet.encryptionSecret as encryptionSecret
  public accountId : Bytes32
  public balanceC1X : Native
  public balanceC1Y : Native
  public balanceC2X : Native
  public balanceC2Y : Native
  public pendingC1X : Native
  public pendingC1Y : Native
  public pendingC2X : Native
  public pendingC2Y : Native
  let identity : JubjubPoint := jubjubFromCoordinates(0, 1)
  let derivedAccountId : Bytes32 := persistentHash32(accountSecret)
  let encryptionScalar : JubjubScalar := reduceToJubjubScalar(degradeToNative(
    persistentHashVector32([bytes32("ElGamal:secretToScalar"), encryptionSecret])))
  let derivedPk : JubjubPoint := jubjubMulGenerator(encryptionScalar)
  let balanceC1 : JubjubPoint := jubjubFromCoordinates(balanceC1X, balanceC1Y)
  let balanceC2 : JubjubPoint := jubjubFromCoordinates(balanceC2X, balanceC2Y)
  let pendingC1 : JubjubPoint := jubjubFromCoordinates(pendingC1X, pendingC1Y)
  let pendingC2 : JubjubPoint := jubjubFromCoordinates(pendingC2X, pendingC2Y)
  let nextC1 : JubjubPoint := jubjubAdd(balanceC1, pendingC1)
  let nextC2 : JubjubPoint := jubjubAdd(balanceC2, pendingC2)
  assert eq(accountId, derivedAccountId), "accountId does not match derivedAccountId"
  assert eq(eq(derivedPk, identity), false), "derivedPk is the identity"
  output result.keyX : Native := disclose(jubjubX(derivedPk))
  output result.keyY : Native := disclose(jubjubY(derivedPk))
  output result.nextC1X : Native := disclose(jubjubX(nextC1))
  output result.nextC1Y : Native := disclose(jubjubY(nextC1))
  output result.nextC2X : Native := disclose(jubjubX(nextC2))
  output result.nextC2Y : Native := disclose(jubjubY(nextC2))
end

noctium_witness_circuit transferValue expose checkedCircuit where
  read private Wallet.accountSecret as accountSecret
  read private Wallet.encryptionSecret as encryptionSecret
  public accountId : Bytes32
  public recipient : Bytes32
  private value : UInt 128
  public recipientPk : JubjubPoint
  public balanceC1X : Native
  public balanceC1Y : Native
  public balanceC2X : Native
  public balanceC2Y : Native
  public pendingC1X : Native
  public pendingC1Y : Native
  public pendingC2X : Native
  public pendingC2Y : Native
  public epoch : UInt 64
  let seed : Bytes32 := witness freshSeed()
  let plaintext : UInt 248 := witness plaintextBalance(
    jubjubFromCoordinates(balanceC1X, balanceC1Y),
    jubjubFromCoordinates(balanceC2X, balanceC2Y))
  let identity : JubjubPoint := jubjubFromCoordinates(0, 1)
  let derivedAccountId : Bytes32 := persistentHash32(accountSecret)
  let encryptionScalar : JubjubScalar := reduceToJubjubScalar(degradeToNative(
    persistentHashVector32([bytes32("ElGamal:secretToScalar"), encryptionSecret])))
  let ownerPk : JubjubPoint := jubjubMulGenerator(encryptionScalar)
  let ownerC1 : JubjubPoint := jubjubFromCoordinates(balanceC1X, balanceC1Y)
  let ownerC2 : JubjubPoint := jubjubFromCoordinates(balanceC2X, balanceC2Y)
  let recipientC1 : JubjubPoint := jubjubFromCoordinates(pendingC1X, pendingC1Y)
  let recipientC2 : JubjubPoint := jubjubFromCoordinates(pendingC2X, pendingC2Y)
  let valueField : Native := cast(Native, value)
  let remaining : UInt 248 := sub(plaintext, cast(UInt 248, value))
  let valuePoint : JubjubPoint := jubjubMulGenerator(reduceToJubjubScalar(valueField))
  let debitHash : Bytes32 := persistentHashVector32([
    seed, bytes32("debit_balance")])
  let debitR : JubjubScalar := reduceToJubjubScalar(degradeToNative(debitHash))
  assert eq(eq(jubjubScalarToNative(debitR), 0), false), "debitR must be nonzero"
  let nextOwnerC1 : JubjubPoint := jubjubAdd(ownerC1, jubjubNeg(jubjubMulGenerator(debitR)))
  let nextOwnerC2 : JubjubPoint := jubjubAdd(ownerC2,
    jubjubNeg(jubjubAdd(valuePoint, jubjubMul(ownerPk, debitR))))
  let recovered : JubjubPoint := jubjubAdd(nextOwnerC2,
    jubjubNeg(jubjubMul(nextOwnerC1, encryptionScalar)))
  let remainingPoint : JubjubPoint := jubjubMulGenerator(
    reduceToJubjubScalar(cast(Native, remaining)))
  let countHash : Bytes32 := persistentHashNative(cast(Native, epoch))
  let creditR : JubjubScalar := reduceToJubjubScalar(degradeToNative(
    persistentHashVector32([seed, bytes32("credit_balance"), recipient, countHash])))
  assert eq(eq(jubjubScalarToNative(creditR), 0), false), "creditR must be nonzero"
  let nextRecipientC1 : JubjubPoint := jubjubAdd(
    recipientC1, jubjubMulGenerator(creditR))
  let nextRecipientC2 : JubjubPoint := jubjubAdd(
    jubjubAdd(recipientC2, valuePoint), jubjubMul(recipientPk, creditR))
  let memoR : JubjubScalar := reduceToJubjubScalar(degradeToNative(
    persistentHashVector32([seed, bytes32("credit_memo"), recipient, countHash])))
  assert eq(eq(jubjubScalarToNative(memoR), 0), false), "memoR must be nonzero"
  let ephemeral : JubjubPoint := jubjubMulGenerator(memoR)
  let shared : JubjubPoint := jubjubMul(recipientPk, memoR)
  let memoDigest : Bytes32 := persistentHashPoint(shared)
  let memoMask : Native := degradeToNative(persistentHashVector32([
    memoDigest, bytes32("OZ_CFT_ecdh_memo_v1")]))
  let memoValue : Native := add(valueField, memoMask)
  assert eq(accountId, derivedAccountId), "accountId does not match derivedAccountId"
  assert eq(eq(ownerPk, identity), false), "ownerPk is the identity"
  assert eq(eq(recipientPk, identity), false), "recipientPk is the identity"
  assert eq(jubjubAdd(ownerC2,
    jubjubNeg(jubjubMul(ownerC1, encryptionScalar))),
    jubjubMulGenerator(reduceToJubjubScalar(cast(Native, plaintext)))), "encrypted balance does not match the opening"
  assert eq(recovered, remainingPoint), "recovered does not match remainingPoint"
  assert eq(eq(recipient, bytes32("")), false), "empty recipient"
  output result.ownerKeyX : Native := disclose(jubjubX(ownerPk))
  output result.ownerKeyY : Native := disclose(jubjubY(ownerPk))
  output result.nextOwnerC1X : Native := disclose(jubjubX(nextOwnerC1))
  output result.nextOwnerC1Y : Native := disclose(jubjubY(nextOwnerC1))
  output result.nextOwnerC2X : Native := disclose(jubjubX(nextOwnerC2))
  output result.nextOwnerC2Y : Native := disclose(jubjubY(nextOwnerC2))
  output result.nextRecipientC1X : Native := disclose(jubjubX(nextRecipientC1))
  output result.nextRecipientC1Y : Native := disclose(jubjubY(nextRecipientC1))
  output result.nextRecipientC2X : Native := disclose(jubjubX(nextRecipientC2))
  output result.nextRecipientC2Y : Native := disclose(jubjubY(nextRecipientC2))
  output result.memoX : Native := disclose(jubjubX(ephemeral))
  output result.memoY : Native := disclose(jubjubY(ephemeral))
  output result.memoAmount : Native := disclose(memoValue)
end

noctium_witness_circuit debitBalance expose checkedCircuit where
  read private Wallet.accountSecret as accountSecret
  read private Wallet.encryptionSecret as encryptionSecret
  public accountId : Bytes32
  private value : UInt 128
  public balanceC1X : Native
  public balanceC1Y : Native
  public balanceC2X : Native
  public balanceC2Y : Native
  let seed : Bytes32 := witness freshSeed()
  let plaintext : UInt 248 := witness plaintextBalance(
    jubjubFromCoordinates(balanceC1X, balanceC1Y),
    jubjubFromCoordinates(balanceC2X, balanceC2Y))
  let identity : JubjubPoint := jubjubFromCoordinates(0, 1)
  let derivedAccountId : Bytes32 := persistentHash32(accountSecret)
  let encryptionScalar : JubjubScalar := reduceToJubjubScalar(degradeToNative(
    persistentHashVector32([bytes32("ElGamal:secretToScalar"), encryptionSecret])))
  let ownerPk : JubjubPoint := jubjubMulGenerator(encryptionScalar)
  let ownerC1 : JubjubPoint := jubjubFromCoordinates(balanceC1X, balanceC1Y)
  let ownerC2 : JubjubPoint := jubjubFromCoordinates(balanceC2X, balanceC2Y)
  let remaining : UInt 248 := sub(plaintext, cast(UInt 248, value))
  let valueField : Native := cast(Native, value)
  let valuePoint : JubjubPoint := jubjubMulGenerator(reduceToJubjubScalar(valueField))
  let debitHash : Bytes32 := persistentHashVector32([
    seed, bytes32("debit_balance")])
  let debitR : JubjubScalar := reduceToJubjubScalar(degradeToNative(debitHash))
  let nextC1 : JubjubPoint := jubjubAdd(ownerC1, jubjubNeg(jubjubMulGenerator(debitR)))
  let nextC2 : JubjubPoint := jubjubAdd(ownerC2,
    jubjubNeg(jubjubAdd(valuePoint, jubjubMul(ownerPk, debitR))))
  let recovered : JubjubPoint := jubjubAdd(nextC2,
    jubjubNeg(jubjubMul(nextC1, encryptionScalar)))
  let remainingPoint : JubjubPoint := jubjubMulGenerator(
    reduceToJubjubScalar(cast(Native, remaining)))
  assert eq(accountId, derivedAccountId), "accountId does not match derivedAccountId"
  assert eq(eq(ownerPk, identity), false), "ownerPk is the identity"
  assert eq(eq(jubjubScalarToNative(debitR), 0), false), "debitR must be nonzero"
  assert eq(jubjubAdd(ownerC2,
    jubjubNeg(jubjubMul(ownerC1, encryptionScalar))),
    jubjubMulGenerator(reduceToJubjubScalar(cast(Native, plaintext)))), "encrypted balance does not match the opening"
  assert eq(recovered, remainingPoint), "recovered does not match remainingPoint"
  output result.keyX : Native := disclose(jubjubX(ownerPk))
  output result.keyY : Native := disclose(jubjubY(ownerPk))
  output result.nextC1X : Native := disclose(jubjubX(nextC1))
  output result.nextC1Y : Native := disclose(jubjubY(nextC1))
  output result.nextC2X : Native := disclose(jubjubX(nextC2))
  output result.nextC2Y : Native := disclose(jubjubY(nextC2))
end

noctium_witness_circuit approveEscrow expose checkedCircuit where
  read private Wallet.accountSecret as accountSecret
  read private Wallet.encryptionSecret as encryptionSecret
  public accountId : Bytes32
  public spender : Bytes32
  private value : UInt 128
  public spenderPk : JubjubPoint
  public balanceC1 : JubjubPoint
  public balanceC2 : JubjubPoint
  public previousOwnerC1 : JubjubPoint
  public previousOwnerC2 : JubjubPoint
  let identity : JubjubPoint := jubjubFromCoordinates(0, 1)
  let derivedAccountId : Bytes32 := persistentHash32(accountSecret)
  let encryptionScalar : JubjubScalar := reduceToJubjubScalar(degradeToNative(
    persistentHashVector32([bytes32("ElGamal:secretToScalar"), encryptionSecret])))
  let ownerPk : JubjubPoint := jubjubMulGenerator(encryptionScalar)
  let refundedC1 : JubjubPoint := jubjubAdd(balanceC1, previousOwnerC1)
  let refundedC2 : JubjubPoint := jubjubAdd(balanceC2, previousOwnerC2)
  let plaintext : UInt 248 := witness plaintextBalance(refundedC1, refundedC2)
  let remaining : UInt 248 := sub(plaintext, cast(UInt 248, value))
  let valueField : Native := cast(Native, value)
  let valuePoint : JubjubPoint := jubjubMulGenerator(reduceToJubjubScalar(valueField))
  let seed : Bytes32 := witness freshSeed()
  let debitR : JubjubScalar := reduceToJubjubScalar(degradeToNative(
    persistentHashVector32([seed, bytes32("approve_debit")])))
  let spenderR : JubjubScalar := reduceToJubjubScalar(degradeToNative(
    persistentHashVector32([seed, bytes32("approve_spender_ct")])))
  let ownerR : JubjubScalar := reduceToJubjubScalar(degradeToNative(
    persistentHashVector32([seed, bytes32("approve_owner_ct")])))
  let ownerMemoR : JubjubScalar := reduceToJubjubScalar(degradeToNative(
    persistentHashVector32([seed, bytes32("approve_owner_memo")])))
  assert eq(eq(jubjubScalarToNative(debitR), 0), false), "debitR must be nonzero"
  assert eq(eq(jubjubScalarToNative(spenderR), 0), false), "spenderR must be nonzero"
  assert eq(eq(jubjubScalarToNative(ownerR), 0), false), "ownerR must be nonzero"
  assert eq(eq(jubjubScalarToNative(ownerMemoR), 0), false), "ownerMemoR must be nonzero"
  let newBalanceC1 : JubjubPoint := jubjubAdd(
    refundedC1, jubjubNeg(jubjubMulGenerator(debitR)))
  let newBalanceC2 : JubjubPoint := jubjubAdd(refundedC2,
    jubjubNeg(jubjubAdd(valuePoint, jubjubMul(ownerPk, debitR))))
  let recovered : JubjubPoint := jubjubAdd(newBalanceC2,
    jubjubNeg(jubjubMul(newBalanceC1, encryptionScalar)))
  let remainingPoint : JubjubPoint := jubjubMulGenerator(
    reduceToJubjubScalar(cast(Native, remaining)))
  let spenderC1 : JubjubPoint := jubjubMulGenerator(spenderR)
  let spenderC2 : JubjubPoint := jubjubAdd(
    valuePoint, jubjubMul(spenderPk, spenderR))
  let ownerC1 : JubjubPoint := jubjubMulGenerator(ownerR)
  let ownerC2 : JubjubPoint := jubjubAdd(valuePoint, jubjubMul(ownerPk, ownerR))
  let ownerMemoEphemeral : JubjubPoint := jubjubMulGenerator(ownerMemoR)
  let ownerMemoShared : JubjubPoint := jubjubMul(ownerPk, ownerMemoR)
  let ownerMemoDigest : Bytes32 := persistentHashPoint(ownerMemoShared)
  let ownerMemoMask : Native := degradeToNative(persistentHashVector32([
    ownerMemoDigest, bytes32("OZ_CFT_escrow_owner_v1")]))
  let ownerMemoCiphertext : Native := add(valueField, ownerMemoMask)
  assert eq(accountId, derivedAccountId), "accountId does not match derivedAccountId"
  assert eq(eq(ownerPk, identity), false), "ownerPk is the identity"
  assert eq(eq(spenderPk, identity), false), "spenderPk is the identity"
  assert eq(jubjubAdd(refundedC2,
    jubjubNeg(jubjubMul(refundedC1, encryptionScalar))),
    jubjubMulGenerator(reduceToJubjubScalar(cast(Native, plaintext)))), "encrypted balance does not match the opening"
  assert eq(recovered, remainingPoint), "recovered does not match remainingPoint"
  output result.ownerKeyX : Native := disclose(jubjubX(ownerPk))
  output result.ownerKeyY : Native := disclose(jubjubY(ownerPk))
  output result.nextBalanceC1X : Native := disclose(jubjubX(newBalanceC1))
  output result.nextBalanceC1Y : Native := disclose(jubjubY(newBalanceC1))
  output result.nextBalanceC2X : Native := disclose(jubjubX(newBalanceC2))
  output result.nextBalanceC2Y : Native := disclose(jubjubY(newBalanceC2))
  output result.spenderCtC1X : Native := disclose(jubjubX(spenderC1))
  output result.spenderCtC1Y : Native := disclose(jubjubY(spenderC1))
  output result.spenderCtC2X : Native := disclose(jubjubX(spenderC2))
  output result.spenderCtC2Y : Native := disclose(jubjubY(spenderC2))
  output result.ownerCtC1X : Native := disclose(jubjubX(ownerC1))
  output result.ownerCtC1Y : Native := disclose(jubjubY(ownerC1))
  output result.ownerCtC2X : Native := disclose(jubjubX(ownerC2))
  output result.ownerCtC2Y : Native := disclose(jubjubY(ownerC2))
  output result.ownerMemoEphemeralX : Native := disclose(jubjubX(ownerMemoEphemeral))
  output result.ownerMemoEphemeralY : Native := disclose(jubjubY(ownerMemoEphemeral))
  output result.ownerMemoAmount : Native := disclose(ownerMemoCiphertext)
end

noctium_circuit allowanceView where
  public owner : Bytes32
  public spender : Bytes32
end

noctium_witness_circuit transferFromEscrow where
  read private Wallet.accountSecret as accountSecret
  read private Wallet.encryptionSecret as encryptionSecret
  public fromAddress : Bytes32
  public spenderId : Bytes32
  public to : Bytes32
  private value : UInt 128
  public ownerPk : JubjubPoint
  public spenderC1 : JubjubPoint
  public spenderC2 : JubjubPoint
  public ownerC1 : JubjubPoint
  public ownerC2 : JubjubPoint
  public spendEpoch : UInt 64
  public recipientPk : JubjubPoint
  public pendingC1 : JubjubPoint
  public pendingC2 : JubjubPoint
  public creditEpoch : UInt 64
  let derivedSpenderId : Bytes32 := persistentHash32(accountSecret)
  let encryptionScalar : JubjubScalar := reduceToJubjubScalar(degradeToNative(
    persistentHashVector32([bytes32("ElGamal:secretToScalar"), encryptionSecret])))
  let derivedSpenderPk : JubjubPoint := jubjubMulGenerator(encryptionScalar)
  assert eq(spenderId, derivedSpenderId), "spenderId does not match derivedSpenderId"
  let plaintextWide : UInt 248 := witness plaintextBalance(spenderC1, spenderC2)
  let escrowAmount : UInt 128 := cast(UInt 128, plaintextWide)
  assert eq(jubjubAdd(spenderC2,
    jubjubNeg(jubjubMul(spenderC1, encryptionScalar))),
    jubjubMulGenerator(reduceToJubjubScalar(cast(Native, escrowAmount)))), "encrypted balance does not match the opening"
  let spendSeed : Bytes32 := witness freshSeed()
  let remaining : UInt 128 := sub(escrowAmount, value)
  let valueField : Native := cast(Native, value)
  let valuePoint : JubjubPoint := jubjubMulGenerator(reduceToJubjubScalar(valueField))
  let spendEpochBytes : Bytes32 := toBytes32(cast(Native, spendEpoch))
  let spenderR : JubjubScalar := reduceToJubjubScalar(degradeToNative(
    persistentHashVector32([spendSeed, bytes32("spend_escrow_spender"), fromAddress,
      spenderId, spendEpochBytes])))
  let ownerR : JubjubScalar := reduceToJubjubScalar(degradeToNative(
    persistentHashVector32([spendSeed, bytes32("spend_escrow_owner"), fromAddress,
      spenderId, spendEpochBytes])))
  let ownerMemoR : JubjubScalar := reduceToJubjubScalar(degradeToNative(
    persistentHashVector32([spendSeed, bytes32("spend_owner_memo"), fromAddress,
      spenderId, spendEpochBytes])))
  let nextSpenderC1 : JubjubPoint := jubjubAdd(
    spenderC1, jubjubNeg(jubjubMulGenerator(spenderR)))
  let nextSpenderC2 : JubjubPoint := jubjubAdd(spenderC2,
    jubjubNeg(jubjubAdd(valuePoint, jubjubMul(derivedSpenderPk, spenderR))))
  let nextOwnerC1 : JubjubPoint := jubjubAdd(
    ownerC1, jubjubNeg(jubjubMulGenerator(ownerR)))
  let nextOwnerC2 : JubjubPoint := jubjubAdd(ownerC2,
    jubjubNeg(jubjubAdd(valuePoint, jubjubMul(ownerPk, ownerR))))
  let ownerMemoEphemeral : JubjubPoint := jubjubMulGenerator(ownerMemoR)
  let ownerMemoShared : JubjubPoint := jubjubMul(ownerPk, ownerMemoR)
  let ownerMemoDigest : Bytes32 := persistentHashPoint(ownerMemoShared)
  let ownerMemoMask : Native := degradeToNative(persistentHashVector32([
    ownerMemoDigest, bytes32("OZ_CFT_escrow_owner_v1")]))
  let ownerMemoCiphertext : Native := add(cast(Native, remaining), ownerMemoMask)
  let spendRecovered : JubjubPoint := jubjubAdd(nextSpenderC2,
    jubjubNeg(jubjubMul(nextSpenderC1, encryptionScalar)))
  let remainingPoint : JubjubPoint := jubjubMulGenerator(
    reduceToJubjubScalar(cast(Native, remaining)))
  let creditSeed : Bytes32 := witness freshSeed()
  let creditCountHash : Bytes32 := persistentHashNative(cast(Native, creditEpoch))
  let creditR : JubjubScalar := reduceToJubjubScalar(degradeToNative(
    persistentHashVector32([creditSeed, bytes32("credit_balance"), to, creditCountHash])))
  let creditMemoR : JubjubScalar := reduceToJubjubScalar(degradeToNative(
    persistentHashVector32([creditSeed, bytes32("credit_memo"), to, creditCountHash])))
  let nextPendingC1 : JubjubPoint := jubjubAdd(pendingC1, jubjubMulGenerator(creditR))
  let nextPendingC2 : JubjubPoint := jubjubAdd(
    jubjubAdd(pendingC2, valuePoint), jubjubMul(recipientPk, creditR))
  let creditMemoEphemeral : JubjubPoint := jubjubMulGenerator(creditMemoR)
  let creditMemoShared : JubjubPoint := jubjubMul(recipientPk, creditMemoR)
  let creditMemoDigest : Bytes32 := persistentHashPoint(creditMemoShared)
  let creditMemoMask : Native := degradeToNative(persistentHashVector32([
    creditMemoDigest, bytes32("OZ_CFT_ecdh_memo_v1")]))
  let creditMemoCiphertext : Native := add(valueField, creditMemoMask)
  assert eq(spendRecovered, remainingPoint), "spendRecovered does not match remainingPoint"
  output result.spenderKeyX : Native := disclose(jubjubX(derivedSpenderPk))
  output result.spenderKeyY : Native := disclose(jubjubY(derivedSpenderPk))
  output result.nextSpenderC1X : Native := disclose(jubjubX(nextSpenderC1))
  output result.nextSpenderC1Y : Native := disclose(jubjubY(nextSpenderC1))
  output result.nextSpenderC2X : Native := disclose(jubjubX(nextSpenderC2))
  output result.nextSpenderC2Y : Native := disclose(jubjubY(nextSpenderC2))
  output result.nextOwnerC1X : Native := disclose(jubjubX(nextOwnerC1))
  output result.nextOwnerC1Y : Native := disclose(jubjubY(nextOwnerC1))
  output result.nextOwnerC2X : Native := disclose(jubjubX(nextOwnerC2))
  output result.nextOwnerC2Y : Native := disclose(jubjubY(nextOwnerC2))
  output result.ownerMemoEphemeralX : Native := disclose(jubjubX(ownerMemoEphemeral))
  output result.ownerMemoEphemeralY : Native := disclose(jubjubY(ownerMemoEphemeral))
  output result.ownerMemoAmount : Native := disclose(ownerMemoCiphertext)
  output result.nextPendingC1X : Native := disclose(jubjubX(nextPendingC1))
  output result.nextPendingC1Y : Native := disclose(jubjubY(nextPendingC1))
  output result.nextPendingC2X : Native := disclose(jubjubX(nextPendingC2))
  output result.nextPendingC2Y : Native := disclose(jubjubY(nextPendingC2))
  output result.memoX : Native := disclose(jubjubX(creditMemoEphemeral))
  output result.memoY : Native := disclose(jubjubY(creditMemoEphemeral))
  output result.memoAmount : Native := disclose(creditMemoCiphertext)
end

noctium_witness_circuit burnFromEscrow expose checkedCircuit where
  read private Wallet.accountSecret as accountSecret
  read private Wallet.encryptionSecret as encryptionSecret
  public fromAddress : Bytes32
  public spenderId : Bytes32
  private value : UInt 128
  public ownerPk : JubjubPoint
  public spenderC1 : JubjubPoint
  public spenderC2 : JubjubPoint
  public ownerC1 : JubjubPoint
  public ownerC2 : JubjubPoint
  public spendEpoch : UInt 64
  let derivedSpenderId : Bytes32 := persistentHash32(accountSecret)
  let encryptionScalar : JubjubScalar := reduceToJubjubScalar(degradeToNative(
    persistentHashVector32([bytes32("ElGamal:secretToScalar"), encryptionSecret])))
  let derivedSpenderPk : JubjubPoint := jubjubMulGenerator(encryptionScalar)
  assert eq(spenderId, derivedSpenderId), "spenderId does not match derivedSpenderId"
  let plaintextWide : UInt 248 := witness plaintextBalance(spenderC1, spenderC2)
  let escrowAmount : UInt 128 := cast(UInt 128, plaintextWide)
  assert eq(jubjubAdd(spenderC2,
    jubjubNeg(jubjubMul(spenderC1, encryptionScalar))),
    jubjubMulGenerator(reduceToJubjubScalar(cast(Native, escrowAmount)))), "encrypted balance does not match the opening"
  let spendSeed : Bytes32 := witness freshSeed()
  let remaining : UInt 128 := sub(escrowAmount, value)
  let valueField : Native := cast(Native, value)
  let valuePoint : JubjubPoint := jubjubMulGenerator(reduceToJubjubScalar(valueField))
  let spendEpochBytes : Bytes32 := toBytes32(cast(Native, spendEpoch))
  let spenderR : JubjubScalar := reduceToJubjubScalar(degradeToNative(
    persistentHashVector32([spendSeed, bytes32("spend_escrow_spender"), fromAddress,
      spenderId, spendEpochBytes])))
  let ownerR : JubjubScalar := reduceToJubjubScalar(degradeToNative(
    persistentHashVector32([spendSeed, bytes32("spend_escrow_owner"), fromAddress,
      spenderId, spendEpochBytes])))
  let ownerMemoR : JubjubScalar := reduceToJubjubScalar(degradeToNative(
    persistentHashVector32([spendSeed, bytes32("spend_owner_memo"), fromAddress,
      spenderId, spendEpochBytes])))
  let nextSpenderC1 : JubjubPoint := jubjubAdd(
    spenderC1, jubjubNeg(jubjubMulGenerator(spenderR)))
  let nextSpenderC2 : JubjubPoint := jubjubAdd(spenderC2,
    jubjubNeg(jubjubAdd(valuePoint, jubjubMul(derivedSpenderPk, spenderR))))
  let nextOwnerC1 : JubjubPoint := jubjubAdd(
    ownerC1, jubjubNeg(jubjubMulGenerator(ownerR)))
  let nextOwnerC2 : JubjubPoint := jubjubAdd(ownerC2,
    jubjubNeg(jubjubAdd(valuePoint, jubjubMul(ownerPk, ownerR))))
  let ownerMemoEphemeral : JubjubPoint := jubjubMulGenerator(ownerMemoR)
  let ownerMemoShared : JubjubPoint := jubjubMul(ownerPk, ownerMemoR)
  let ownerMemoDigest : Bytes32 := persistentHashPoint(ownerMemoShared)
  let ownerMemoMask : Native := degradeToNative(persistentHashVector32([
    ownerMemoDigest, bytes32("OZ_CFT_escrow_owner_v1")]))
  let ownerMemoCiphertext : Native := add(cast(Native, remaining), ownerMemoMask)
  let spendRecovered : JubjubPoint := jubjubAdd(nextSpenderC2,
    jubjubNeg(jubjubMul(nextSpenderC1, encryptionScalar)))
  let remainingPoint : JubjubPoint := jubjubMulGenerator(
    reduceToJubjubScalar(cast(Native, remaining)))
  assert eq(spendRecovered, remainingPoint), "spendRecovered does not match remainingPoint"
  output result.spenderKeyX : Native := disclose(jubjubX(derivedSpenderPk))
  output result.spenderKeyY : Native := disclose(jubjubY(derivedSpenderPk))
  output result.nextSpenderC1X : Native := disclose(jubjubX(nextSpenderC1))
  output result.nextSpenderC1Y : Native := disclose(jubjubY(nextSpenderC1))
  output result.nextSpenderC2X : Native := disclose(jubjubX(nextSpenderC2))
  output result.nextSpenderC2Y : Native := disclose(jubjubY(nextSpenderC2))
  output result.nextOwnerC1X : Native := disclose(jubjubX(nextOwnerC1))
  output result.nextOwnerC1Y : Native := disclose(jubjubY(nextOwnerC1))
  output result.nextOwnerC2X : Native := disclose(jubjubX(nextOwnerC2))
  output result.nextOwnerC2Y : Native := disclose(jubjubY(nextOwnerC2))
  output result.ownerMemoEphemeralX : Native := disclose(jubjubX(ownerMemoEphemeral))
  output result.ownerMemoEphemeralY : Native := disclose(jubjubY(ownerMemoEphemeral))
  output result.ownerMemoAmount : Native := disclose(ownerMemoCiphertext)
end

noctium_witness_circuit clearMemoInput expose checkedCircuit where
  read private Wallet.accountSecret as accountSecret
  read private Wallet.encryptionSecret as encryptionSecret
  public accountId : Bytes32
  public expectedEpoch : UInt 64
  let derivedAccountId : Bytes32 := persistentHash32(accountSecret)
  let encryptionScalar : JubjubScalar := reduceToJubjubScalar(degradeToNative(
    persistentHashVector32([bytes32("ElGamal:secretToScalar"), encryptionSecret])))
  let derivedPk : JubjubPoint := jubjubMulGenerator(encryptionScalar)
  assert eq(accountId, derivedAccountId), "accountId does not match derivedAccountId"
  output result.keyX : Native := disclose(jubjubX(derivedPk))
  output result.keyY : Native := disclose(jubjubY(derivedPk))
end

noctium_circuit accountView where
  public account : Bytes32
end

noctium_circuit noViewInputs where
end

noctium_circuit accountSecretInput where
  private secret : Bytes32
end

noctium_contract ConfidentialToken where
  tree encryptionKeys : Bytes32 => struct JubjubKey {
    x : Native
    y : Native
  }
  tree balances : Bytes32 => struct SpendableCiphertext {
    c1x : Native
    c1y : Native
    c2x : Native
    c2y : Native
  }
  tree pending : Bytes32 => struct PendingCiphertext {
    c1x : Native
    c1y : Native
    c2x : Native
    c2y : Native
  }
  tree memos : Bytes32 => List struct Memo {
    ephemeralX : Native
    ephemeralY : Native
    amount : Native
  }
  tree creditEpochs : Bytes32 => Counter
  cell initialized : Bool
  cell totalSupply : UInt 128
  tree escrow : Bytes32 => Bytes32 => struct EscrowEntry {
    spenderCtC1X : Native
    spenderCtC1Y : Native
    spenderCtC2X : Native
    spenderCtC2Y : Native
    ownerCtC1X : Native
    ownerCtC1Y : Native
    ownerCtC2X : Native
    ownerCtC2Y : Native
    ownerMemoEphemeralX : Native
    ownerMemoEphemeralY : Native
    ownerMemoAmount : Native
  }
  tree escrowSpendEpochs : Bytes32 => Bytes32 => Counter
  sealed cell name : OpaqueString
  sealed cell symbol : OpaqueString
  sealed cell decimals : UInt 8

  constructor(name_ : OpaqueString, symbol_ : OpaqueString, decimals_ : UInt 8) where
    initialize name := name_
    initialize symbol := symbol_
    initialize decimals := decimals_
    initialize initialized := true
  end

  entry registerWithKey uses registerAccount where
    read initialized as isInitialized
    assert eq(isInitialized, true), "token is uninitialized"
    member encryptionKeys[disclose(accountId)] as alreadyRegistered
    assert eq(alreadyRegistered, false), "account already registered"
    insert encryptionKeys[disclose(accountId)] := fields(result.keyX, result.keyY)
    insert balances[disclose(accountId)] := fields(0, 1, 0, 1)
    insert pending[disclose(accountId)] := fields(0, 1, 0, 1)
    return caller : Bytes32 := accountId
  end

  entry mint uses creditPending arguments [recipient, value] where
    read initialized as isInitialized
    assert eq(isInitialized, true), "token is uninitialized"
    member encryptionKeys[disclose(recipient)] as registered
    assert eq(registered, true), "account is unregistered"
    read encryptionKeys[disclose(recipient)] as recipientKey
    assert eq(recipientKey_x, jubjubX(recipientPk)), "recipientKey_x coordinate mismatch"
    assert eq(recipientKey_y, jubjubY(recipientPk)), "recipientKey_y coordinate mismatch"
    read pending[disclose(recipient)] as previousPending
    assert eq(previousPending_c1x, previousC1X), "previousPending_c1x does not match previousC1X"
    assert eq(previousPending_c1y, previousC1Y), "previousPending_c1y does not match previousC1Y"
    assert eq(previousPending_c2x, previousC2X), "previousPending_c2x does not match previousC2X"
    assert eq(previousPending_c2y, previousC2Y), "previousPending_c2y does not match previousC2Y"
    member memos[disclose(recipient)] as memoListPresent
    if eq(memoListPresent, false) then {
      reset memos[disclose(recipient)]
    } else {
    }
    member creditEpochs[disclose(recipient)] as epochPresent
    if eq(epochPresent, false) then {
      reset creditEpochs[disclose(recipient)]
    } else {
    }
    increment creditEpochs[disclose(recipient)] by 1
    read creditEpochs[disclose(recipient)] as actualEpoch
    assert eq(actualEpoch, epoch), "epoch changed"
    pushFront memos[disclose(recipient)] := fields(
      result.memoX, result.memoY, result.memoAmount)
    write pending[disclose(recipient)] := fields(
      result.nextC1X, result.nextC1Y, result.nextC2X, result.nextC2Y)
    read totalSupply as oldSupply
    write totalSupply := disclose(cast(UInt 128, add(oldSupply, value)))
  end

  entry sweep uses sweepPending where
    read initialized as isInitialized
    assert eq(isInitialized, true), "token is uninitialized"
    member encryptionKeys[disclose(accountId)] as registered
    assert eq(registered, true), "account is unregistered"
    read encryptionKeys[disclose(accountId)] as storedKey
    assert eq(storedKey_x, result.keyX), "storedKey_x does not match result.keyX"
    assert eq(storedKey_y, result.keyY), "storedKey_y does not match result.keyY"
    read balances[disclose(accountId)] as oldBalance
    assert eq(oldBalance_c1x, balanceC1X), "oldBalance_c1x does not match balanceC1X"
    assert eq(oldBalance_c1y, balanceC1Y), "oldBalance_c1y does not match balanceC1Y"
    assert eq(oldBalance_c2x, balanceC2X), "oldBalance_c2x does not match balanceC2X"
    assert eq(oldBalance_c2y, balanceC2Y), "oldBalance_c2y does not match balanceC2Y"
    read pending[disclose(accountId)] as oldPending
    assert eq(oldPending_c1x, pendingC1X), "oldPending_c1x does not match pendingC1X"
    assert eq(oldPending_c1y, pendingC1Y), "oldPending_c1y does not match pendingC1Y"
    assert eq(oldPending_c2x, pendingC2X), "oldPending_c2x does not match pendingC2X"
    assert eq(oldPending_c2y, pendingC2Y), "oldPending_c2y does not match pendingC2Y"
    write balances[disclose(accountId)] := fields(
      result.nextC1X, result.nextC1Y, result.nextC2X, result.nextC2Y)
    write pending[disclose(accountId)] := fields(0, 1, 0, 1)
    return caller : Bytes32 := accountId
  end

  entry transfer uses transferValue where
    read initialized as isInitialized
    assert eq(isInitialized, true), "token is uninitialized"
    member encryptionKeys[disclose(accountId)] as senderRegistered
    assert eq(senderRegistered, true), "senderRegistered must be true"
    member encryptionKeys[disclose(recipient)] as recipientRegistered
    assert eq(recipientRegistered, true), "recipientRegistered must be true"
    assert eq(eq(accountId, recipient), false), "recipient must differ from sender"
    read encryptionKeys[disclose(accountId)] as senderKey
    assert eq(senderKey_x, result.ownerKeyX), "senderKey_x does not match result.ownerKeyX"
    assert eq(senderKey_y, result.ownerKeyY), "senderKey_y does not match result.ownerKeyY"
    read encryptionKeys[disclose(recipient)] as recipientKey
    assert eq(recipientKey_x, jubjubX(recipientPk)), "recipientKey_x coordinate mismatch"
    assert eq(recipientKey_y, jubjubY(recipientPk)), "recipientKey_y coordinate mismatch"
    read balances[disclose(accountId)] as oldBalance
    assert eq(oldBalance_c1x, balanceC1X), "oldBalance_c1x does not match balanceC1X"
    assert eq(oldBalance_c1y, balanceC1Y), "oldBalance_c1y does not match balanceC1Y"
    assert eq(oldBalance_c2x, balanceC2X), "oldBalance_c2x does not match balanceC2X"
    assert eq(oldBalance_c2y, balanceC2Y), "oldBalance_c2y does not match balanceC2Y"
    read pending[disclose(recipient)] as oldPending
    assert eq(oldPending_c1x, pendingC1X), "oldPending_c1x does not match pendingC1X"
    assert eq(oldPending_c1y, pendingC1Y), "oldPending_c1y does not match pendingC1Y"
    assert eq(oldPending_c2x, pendingC2X), "oldPending_c2x does not match pendingC2X"
    assert eq(oldPending_c2y, pendingC2Y), "oldPending_c2y does not match pendingC2Y"
    member memos[disclose(recipient)] as memoListPresent
    if eq(memoListPresent, false) then {
      reset memos[disclose(recipient)]
    } else {
    }
    member creditEpochs[disclose(recipient)] as epochPresent
    if eq(epochPresent, false) then {
      reset creditEpochs[disclose(recipient)]
    } else {
    }
    increment creditEpochs[disclose(recipient)] by 1
    read creditEpochs[disclose(recipient)] as actualEpoch
    assert eq(actualEpoch, epoch), "epoch changed"
    write balances[disclose(accountId)] := fields(
      result.nextOwnerC1X, result.nextOwnerC1Y,
      result.nextOwnerC2X, result.nextOwnerC2Y)
    write pending[disclose(recipient)] := fields(
      result.nextRecipientC1X, result.nextRecipientC1Y,
      result.nextRecipientC2X, result.nextRecipientC2Y)
    pushFront memos[disclose(recipient)] := fields(
      result.memoX, result.memoY, result.memoAmount)
    return caller : Bytes32 := accountId
  end

  entry _move uses transferValue where
    read initialized as isInitialized
    assert eq(isInitialized, true), "token is uninitialized"
    member encryptionKeys[disclose(accountId)] as senderRegistered
    assert eq(senderRegistered, true), "senderRegistered must be true"
    member encryptionKeys[disclose(recipient)] as recipientRegistered
    assert eq(recipientRegistered, true), "recipientRegistered must be true"
    read encryptionKeys[disclose(accountId)] as senderKey
    assert eq(senderKey_x, result.ownerKeyX), "senderKey_x does not match result.ownerKeyX"
    assert eq(senderKey_y, result.ownerKeyY), "senderKey_y does not match result.ownerKeyY"
    read encryptionKeys[disclose(recipient)] as recipientKey
    assert eq(recipientKey_x, jubjubX(recipientPk)), "recipientKey_x coordinate mismatch"
    assert eq(recipientKey_y, jubjubY(recipientPk)), "recipientKey_y coordinate mismatch"
    read balances[disclose(accountId)] as oldBalance
    assert eq(oldBalance_c1x, balanceC1X), "oldBalance_c1x does not match balanceC1X"
    assert eq(oldBalance_c1y, balanceC1Y), "oldBalance_c1y does not match balanceC1Y"
    assert eq(oldBalance_c2x, balanceC2X), "oldBalance_c2x does not match balanceC2X"
    assert eq(oldBalance_c2y, balanceC2Y), "oldBalance_c2y does not match balanceC2Y"
    read pending[disclose(recipient)] as oldPending
    assert eq(oldPending_c1x, pendingC1X), "oldPending_c1x does not match pendingC1X"
    assert eq(oldPending_c1y, pendingC1Y), "oldPending_c1y does not match pendingC1Y"
    assert eq(oldPending_c2x, pendingC2X), "oldPending_c2x does not match pendingC2X"
    assert eq(oldPending_c2y, pendingC2Y), "oldPending_c2y does not match pendingC2Y"
    member memos[disclose(recipient)] as memoListPresent
    if eq(memoListPresent, false) then {
      reset memos[disclose(recipient)]
    } else {
    }
    member creditEpochs[disclose(recipient)] as epochPresent
    if eq(epochPresent, false) then {
      reset creditEpochs[disclose(recipient)]
    } else {
    }
    increment creditEpochs[disclose(recipient)] by 1
    read creditEpochs[disclose(recipient)] as actualEpoch
    assert eq(actualEpoch, epoch), "epoch changed"
    write balances[disclose(accountId)] := fields(
      result.nextOwnerC1X, result.nextOwnerC1Y,
      result.nextOwnerC2X, result.nextOwnerC2Y)
    write pending[disclose(recipient)] := fields(
      result.nextRecipientC1X, result.nextRecipientC1Y,
      result.nextRecipientC2X, result.nextRecipientC2Y)
    pushFront memos[disclose(recipient)] := fields(
      result.memoX, result.memoY, result.memoAmount)
    return caller : Bytes32 := accountId
  end

  entry burn uses debitBalance where
    read initialized as isInitialized
    assert eq(isInitialized, true), "token is uninitialized"
    member encryptionKeys[disclose(accountId)] as registered
    assert eq(registered, true), "account is unregistered"
    read encryptionKeys[disclose(accountId)] as senderKey
    assert eq(senderKey_x, result.keyX), "senderKey_x does not match result.keyX"
    assert eq(senderKey_y, result.keyY), "senderKey_y does not match result.keyY"
    read balances[disclose(accountId)] as oldBalance
    assert eq(oldBalance_c1x, balanceC1X), "oldBalance_c1x does not match balanceC1X"
    assert eq(oldBalance_c1y, balanceC1Y), "oldBalance_c1y does not match balanceC1Y"
    assert eq(oldBalance_c2x, balanceC2X), "oldBalance_c2x does not match balanceC2X"
    assert eq(oldBalance_c2y, balanceC2Y), "oldBalance_c2y does not match balanceC2Y"
    read totalSupply as oldSupply
    write balances[disclose(accountId)] := fields(
      result.nextC1X, result.nextC1Y, result.nextC2X, result.nextC2Y)
    write totalSupply := disclose(sub(oldSupply, value))
    return caller : Bytes32 := accountId
  end

  entry clearMemos uses clearMemoInput where
    read initialized as isInitialized
    assert eq(isInitialized, true), "token is uninitialized"
    member encryptionKeys[disclose(accountId)] as registered
    assert eq(registered, true), "account is unregistered"
    read encryptionKeys[disclose(accountId)] as storedKey
    assert eq(storedKey_x, result.keyX), "storedKey_x does not match result.keyX"
    assert eq(storedKey_y, result.keyY), "storedKey_y does not match result.keyY"
    member memos[disclose(accountId)] as memoListPresent
    assert eq(memoListPresent, true), "memoListPresent must be true"
    read creditEpochs[disclose(accountId)] as actualEpoch
    assert eq(actualEpoch, expectedEpoch), "actualEpoch does not match expectedEpoch"
    reset memos[disclose(accountId)]
  end

  entry totalSupply uses noViewInputs where
    read totalSupply as currentSupply
    return supply : UInt 128 := currentSupply
  end

  entry isRegistered uses accountView where
    member encryptionKeys[disclose(account)] as registered
    return value : Bool := registered
  end

  entry balanceOf uses accountView where
    read initialized as isInitialized
    assert eq(isInitialized, true), "token is uninitialized"
    member balances[disclose(account)] as balancePresent
    when eq(balancePresent, true) read balances[disclose(account)] as currentBalance
    return c1 : JubjubPoint := jubjubFromCoordinates(
      select(balancePresent, currentBalance_c1x, 0),
      select(balancePresent, currentBalance_c1y, 1))
    return c2 : JubjubPoint := jubjubFromCoordinates(
      select(balancePresent, currentBalance_c2x, 0),
      select(balancePresent, currentBalance_c2y, 1))
  end

  entry pendingOf uses accountView where
    read initialized as isInitialized
    assert eq(isInitialized, true), "token is uninitialized"
    member pending[disclose(account)] as pendingPresent
    when eq(pendingPresent, true) read pending[disclose(account)] as currentPending
    return c1 : JubjubPoint := jubjubFromCoordinates(
      select(pendingPresent, currentPending_c1x, 0),
      select(pendingPresent, currentPending_c1y, 1))
    return c2 : JubjubPoint := jubjubFromCoordinates(
      select(pendingPresent, currentPending_c2x, 0),
      select(pendingPresent, currentPending_c2y, 1))
  end

  entry computeAccountId uses accountSecretInput where
    return accountId : Bytes32 := disclose(persistentHash32(secret))
  end

  -- Reapproval first refunds the previous owner ciphertext into the spendable
  -- balance.  The old escrow record is then replaced with the new allowance.
  entry approve uses approveEscrow where
    read initialized as isInitialized
    assert eq(isInitialized, true), "token is uninitialized"
    assert eq(eq(spender, bytes32("")), false), "empty spender"
    assert eq(eq(spender, accountId), false), "spender must differ from owner"
    member encryptionKeys[disclose(accountId)] as ownerRegistered
    assert eq(ownerRegistered, true), "ownerRegistered must be true"
    member encryptionKeys[disclose(spender)] as spenderRegistered
    assert eq(spenderRegistered, true), "spenderRegistered must be true"
    read encryptionKeys[disclose(accountId)] as storedOwnerKey
    assert eq(storedOwnerKey_x, result.ownerKeyX), "storedOwnerKey_x does not match result.ownerKeyX"
    assert eq(storedOwnerKey_y, result.ownerKeyY), "storedOwnerKey_y does not match result.ownerKeyY"
    read encryptionKeys[disclose(spender)] as storedSpenderKey
    assert eq(storedSpenderKey_x, jubjubX(spenderPk)), "storedSpenderKey_x coordinate mismatch"
    assert eq(storedSpenderKey_y, jubjubY(spenderPk)), "storedSpenderKey_y coordinate mismatch"
    read balances[disclose(accountId)] as oldBalance
    assert eq(oldBalance_c1x, jubjubX(balanceC1)), "oldBalance_c1x coordinate mismatch"
    assert eq(oldBalance_c1y, jubjubY(balanceC1)), "oldBalance_c1y coordinate mismatch"
    assert eq(oldBalance_c2x, jubjubX(balanceC2)), "oldBalance_c2x coordinate mismatch"
    assert eq(oldBalance_c2y, jubjubY(balanceC2)), "oldBalance_c2y coordinate mismatch"
    member escrow[disclose(accountId)] as ownerEscrowPresent
    if eq(ownerEscrowPresent, false) then {
      insert escrow[disclose(accountId)] := emptyMap
    } else {
    }
    member escrow[disclose(accountId)][disclose(spender)] as storedAllowancePresent
    when eq(storedAllowancePresent, true)
      read escrow[disclose(accountId)][disclose(spender)] as previousEscrow
    assert eq(jubjubX(previousOwnerC1), select(storedAllowancePresent, previousEscrow_ownerCtC1X, 0)), "previous allowance ciphertext mismatch"
    assert eq(jubjubY(previousOwnerC1), select(storedAllowancePresent, previousEscrow_ownerCtC1Y, 1)), "previous allowance ciphertext mismatch"
    assert eq(jubjubX(previousOwnerC2), select(storedAllowancePresent, previousEscrow_ownerCtC2X, 0)), "previous allowance ciphertext mismatch"
    assert eq(jubjubY(previousOwnerC2), select(storedAllowancePresent, previousEscrow_ownerCtC2Y, 1)), "previous allowance ciphertext mismatch"
    remove escrow[disclose(accountId)][disclose(spender)]
    write balances[disclose(accountId)] := fields(
      result.nextBalanceC1X, result.nextBalanceC1Y,
      result.nextBalanceC2X, result.nextBalanceC2Y)
    insert escrow[disclose(accountId)][disclose(spender)] := fields(
      result.spenderCtC1X, result.spenderCtC1Y,
      result.spenderCtC2X, result.spenderCtC2Y,
      result.ownerCtC1X, result.ownerCtC1Y,
      result.ownerCtC2X, result.ownerCtC2Y,
      result.ownerMemoEphemeralX, result.ownerMemoEphemeralY,
      result.ownerMemoAmount)
    return caller : Bytes32 := accountId
  end

  entry allowance uses allowanceView where
    member escrow[disclose(owner)] as ownerPresent
    when eq(ownerPresent, true) member escrow[disclose(owner)][disclose(spender)] as allowancePresent
    when eq(allowancePresent, true)
      read escrow[disclose(owner)][disclose(spender)] as currentAllowance
    return spenderC1 : JubjubPoint := jubjubFromCoordinates(
      select(allowancePresent, currentAllowance_spenderCtC1X, 0),
      select(allowancePresent, currentAllowance_spenderCtC1Y, 1))
    return spenderC2 : JubjubPoint := jubjubFromCoordinates(
      select(allowancePresent, currentAllowance_spenderCtC2X, 0),
      select(allowancePresent, currentAllowance_spenderCtC2Y, 1))
    return ownerC1 : JubjubPoint := jubjubFromCoordinates(
      select(allowancePresent, currentAllowance_ownerCtC1X, 0),
      select(allowancePresent, currentAllowance_ownerCtC1Y, 1))
    return ownerC2 : JubjubPoint := jubjubFromCoordinates(
      select(allowancePresent, currentAllowance_ownerCtC2X, 0),
      select(allowancePresent, currentAllowance_ownerCtC2Y, 1))
    return ownerMemoEphemeral : JubjubPoint := jubjubFromCoordinates(
      select(allowancePresent, currentAllowance_ownerMemoEphemeralX, 0),
      select(allowancePresent, currentAllowance_ownerMemoEphemeralY, 1))
    return ownerMemoAmount : Native := select(
      allowancePresent, currentAllowance_ownerMemoAmount, 0)
  end

  -- A delegated spend updates both escrow copies and the owner's remaining
  -- allowance memo. Incoming value stays in the recipient's pending pool.
  entry transferFrom uses transferFromEscrow where
    read initialized as isInitialized
    assert eq(isInitialized, true), "token is uninitialized"
    assert eq(eq(to, bytes32("")), false), "empty recipient"
    member encryptionKeys[disclose(fromAddress)] as ownerRegistered
    assert eq(ownerRegistered, true), "ownerRegistered must be true"
    member encryptionKeys[disclose(spenderId)] as spenderRegistered
    assert eq(spenderRegistered, true), "spenderRegistered must be true"
    read encryptionKeys[disclose(spenderId)] as storedSpenderKey
    assert eq(storedSpenderKey_x, result.spenderKeyX), "storedSpenderKey_x does not match result.spenderKeyX"
    assert eq(storedSpenderKey_y, result.spenderKeyY), "storedSpenderKey_y does not match result.spenderKeyY"
    read encryptionKeys[disclose(fromAddress)] as storedOwnerKey
    assert eq(storedOwnerKey_x, jubjubX(ownerPk)), "storedOwnerKey_x coordinate mismatch"
    assert eq(storedOwnerKey_y, jubjubY(ownerPk)), "storedOwnerKey_y coordinate mismatch"
    member escrow[disclose(fromAddress)] as ownerEscrowPresent
    assert eq(ownerEscrowPresent, true), "ownerEscrowPresent must be true"
    member escrow[disclose(fromAddress)][disclose(spenderId)] as escrowPresent
    assert eq(escrowPresent, true), "escrowPresent must be true"
    read escrow[disclose(fromAddress)][disclose(spenderId)] as oldEscrow
    assert eq(oldEscrow_spenderCtC1X, jubjubX(spenderC1)), "oldEscrow_spenderCtC1X coordinate mismatch"
    assert eq(oldEscrow_spenderCtC1Y, jubjubY(spenderC1)), "oldEscrow_spenderCtC1Y coordinate mismatch"
    assert eq(oldEscrow_spenderCtC2X, jubjubX(spenderC2)), "oldEscrow_spenderCtC2X coordinate mismatch"
    assert eq(oldEscrow_spenderCtC2Y, jubjubY(spenderC2)), "oldEscrow_spenderCtC2Y coordinate mismatch"
    assert eq(oldEscrow_ownerCtC1X, jubjubX(ownerC1)), "oldEscrow_ownerCtC1X coordinate mismatch"
    assert eq(oldEscrow_ownerCtC1Y, jubjubY(ownerC1)), "oldEscrow_ownerCtC1Y coordinate mismatch"
    assert eq(oldEscrow_ownerCtC2X, jubjubX(ownerC2)), "oldEscrow_ownerCtC2X coordinate mismatch"
    assert eq(oldEscrow_ownerCtC2Y, jubjubY(ownerC2)), "oldEscrow_ownerCtC2Y coordinate mismatch"
    member escrowSpendEpochs[disclose(fromAddress)] as spendEpochOwnerPresent
    if eq(spendEpochOwnerPresent, false) then {
      insert escrowSpendEpochs[disclose(fromAddress)] := emptyMap
    } else {
    }
    member escrowSpendEpochs[disclose(fromAddress)][disclose(spenderId)] as spendEpochPresent
    if eq(spendEpochPresent, false) then {
      reset escrowSpendEpochs[disclose(fromAddress)][disclose(spenderId)]
    } else {
    }
    increment escrowSpendEpochs[disclose(fromAddress)][disclose(spenderId)] by 1
    read escrowSpendEpochs[disclose(fromAddress)][disclose(spenderId)] as actualSpendEpoch
    assert eq(actualSpendEpoch, spendEpoch), "actualSpendEpoch does not match spendEpoch"
    write escrow[disclose(fromAddress)][disclose(spenderId)] := fields(
      result.nextSpenderC1X, result.nextSpenderC1Y,
      result.nextSpenderC2X, result.nextSpenderC2Y,
      result.nextOwnerC1X, result.nextOwnerC1Y,
      result.nextOwnerC2X, result.nextOwnerC2Y,
      result.ownerMemoEphemeralX, result.ownerMemoEphemeralY,
      result.ownerMemoAmount)
    member encryptionKeys[disclose(to)] as recipientRegistered
    assert eq(recipientRegistered, true), "recipientRegistered must be true"
    read encryptionKeys[disclose(to)] as storedRecipientKey
    assert eq(storedRecipientKey_x, jubjubX(recipientPk)), "storedRecipientKey_x coordinate mismatch"
    assert eq(storedRecipientKey_y, jubjubY(recipientPk)), "storedRecipientKey_y coordinate mismatch"
    read pending[disclose(to)] as oldPending
    assert eq(oldPending_c1x, jubjubX(pendingC1)), "oldPending_c1x coordinate mismatch"
    assert eq(oldPending_c1y, jubjubY(pendingC1)), "oldPending_c1y coordinate mismatch"
    assert eq(oldPending_c2x, jubjubX(pendingC2)), "oldPending_c2x coordinate mismatch"
    assert eq(oldPending_c2y, jubjubY(pendingC2)), "oldPending_c2y coordinate mismatch"
    member memos[disclose(to)] as memoListPresent
    if eq(memoListPresent, false) then {
      reset memos[disclose(to)]
    } else {
    }
    member creditEpochs[disclose(to)] as creditEpochPresent
    if eq(creditEpochPresent, false) then {
      reset creditEpochs[disclose(to)]
    } else {
    }
    increment creditEpochs[disclose(to)] by 1
    read creditEpochs[disclose(to)] as actualCreditEpoch
    assert eq(actualCreditEpoch, creditEpoch), "actualCreditEpoch does not match creditEpoch"
    write pending[disclose(to)] := fields(
      result.nextPendingC1X, result.nextPendingC1Y,
      result.nextPendingC2X, result.nextPendingC2Y)
    pushFront memos[disclose(to)] := fields(
      result.memoX, result.memoY, result.memoAmount)
    return caller : Bytes32 := spenderId
  end

  -- Public-supply wrapper for consuming the escrow as a burn. It returns the
  -- authenticated spender id and reduces supply by the same private value.
  entry burnFrom uses burnFromEscrow where
    read initialized as isInitialized
    assert eq(isInitialized, true), "token is uninitialized"
    member encryptionKeys[disclose(fromAddress)] as ownerRegistered
    assert eq(ownerRegistered, true), "ownerRegistered must be true"
    member encryptionKeys[disclose(spenderId)] as spenderRegistered
    assert eq(spenderRegistered, true), "spenderRegistered must be true"
    read encryptionKeys[disclose(spenderId)] as storedSpenderKey
    assert eq(storedSpenderKey_x, result.spenderKeyX), "storedSpenderKey_x does not match result.spenderKeyX"
    assert eq(storedSpenderKey_y, result.spenderKeyY), "storedSpenderKey_y does not match result.spenderKeyY"
    read encryptionKeys[disclose(fromAddress)] as storedOwnerKey
    assert eq(storedOwnerKey_x, jubjubX(ownerPk)), "storedOwnerKey_x coordinate mismatch"
    assert eq(storedOwnerKey_y, jubjubY(ownerPk)), "storedOwnerKey_y coordinate mismatch"
    member escrow[disclose(fromAddress)] as ownerEscrowPresent
    assert eq(ownerEscrowPresent, true), "ownerEscrowPresent must be true"
    member escrow[disclose(fromAddress)][disclose(spenderId)] as escrowPresent
    assert eq(escrowPresent, true), "escrowPresent must be true"
    read escrow[disclose(fromAddress)][disclose(spenderId)] as oldEscrow
    assert eq(oldEscrow_spenderCtC1X, jubjubX(spenderC1)), "oldEscrow_spenderCtC1X coordinate mismatch"
    assert eq(oldEscrow_spenderCtC1Y, jubjubY(spenderC1)), "oldEscrow_spenderCtC1Y coordinate mismatch"
    assert eq(oldEscrow_spenderCtC2X, jubjubX(spenderC2)), "oldEscrow_spenderCtC2X coordinate mismatch"
    assert eq(oldEscrow_spenderCtC2Y, jubjubY(spenderC2)), "oldEscrow_spenderCtC2Y coordinate mismatch"
    assert eq(oldEscrow_ownerCtC1X, jubjubX(ownerC1)), "oldEscrow_ownerCtC1X coordinate mismatch"
    assert eq(oldEscrow_ownerCtC1Y, jubjubY(ownerC1)), "oldEscrow_ownerCtC1Y coordinate mismatch"
    assert eq(oldEscrow_ownerCtC2X, jubjubX(ownerC2)), "oldEscrow_ownerCtC2X coordinate mismatch"
    assert eq(oldEscrow_ownerCtC2Y, jubjubY(ownerC2)), "oldEscrow_ownerCtC2Y coordinate mismatch"
    member escrowSpendEpochs[disclose(fromAddress)] as spendEpochOwnerPresent
    if eq(spendEpochOwnerPresent, false) then {
      insert escrowSpendEpochs[disclose(fromAddress)] := emptyMap
    } else {
    }
    member escrowSpendEpochs[disclose(fromAddress)][disclose(spenderId)] as spendEpochPresent
    if eq(spendEpochPresent, false) then {
      reset escrowSpendEpochs[disclose(fromAddress)][disclose(spenderId)]
    } else {
    }
    increment escrowSpendEpochs[disclose(fromAddress)][disclose(spenderId)] by 1
    read escrowSpendEpochs[disclose(fromAddress)][disclose(spenderId)] as actualSpendEpoch
    assert eq(actualSpendEpoch, spendEpoch), "actualSpendEpoch does not match spendEpoch"
    write escrow[disclose(fromAddress)][disclose(spenderId)] := fields(
      result.nextSpenderC1X, result.nextSpenderC1Y,
      result.nextSpenderC2X, result.nextSpenderC2Y,
      result.nextOwnerC1X, result.nextOwnerC1Y,
      result.nextOwnerC2X, result.nextOwnerC2Y,
      result.ownerMemoEphemeralX, result.ownerMemoEphemeralY,
      result.ownerMemoAmount)
    read totalSupply as currentSupply
    write totalSupply := disclose(sub(currentSupply, value))
    return caller : Bytes32 := spenderId
  end
end

end OpenZeppelinPort

namespace OpenZeppelinPort

open Noctium

private def privateByteInputNames (name : String) : List String :=
  (List.range 32).map fun index => s!"%input_{name}_byte_{index}"

private def clearMemoPhysicalInputNames : List String :=
  ["%input__noctium_bytes32_accountId_high", "%input__noctium_bytes32_accountId_low31",
    "%input_expectedEpoch"] ++ privateByteInputNames "$helper2" ++
      privateByteInputNames "$helper4"

private def hasGuardedAccountIdEquality : Nat → Noctium.Expr .bool → _root_.Bool
  | 0, _ => Bool.false
  | fuel + 1, .letE _ _ body => hasGuardedAccountIdEquality fuel body
  | _ + 1,
      .eq
        (.select
          (.eq (.bytesField (.ref _) 0) (.bytesField (.ref _) 0))
          (.eq (.bytesField (.ref _) 1) (.bytesField (.ref _) 1))
        (.bool Bool.false))
        (.bool Bool.true) => Bool.true
  | _, _ => Bool.false

private def outputReference : Nat → Noctium.Expr .native → Option String
  | 0, _ => none
  | fuel + 1, .letE _ _ body => outputReference fuel body
  | _ + 1, .ref name => some name
  | _, _ => none

private def disclosesCoordinate : Nat → Nat → Sigma Noctium.Expr → _root_.Bool
  | 0, _, _ => Bool.false
  | fuel + 1, coordinate, ⟨_, .letE _ value body⟩ =>
      disclosesCoordinate fuel coordinate ⟨_, value⟩ ||
        disclosesCoordinate fuel coordinate ⟨_, body⟩
  | _ + 1, coordinate, ⟨.native, .disclose _ (.jubjubCoordinate _ index)⟩ =>
      index == coordinate
  | _, _, _ => Bool.false

private def outputInfo (item : Noctium.Output) :
    String × Option String × _root_.Bool × _root_.Bool :=
  match item with
  | ⟨name, .native, value, _⟩ =>
      (name, outputReference 32 value,
        disclosesCoordinate 32 0 ⟨.native, value⟩,
        disclosesCoordinate 32 1 ⟨.native, value⟩)
  | ⟨name, _, _, _⟩ => (name, none, Bool.false, Bool.false)

theorem clearMemoInput_exposes_checked_circuit :
    clearMemoInput.inputs.flatMap Noctium.Input.nativeIdentifiers = clearMemoPhysicalInputNames ∧
    clearMemoInput.constraints.map (hasGuardedAccountIdEquality 32) = [Bool.true] ∧
    clearMemoInput.outputs.map outputInfo =
      [("result.keyX", some "$helper9", Bool.true, Bool.true),
        ("result.keyY", some "$helper10", Bool.true, Bool.true)] := by
  decide

#guard registerAccount.name == "OpenZeppelinPort.registerAccount"

end OpenZeppelinPort
