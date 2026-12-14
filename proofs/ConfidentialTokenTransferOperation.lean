import proofs.ConfidentialTokenTransferLedger
import proofs.ConfidentialTokenTransferGuards

namespace OpenZeppelinPort.ConfidentialTokenTransferOperation

open Noctium
open ConfidentialTokenMintSupply
open ConfidentialTokenTransferConservation
open ConfidentialTokenTransferConservation.TransferTrace
open ConfidentialTokenTransferLedger
open ConfidentialTokenTransferGuards

variable {G : Type}

private theorem point_lookup_unique {env : EvalEnv} {name : String}
    {p q : Nat × Nat}
    (left : env.lookup name = some (.jubjubPoint p.1 p.2))
    (right : env.lookup name = some (.jubjubPoint q.1 q.2)) : p = q := by
  cases p with
  | mk px py =>
    cases q with
    | mk qx qy =>
      have equal := Option.some.inj (left.symm.trans right)
      cases equal
      rfl

private theorem native_pair_unique {env : EvalEnv} {xName yName : String}
    {p q : Nat × Nat}
    (leftX : env.lookup xName = some (.native p.1))
    (leftY : env.lookup yName = some (.native p.2))
    (rightX : env.lookup xName = some (.native q.1))
    (rightY : env.lookup yName = some (.native q.2)) : p = q := by
  have xEq := Value.native.inj (Option.some.inj (leftX.symm.trans rightX))
  have yEq := Value.native.inj (Option.some.inj (leftY.symm.trans rightY))
  exact Prod.ext xEq yEq

/-- Entering records for both registered accounts and ciphertexts. The
    successful entrypoint runs its own registration and equality guards; this
    structure states the external record values used by the theorem. -/
structure TransferEnteringRecords (state : LedgerState)
    (account recipient : List Nat) (registeredSenderKey recipientKey : Nat × Nat)
    (oldOwner1 oldOwner2 oldRecipient1 oldRecipient2 : Nat × Nat) : Prop where
  registered : ∃ entries, state.trees.lookup "encryptionKeys" = some (.map entries) ∧
    entries.lookup (.bytes 32 account) = some (.composite
      (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
      [.native registeredSenderKey.1, .native registeredSenderKey.2]) ∧
    entries.lookup (.bytes 32 recipient) = some (.composite
      (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
      [.native recipientKey.1, .native recipientKey.2])
  ownerBalance : ∃ entries, state.trees.lookup "balances" = some (.map entries) ∧
    entries.lookup (.bytes 32 account) = some
      (spendableCiphertext oldOwner1.1 oldOwner1.2 oldOwner2.1 oldOwner2.2)
  recipientPending : ∃ entries, state.trees.lookup "pending" = some (.map entries) ∧
    entries.lookup (.bytes 32 recipient) = some
      (mintPendingCiphertext oldRecipient1.1 oldRecipient1.2 oldRecipient2.1 oldRecipient2.2)

/-- A successful production transfer credits the recipient exactly the
    public supply-neutral amount debited from the sender. Entering records,
    recipient key, coordinate normalization and group interpretation are
    explicit premises. The final ciphertexts come from source ledger writes. -/
theorem successful_transfer_conserves_with_key {ctx : EvalContext}
    (model : TransferJubjubModel ctx G) (env outputs : EvalEnv)
    (state next : LedgerState) (account recipient : List Nat)
    (value senderAmount recipientAmount recipientSecret : Nat)
    (registeredSenderKey recipientKey oldOwner1 oldOwner2 oldRecipient1
      oldRecipient2 : Nat × Nat)
    (modulus : ctx.modulus = Field.modulus)
    (roundtrip : CoordinateRoundtrip ctx)
    (accountInput : env.lookup "accountId" = some (.bytes 32 account))
    (recipientInput : env.lookup "recipient" = some (.bytes 32 recipient))
    (valueInput : env.lookup "value" = some (.uint uint128Max value))
    (plainInput : env.lookup "$helper21" =
      some (.uint (2 ^ 248 - 1) senderAmount))
    (recipientKeyInput : env.lookup "recipientPk" =
      some (.jubjubPoint recipientKey.1 recipientKey.2))
    (owner1X : env.lookup "balanceC1X" = some (.native oldOwner1.1))
    (owner1Y : env.lookup "balanceC1Y" = some (.native oldOwner1.2))
    (owner2X : env.lookup "balanceC2X" = some (.native oldOwner2.1))
    (owner2Y : env.lookup "balanceC2Y" = some (.native oldOwner2.2))
    (recipient1X : env.lookup "pendingC1X" = some (.native oldRecipient1.1))
    (recipient1Y : env.lookup "pendingC1Y" = some (.native oldRecipient1.2))
    (recipient2X : env.lookup "pendingC2X" = some (.native oldRecipient2.1))
    (recipient2Y : env.lookup "pendingC2Y" = some (.native oldRecipient2.2))
    (entering : TransferEnteringRecords state account recipient registeredSenderKey
      recipientKey oldOwner1 oldOwner2 oldRecipient1 oldRecipient2)
    (recipientKeyEq : model.base.point recipientKey =
      model.base.encode recipientSecret)
    (recipientPrior : model.base.decrypt recipientSecret oldRecipient1 oldRecipient2 =
      model.base.encode recipientAmount)
    (senderBound : senderAmount ≤ uint128Max)
    (recipientFits : recipientAmount + value ≤ uint128Max)
    (run : transferEntry.run ctx env state = .ok (outputs, next)) :
    ∃ senderSecret senderKey nextOwner1 nextOwner2 nextRecipient1 nextRecipient2,
      ctx.jubjub.mulGenerator senderSecret = .ok senderKey ∧
      outputs.lookup "result.ownerKeyX" = some (.native senderKey.1) ∧
      outputs.lookup "result.ownerKeyY" = some (.native senderKey.2) ∧
      senderAmount < ctx.modulus ∧
      spendableAt state account = some (spendableCiphertext
        oldOwner1.1 oldOwner1.2 oldOwner2.1 oldOwner2.2) ∧
      mintPendingAt state recipient = some (mintPendingCiphertext
        oldRecipient1.1 oldRecipient1.2 oldRecipient2.1 oldRecipient2.2) ∧
      model.base.decrypt senderSecret oldOwner1 oldOwner2 =
        model.base.encode senderAmount ∧
      senderAmount ≤ uint128Max ∧
      value ≤ senderAmount ∧
      next.cells.lookup "totalSupply" = state.cells.lookup "totalSupply" ∧
      spendableAt next account = some (spendableCiphertext
        nextOwner1.1 nextOwner1.2 nextOwner2.1 nextOwner2.2) ∧
      mintPendingAt next recipient = some (mintPendingCiphertext
        nextRecipient1.1 nextRecipient1.2 nextRecipient2.1 nextRecipient2.2) ∧
      model.base.decrypt senderSecret nextOwner1 nextOwner2 =
        model.base.encode (senderAmount - value) ∧
      model.base.decrypt recipientSecret nextRecipient1 nextRecipient2 =
        model.base.encode (recipientAmount + value) ∧
      (senderAmount - value) + (recipientAmount + value) =
        senderAmount + recipientAmount := by
  obtain ⟨circuitOutputs, _, _, circuitRun, _, _, outputEq⟩ :=
    transfer_run_steps ctx env outputs state next run
  have enteringOwner : spendableAt state account = some (spendableCiphertext
      oldOwner1.1 oldOwner1.2 oldOwner2.1 oldOwner2.2) := by
    obtain ⟨entries, root, stored⟩ := entering.ownerBalance
    simp [spendableAt, root, stored]
  have enteringRecipient : mintPendingAt state recipient = some (mintPendingCiphertext
      oldRecipient1.1 oldRecipient1.2 oldRecipient2.1 oldRecipient2.2) := by
    obtain ⟨entries, root, stored⟩ := entering.recipientPending
    simp [mintPendingAt, root, stored]
  obtain ⟨inputEnv, sourceValue, plaintext, senderSecret, debitR, creditR,
      senderKey, sourceRecipientKey, sourceOwner1, sourceOwner2,
      sourceRecipient1, sourceRecipient2, nextOwner1, nextOwner2,
      nextRecipient1, nextRecipient2, sourcePoints, sourceValueInput,
      sourcePlainInput, _,
      plaintextBound, spendable, ⟨calls⟩, coords, assertedDecrypt,
      sourceOwnerKeyX, sourceOwnerKeyY⟩ :=
    circuit_source_package model env circuitOutputs roundtrip circuitRun
  have valueEq : sourceValue = value :=
    (Value.uint.inj (Option.some.inj (sourceValueInput.symm.trans valueInput))).2
  subst sourceValue
  have plainEq : plaintext = senderAmount :=
    (Value.uint.inj (Option.some.inj (sourcePlainInput.symm.trans plainInput))).2
  subst plaintext
  have keyEq : sourceRecipientKey = recipientKey :=
    point_lookup_unique sourcePoints.recipientKey recipientKeyInput
  subst sourceRecipientKey
  have owner1Eq : sourceOwner1 = oldOwner1 :=
    native_pair_unique sourcePoints.owner1X sourcePoints.owner1Y owner1X owner1Y
  have owner2Eq : sourceOwner2 = oldOwner2 :=
    native_pair_unique sourcePoints.owner2X sourcePoints.owner2Y owner2X owner2Y
  have recipient1Eq : sourceRecipient1 = oldRecipient1 :=
    native_pair_unique sourcePoints.recipient1X sourcePoints.recipient1Y
      recipient1X recipient1Y
  have recipient2Eq : sourceRecipient2 = oldRecipient2 :=
    native_pair_unique sourcePoints.recipient2X sourcePoints.recipient2Y
      recipient2X recipient2Y
  subst sourceOwner1
  subst sourceOwner2
  subst sourceRecipient1
  subst sourceRecipient2
  have sourceBindings : ∀ actualOutputs,
      transferEntry.circuit.run ctx env = .ok actualOutputs →
      TransferWriteBindings (actualOutputs ++ env) account recipient
        nextOwner1 nextOwner2 nextRecipient1 nextRecipient2 := by
    intro actualOutputs actualRun
    have sameOutputs : actualOutputs = circuitOutputs :=
      Except.ok.inj (actualRun.symm.trans circuitRun)
    subst actualOutputs
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [circuit_output_fresh ctx env circuitOutputs circuitRun "accountId" (by decide)]
      exact accountInput
    · rw [circuit_output_fresh ctx env circuitOutputs circuitRun "recipient" (by decide)]
      exact recipientInput
    · simp [List.lookup_append, coords.owner1X]
    · simp [List.lookup_append, coords.owner1Y]
    · simp [List.lookup_append, coords.owner2X]
    · simp [List.lookup_append, coords.owner2Y]
    · simp [List.lookup_append, coords.recipient1X]
    · simp [List.lookup_append, coords.recipient1Y]
    · simp [List.lookup_append, coords.recipient2X]
    · simp [List.lookup_append, coords.recipient2Y]
  obtain ⟨supplyFrame, ownerWritten, recipientWritten⟩ :=
    transfer_written_ciphertexts ctx env outputs state next account recipient
      nextOwner1 nextOwner2 nextRecipient1 nextRecipient2 sourceBindings run
  obtain ⟨_, noOverspend, senderNext, recipientNext, conserved⟩ :=
    oracle_transfer_conserves model calls recipientKeyEq assertedDecrypt
      recipientPrior senderBound recipientFits plaintextBound assertedDecrypt spendable
  have senderNative : senderAmount < ctx.modulus := by
    rw [modulus]
    exact Nat.lt_of_le_of_lt senderBound (by decide : uint128Max < Field.modulus)
  have outputOwnerKeyX : outputs.lookup "result.ownerKeyX" =
      some (.native senderKey.1) := by
    rw [outputEq]
    simp [List.lookup_append, sourceOwnerKeyX]
  have outputOwnerKeyY : outputs.lookup "result.ownerKeyY" =
      some (.native senderKey.2) := by
    rw [outputEq]
    simp [List.lookup_append, sourceOwnerKeyY]
  exact ⟨senderSecret, senderKey, nextOwner1, nextOwner2, nextRecipient1,
    nextRecipient2, calls.senderKeyFromSecret, outputOwnerKeyX, outputOwnerKeyY,
    senderNative, enteringOwner, enteringRecipient,
    assertedDecrypt, senderBound, noOverspend, supplyFrame,
    ownerWritten, recipientWritten,
    senderNext, recipientNext, conserved⟩

/-- The conditional transfer conservation contract, projected from the
    source witness that also carries the published sender key. -/
theorem successful_transfer_conserves {ctx : EvalContext}
    (model : TransferJubjubModel ctx G) (env outputs : EvalEnv)
    (state next : LedgerState) (account recipient : List Nat)
    (value senderAmount recipientAmount recipientSecret : Nat)
    (registeredSenderKey recipientKey oldOwner1 oldOwner2 oldRecipient1
      oldRecipient2 : Nat × Nat)
    (modulus : ctx.modulus = Field.modulus)
    (roundtrip : CoordinateRoundtrip ctx)
    (accountInput : env.lookup "accountId" = some (.bytes 32 account))
    (recipientInput : env.lookup "recipient" = some (.bytes 32 recipient))
    (valueInput : env.lookup "value" = some (.uint uint128Max value))
    (plainInput : env.lookup "$helper21" =
      some (.uint (2 ^ 248 - 1) senderAmount))
    (recipientKeyInput : env.lookup "recipientPk" =
      some (.jubjubPoint recipientKey.1 recipientKey.2))
    (owner1X : env.lookup "balanceC1X" = some (.native oldOwner1.1))
    (owner1Y : env.lookup "balanceC1Y" = some (.native oldOwner1.2))
    (owner2X : env.lookup "balanceC2X" = some (.native oldOwner2.1))
    (owner2Y : env.lookup "balanceC2Y" = some (.native oldOwner2.2))
    (recipient1X : env.lookup "pendingC1X" = some (.native oldRecipient1.1))
    (recipient1Y : env.lookup "pendingC1Y" = some (.native oldRecipient1.2))
    (recipient2X : env.lookup "pendingC2X" = some (.native oldRecipient2.1))
    (recipient2Y : env.lookup "pendingC2Y" = some (.native oldRecipient2.2))
    (entering : TransferEnteringRecords state account recipient registeredSenderKey
      recipientKey oldOwner1 oldOwner2 oldRecipient1 oldRecipient2)
    (recipientKeyEq : model.base.point recipientKey =
      model.base.encode recipientSecret)
    (recipientPrior : model.base.decrypt recipientSecret oldRecipient1 oldRecipient2 =
      model.base.encode recipientAmount)
    (senderBound : senderAmount ≤ uint128Max)
    (recipientFits : recipientAmount + value ≤ uint128Max)
    (run : transferEntry.run ctx env state = .ok (outputs, next)) :
    ∃ senderSecret nextOwner1 nextOwner2 nextRecipient1 nextRecipient2,
      senderAmount < ctx.modulus ∧
      spendableAt state account = some (spendableCiphertext
        oldOwner1.1 oldOwner1.2 oldOwner2.1 oldOwner2.2) ∧
      mintPendingAt state recipient = some (mintPendingCiphertext
        oldRecipient1.1 oldRecipient1.2 oldRecipient2.1 oldRecipient2.2) ∧
      model.base.decrypt senderSecret oldOwner1 oldOwner2 =
        model.base.encode senderAmount ∧
      senderAmount ≤ uint128Max ∧
      value ≤ senderAmount ∧
      next.cells.lookup "totalSupply" = state.cells.lookup "totalSupply" ∧
      spendableAt next account = some (spendableCiphertext
        nextOwner1.1 nextOwner1.2 nextOwner2.1 nextOwner2.2) ∧
      mintPendingAt next recipient = some (mintPendingCiphertext
        nextRecipient1.1 nextRecipient1.2 nextRecipient2.1 nextRecipient2.2) ∧
      model.base.decrypt senderSecret nextOwner1 nextOwner2 =
        model.base.encode (senderAmount - value) ∧
      model.base.decrypt recipientSecret nextRecipient1 nextRecipient2 =
        model.base.encode (recipientAmount + value) ∧
      (senderAmount - value) + (recipientAmount + value) =
        senderAmount + recipientAmount := by
  obtain ⟨senderSecret, _, nextOwner1, nextOwner2, nextRecipient1,
      nextRecipient2, _, _, _, facts⟩ :=
    successful_transfer_conserves_with_key model env outputs state next account
      recipient value senderAmount recipientAmount recipientSecret
      registeredSenderKey recipientKey oldOwner1 oldOwner2 oldRecipient1
      oldRecipient2 modulus roundtrip accountInput recipientInput valueInput
      plainInput recipientKeyInput owner1X owner1Y owner2X owner2Y recipient1X
      recipient1Y recipient2X recipient2Y entering recipientKeyEq recipientPrior
      senderBound recipientFits run
  exact ⟨senderSecret, nextOwner1, nextOwner2, nextRecipient1, nextRecipient2,
    facts⟩

/-- The source sender-key read and equality guards authenticate the entering
    registered sender key against a private circuit secret. Caller read
    destinations must be fresh so the ledger fields cannot be shadowed. -/
theorem registered_sender_key_from_source (ctx : EvalContext)
    (env outputs : EvalEnv) (state next : LedgerState)
    (account recipient : List Nat)
    (registeredSenderKey recipientKey oldOwner1 oldOwner2 oldRecipient1
      oldRecipient2 : Nat × Nat)
    (entering : TransferEnteringRecords state account recipient registeredSenderKey
      recipientKey oldOwner1 oldOwner2 oldRecipient1 oldRecipient2)
    (accountInput : env.lookup "accountId" = some (.bytes 32 account))
    (freshX : env.lookup "senderKey_x" = none)
    (freshY : env.lookup "senderKey_y" = none)
    (run : transferEntry.run ctx env state = .ok (outputs, next)) :
    ∃ senderSecret,
      ctx.jubjub.mulGenerator senderSecret = .ok registeredSenderKey ∧
      outputs.lookup "result.ownerKeyX" =
        some (.native registeredSenderKey.1) ∧
      outputs.lookup "result.ownerKeyY" =
        some (.native registeredSenderKey.2) := by
  obtain ⟨senderSecret, senderKey, entries, keyRun, outputX, outputY,
      root, selected⟩ :=
    sender_key_from_source ctx env outputs state next account accountInput
      freshX freshY run
  obtain ⟨registeredEntries, registeredRoot, registeredSelected, _⟩ :=
    entering.registered
  have sameEntries := Option.some.inj (root.symm.trans registeredRoot)
  cases sameEntries
  have sameRecord := Option.some.inj (selected.symm.trans registeredSelected)
  cases senderKey with
  | mk sx sy =>
    cases registeredSenderKey with
    | mk rx ry =>
      have xEq : sx = rx := by
        have h := congrArg (fun v : LedgerValue => match v with
          | .composite _ (.native x :: _) => x
          | _ => 0) sameRecord
        simpa using h
      have yEq : sy = ry := by
        have h := congrArg (fun v : LedgerValue => match v with
          | .composite _ (_ :: .native y :: _) => y
          | _ => 0) sameRecord
        simpa using h
      subst sx ry
      exact ⟨senderSecret, keyRun, outputX, outputY⟩

/-- A successful transfer conserves plaintext value and authenticates the
    same sender secret against the entering registered key. -/
theorem successful_transfer_conserves_authenticated {ctx : EvalContext}
    (model : TransferJubjubModel ctx G) (env outputs : EvalEnv)
    (state next : LedgerState) (account recipient : List Nat)
    (value senderAmount recipientAmount recipientSecret : Nat)
    (registeredSenderKey recipientKey oldOwner1 oldOwner2 oldRecipient1
      oldRecipient2 : Nat × Nat)
    (modulus : ctx.modulus = Field.modulus)
    (roundtrip : CoordinateRoundtrip ctx)
    (accountInput : env.lookup "accountId" = some (.bytes 32 account))
    (recipientInput : env.lookup "recipient" = some (.bytes 32 recipient))
    (valueInput : env.lookup "value" = some (.uint uint128Max value))
    (plainInput : env.lookup "$helper21" =
      some (.uint (2 ^ 248 - 1) senderAmount))
    (recipientKeyInput : env.lookup "recipientPk" =
      some (.jubjubPoint recipientKey.1 recipientKey.2))
    (owner1X : env.lookup "balanceC1X" = some (.native oldOwner1.1))
    (owner1Y : env.lookup "balanceC1Y" = some (.native oldOwner1.2))
    (owner2X : env.lookup "balanceC2X" = some (.native oldOwner2.1))
    (owner2Y : env.lookup "balanceC2Y" = some (.native oldOwner2.2))
    (recipient1X : env.lookup "pendingC1X" = some (.native oldRecipient1.1))
    (recipient1Y : env.lookup "pendingC1Y" = some (.native oldRecipient1.2))
    (recipient2X : env.lookup "pendingC2X" = some (.native oldRecipient2.1))
    (recipient2Y : env.lookup "pendingC2Y" = some (.native oldRecipient2.2))
    (freshSenderX : env.lookup "senderKey_x" = none)
    (freshSenderY : env.lookup "senderKey_y" = none)
    (entering : TransferEnteringRecords state account recipient registeredSenderKey
      recipientKey oldOwner1 oldOwner2 oldRecipient1 oldRecipient2)
    (recipientKeyEq : model.base.point recipientKey =
      model.base.encode recipientSecret)
    (recipientPrior : model.base.decrypt recipientSecret oldRecipient1 oldRecipient2 =
      model.base.encode recipientAmount)
    (senderBound : senderAmount ≤ uint128Max)
    (recipientFits : recipientAmount + value ≤ uint128Max)
    (run : transferEntry.run ctx env state = .ok (outputs, next)) :
    ∃ senderSecret nextOwner1 nextOwner2 nextRecipient1 nextRecipient2,
      ctx.jubjub.mulGenerator senderSecret = .ok registeredSenderKey ∧
      senderAmount < ctx.modulus ∧
      spendableAt state account = some (spendableCiphertext
        oldOwner1.1 oldOwner1.2 oldOwner2.1 oldOwner2.2) ∧
      mintPendingAt state recipient = some (mintPendingCiphertext
        oldRecipient1.1 oldRecipient1.2 oldRecipient2.1 oldRecipient2.2) ∧
      model.base.decrypt senderSecret oldOwner1 oldOwner2 =
        model.base.encode senderAmount ∧
      senderAmount ≤ uint128Max ∧
      value ≤ senderAmount ∧
      next.cells.lookup "totalSupply" = state.cells.lookup "totalSupply" ∧
      spendableAt next account = some (spendableCiphertext
        nextOwner1.1 nextOwner1.2 nextOwner2.1 nextOwner2.2) ∧
      mintPendingAt next recipient = some (mintPendingCiphertext
        nextRecipient1.1 nextRecipient1.2 nextRecipient2.1 nextRecipient2.2) ∧
      model.base.decrypt senderSecret nextOwner1 nextOwner2 =
        model.base.encode (senderAmount - value) ∧
      model.base.decrypt recipientSecret nextRecipient1 nextRecipient2 =
        model.base.encode (recipientAmount + value) ∧
      (senderAmount - value) + (recipientAmount + value) =
        senderAmount + recipientAmount := by
  obtain ⟨senderSecret, senderKey, nextOwner1, nextOwner2, nextRecipient1,
      nextRecipient2, keyRun, sourceX, sourceY, facts⟩ :=
    successful_transfer_conserves_with_key model env outputs state next account
      recipient value senderAmount recipientAmount recipientSecret
      registeredSenderKey recipientKey oldOwner1 oldOwner2 oldRecipient1
      oldRecipient2 modulus roundtrip accountInput recipientInput valueInput
      plainInput recipientKeyInput owner1X owner1Y owner2X owner2Y recipient1X
      recipient1Y recipient2X recipient2Y entering recipientKeyEq recipientPrior
      senderBound recipientFits run
  obtain ⟨_, _, registeredX, registeredY⟩ :=
    registered_sender_key_from_source ctx env outputs state next account recipient
      registeredSenderKey recipientKey oldOwner1 oldOwner2 oldRecipient1
      oldRecipient2 entering accountInput freshSenderX freshSenderY run
  have keyEq : senderKey = registeredSenderKey :=
    native_pair_unique sourceX sourceY registeredX registeredY
  subst senderKey
  exact ⟨senderSecret, nextOwner1, nextOwner2, nextRecipient1,
    nextRecipient2, keyRun, facts⟩

end OpenZeppelinPort.ConfidentialTokenTransferOperation
