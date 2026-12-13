import proofs.ConfidentialTokenMintSupply

open Noctium

namespace OpenZeppelinPort.ConfidentialTokenMintExamples

open OpenZeppelinPort.ConfidentialTokenMintSupply

def zeroAddress : List Nat := List.replicate 32 0
def mintAccountKey : Value := .bytes 32 zeroAddress
def uint64Maximum : Nat := 2 ^ 64 - 1

/-- Test fixture context. The effect evaluator only needs Native bounds and a
point-validity answer for the supplied public key. This accepts the fixture
point and supplies a constant unused Poseidon result. It does not model the
mint circuit, production hashing, or Jubjub arithmetic. -/
def mintExampleContext : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .ok 0
  jubjub := { pointValid := fun _ => .ok () }
}

/-- Circuit outputs are supplied as inputs at this source-effect boundary. -/
def mintExampleEnv (value epoch : Nat) : EvalEnv := [
  ("result.nextC1X", .native 31),
  ("result.nextC1Y", .native 32),
  ("result.nextC2X", .native 33),
  ("result.nextC2Y", .native 34),
  ("result.memoX", .native 41),
  ("result.memoY", .native 42),
  ("result.memoAmount", .native 43),
  ("recipient", mintAccountKey),
  ("value", .uint uint128Max value),
  ("recipientPk", .jubjubPoint 0 1),
  ("previousC1X", .native 1),
  ("previousC1Y", .native 2),
  ("previousC2X", .native 3),
  ("previousC2Y", .native 4),
  ("epoch", .uint uint64Maximum epoch)]

def oldMemoNumbers : List Nat := [11, 12, 13]
def newMemoNumbers : List Nat := [41, 42, 43]
def oldMemoFields : List Value := oldMemoNumbers.map Value.native
def newMemoFields : List Value := newMemoNumbers.map Value.native

/-- The source state has a registered recipient, matching pending ciphertext,
one existing memo, and credit epoch 5. -/
def mintExampleState (supply : Nat) : LedgerState := {
  cells := [
    ("initialized", .bool Bool.true),
    ("totalSupply", .uint uint128Max supply)],
  trees := [
    ("encryptionKeys", .map [(mintAccountKey, .composite
      (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
      [.native 0, .native 1])]),
    ("pending", .map [(mintAccountKey, .composite
      (.structure "OpenZeppelinPort.ConfidentialToken.PendingCiphertext")
      [.native 1, .native 2, .native 3, .native 4])]),
    ("memos", .map [(mintAccountKey, .list [oldMemoFields])]),
    ("creditEpochs", .map [(mintAccountKey,
      .scalar (.uint uint64Maximum 5))])]
}

def selectedMemoAndEpoch (state : LedgerState) : Option (LedgerValue × LedgerValue) := do
  let .map memoEntries ← state.trees.lookup "memos" | none
  let memo ← memoEntries.lookup mintAccountKey
  let .map epochEntries ← state.trees.lookup "creditEpochs" | none
  let epoch ← epochEntries.lookup mintAccountKey
  pure (memo, epoch)

def mintPrefixSummary
    (result : Except String (EvalEnv × LedgerState)) :
    Except String (Option Value × Option Value × Option (LedgerValue × LedgerValue)) :=
  result.map fun frame =>
    (frame.1.lookup "value", frame.2.cells.lookup "totalSupply",
      selectedMemoAndEpoch frame.2)

def mintFullSummary
    (result : Except String (EvalEnv × LedgerState)) :
    Except String (Option Value × Option Value × Option (LedgerValue × LedgerValue)) :=
  result.map fun frame =>
    (frame.1.lookup "oldSupply", frame.2.cells.lookup "totalSupply",
      selectedMemoAndEpoch frame.2)

/-- The real guarded prefix skips both present-entry resets, prepends the new
memo, advances epoch 5 to 6, and leaves the entering supply and amount binding
unchanged. -/
theorem mint_prefix_max_minus_one_succeeds_with_memo_and_epoch :
    mintPrefixSummary (runMintPrefix mintExampleContext
      (mintExampleEnv 1 6) (mintExampleState (uint128Max - 1))) =
      .ok (some (.uint uint128Max 1),
        some (.uint uint128Max (uint128Max - 1)),
        some (.list [newMemoFields, oldMemoFields],
          .scalar (.uint uint64Maximum 6))) := by
  with_unfolding_all rfl

/-- The same guarded prefix succeeds with supply already at UInt128 max. The
final addition is rejected separately by the checked supply suffix. -/
theorem mint_prefix_max_succeeds_with_memo_and_epoch :
    mintPrefixSummary (runMintPrefix mintExampleContext
      (mintExampleEnv 1 6) (mintExampleState uint128Max)) =
      .ok (some (.uint uint128Max 1),
        some (.uint uint128Max uint128Max),
        some (.list [newMemoFields, oldMemoFields],
          .scalar (.uint uint64Maximum 6))) := by
  with_unfolding_all rfl

/-- The full guarded source run reaches UInt128 max exactly from max minus
one. Its final supply read binds the entering value and its write frames the
successful prefix state. -/
theorem mint_guarded_boundary_run_succeeds :
    mintFullSummary (runMintEffects mintExampleContext
      (mintExampleEnv 1 6) (mintExampleState (uint128Max - 1))) =
      .ok (some (.uint uint128Max (uint128Max - 1)),
        some (.uint uint128Max uint128Max),
        some (.list [newMemoFields, oldMemoFields],
          .scalar (.uint uint64Maximum 6))) := by
  with_unfolding_all rfl

/-- At max plus one, the guarded prefix still succeeds with the expected memo
and epoch transition, then the source UInt128 cast returns its exact error. -/
theorem mint_guarded_first_overflow_has_exact_error :
    runMintEffects mintExampleContext
      (mintExampleEnv 1 6) (mintExampleState uint128Max) =
      .error "scalar conversion exceeds unsigned bound" := by
  with_unfolding_all rfl

def staleGuardIndex : Nat := 18
theorem mint_epoch_require_is_actual_effect_18 :
    mintEntry.effects[staleGuardIndex]? =
      some (.require (.eq
        (.ref "actualEpoch" : Expr (.uint uint64Maximum))
        (.ref "epoch" : Expr (.uint uint64Maximum)))) := by
  with_unfolding_all rfl

def stalePreGuardSummary
    (result : Except String (EvalEnv × LedgerState)) :
    Except String (Option Value × Option Value × Option (LedgerValue × LedgerValue)) :=
  result.map fun frame =>
    (frame.1.lookup "actualEpoch", frame.1.lookup "epoch",
      selectedMemoAndEpoch frame.2)

/-- All effects before the selected epoch require succeed. The incremented
epoch is 6 while the stale circuit input still expects 5. -/
theorem stale_case_reaches_epoch_require :
    stalePreGuardSummary
      (runEffectsWithGuardsAndEnv mintExampleContext
        (mintEntry.effects.take staleGuardIndex)
        (mintEntry.effectGuards.take staleGuardIndex)
        (mintExampleEnv 1 5) (mintExampleState (uint128Max - 1))) =
      .ok (some (.uint uint64Maximum 6), some (.uint uint64Maximum 5),
        some (.list [oldMemoFields], .scalar (.uint uint64Maximum 6))) := by
  with_unfolding_all rfl

/-- Applying the actual effect at index 18 to the successful pre-guard frame
fails because actualEpoch is 6 and the supplied stale epoch is 5. -/
theorem stale_intended_epoch_guard_returns_no_successor :
    runEffectsWithGuardsAndEnv mintExampleContext
      (mintEntry.effects.take (staleGuardIndex + 1))
      (mintEntry.effectGuards.take (staleGuardIndex + 1))
      (mintExampleEnv 1 5) (mintExampleState (uint128Max - 1)) =
      .error "state transition guard failed" := by
  with_unfolding_all rfl

/-- The full guarded prefix therefore exposes no successor state for the
stale epoch input. -/
theorem stale_guarded_prefix_returns_no_successor :
    runMintPrefix mintExampleContext
      (mintExampleEnv 1 5) (mintExampleState (uint128Max - 1)) =
      .error "state transition guard failed" := by
  with_unfolding_all rfl

/-- The complete guarded source run also returns no successor on the stale
epoch case. -/
theorem stale_full_guarded_run_returns_no_successor :
    runMintEffects mintExampleContext
      (mintExampleEnv 1 5) (mintExampleState (uint128Max - 1)) =
      .error "state transition guard failed" := by
  with_unfolding_all rfl

end OpenZeppelinPort.ConfidentialTokenMintExamples
