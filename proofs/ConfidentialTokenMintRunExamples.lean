import proofs.ConfidentialTokenMintSupply

open Noctium

namespace OpenZeppelinPort.ConfidentialTokenMintRunExamples

open OpenZeppelinPort.ConfidentialTokenMintSupply

private def word (n : Nat) : List Nat := n :: List.replicate 31 0

/-- Deterministic test oracles for source execution only. The two
credit domains select distinct nonzero scalars. Coordinates use ordinary
arithmetic so the example checks which point and scalar reach each output. -/
def testContext : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unexpected Poseidon call"
  persistentHash32 := fun bytes =>
    if bytes.length == 128 then
      match bytes[39]? with
      | some 98 => .ok (word 2) -- credit_balance
      | some 109 => .ok (word 3) -- credit_memo
      | _ => .error "unexpected credit domain"
    else .ok (word 7)
  jubjub := {
    pointValid := fun _ => .ok ()
    fromCoordinates := fun x y => .ok (x, y)
    mulGenerator := fun k => .ok (k, 2 * k)
    mul := fun p k => .ok (p.1 * k, p.2 * k)
    add := fun p q => .ok (p.1 + q.1, p.2 + q.2)
  }
}

private def recipient : Value := .bytes 32 (word 9)
private def epochMax : Nat := 2 ^ 64 - 1

/-- Only entry inputs, including the private freshSeed witness response.
No circuit output or ledger read is supplied here. -/
def inputs (epoch previousX : Nat) : EvalEnv := [
  ("recipient", recipient),
  ("value", .uint uint128Max 1),
  ("recipientPk", .jubjubPoint 5 7),
  ("previousC1X", .native previousX),
  ("previousC1Y", .native 5),
  ("previousC2X", .native 3),
  ("previousC2Y", .native 4),
  ("epoch", .uint epochMax epoch),
  ("$helper8", .bytes 32 (word 17))]

private def selected (v : LedgerValue) : LedgerValue := .map [(recipient, v)]
private def pending (x y u v : Nat) : LedgerValue :=
  selected (.composite (.structure "OpenZeppelinPort.ConfidentialToken.PendingCiphertext")
    [.native x, .native y, .native u, .native v])
private def oldMemo : List Value := [.native 11, .native 12, .native 13]
private def keys : LedgerValue :=
  selected (.composite (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
    [.native 5, .native 7])

def initial (supply : Nat) : LedgerState := {
  cells := [
    ("initialized", .bool Bool.true),
    ("totalSupply", .uint uint128Max supply),
    ("name", .opaqueString "Mint fixture"),
    ("symbol", .opaqueString "MFT"),
    ("decimals", .uint 255 18)]
  trees := [
    ("encryptionKeys", keys),
    ("balances", .map []),
    ("pending", pending 1 5 3 4),
    ("memos", selected (.list [oldMemo])),
    ("creditEpochs", selected (.scalar (.uint epochMax 5))),
    ("escrow", .map []),
    ("escrowSpendEpochs", .map [])]
}

private def outputsWithC1X (x : Nat) : EvalEnv := [
  ("result.nextC1X", .native x),
  ("result.nextC1Y", .native 9),
  ("result.nextC2X", .native 14),
  ("result.nextC2Y", .native 20),
  ("result.memoX", .native 3),
  ("result.memoY", .native 6),
  ("result.memoAmount", .native 8)]

def expectedOutputs := outputsWithC1X 3

def expectedState : LedgerState := {
  cells := [
    ("totalSupply", .uint uint128Max uint128Max),
    ("initialized", .bool Bool.true),
    ("name", .opaqueString "Mint fixture"),
    ("symbol", .opaqueString "MFT"),
    ("decimals", .uint 255 18)]
  trees := [
    ("pending", pending 3 9 14 20),
    ("memos", selected (.list [[.native 3, .native 6, .native 8], oldMemo])),
    ("creditEpochs", selected (.scalar (.uint epochMax 6))),
    ("encryptionKeys", keys),
    ("balances", .map []),
    ("escrow", .map []),
    ("escrowSpendEpochs", .map [])]
}

/-- The complete source entry computes all seven outputs, credits the
recipient at epoch 6, keeps the older memo and reaches the exact supply cap. -/
theorem mint_run_at_cap :
    mintEntry.run testContext (inputs 6 1) (initial (uint128Max - 1)) =
      .ok (expectedOutputs, expectedState) := by
  with_unfolding_all rfl

theorem mint_run_stale_epoch :
    mintEntry.run testContext (inputs 5 1) (initial (uint128Max - 1)) =
      .error "state transition guard failed" := by
  with_unfolding_all rfl

theorem mint_run_overflow :
    mintEntry.run testContext (inputs 6 1) (initial uint128Max) =
      .error "scalar conversion exceeds unsigned bound" := by
  with_unfolding_all rfl

theorem mint_run_wrong_previous_ciphertext :
    mintEntry.run testContext (inputs 6 2) (initial (uint128Max - 1)) =
      .error "state transition guard failed" := by
  with_unfolding_all rfl

/-- Appending the fresh ledger read must never let a supplied binding shadow it. -/
theorem mint_rejects_forged_read :
    mintEntry.run testContext (("previousPending_c1x", .native 2) :: inputs 6 2)
      (initial (uint128Max - 1)) =
      .error "undeclared input value 'previousPending_c1x'" := by
  with_unfolding_all rfl

/-- Changing only the public previous x still satisfies the circuit and changes
its computed point. The failure above comes from comparing with the ledger. -/
theorem mint_circuit_wrong_previous :
    mintEntry.circuit.run testContext (inputs 6 2) = .ok (outputsWithC1X 4) := by
  with_unfolding_all rfl

private def wrongPreviousThrough (count : Nat) :=
  runEffectsWithGuardsAndEnv testContext (mintEntry.effects.take count)
    (mintEntry.effectGuards.take count) (outputsWithC1X 4 ++ inputs 6 2)
    (initial (uint128Max - 1))

/-- The pending read supplies 1 and the public input supplies 2. Adding
the comparison at index 8 to the successful prefix causes rejection. -/
theorem mint_effects_wrong_previous :
    (wrongPreviousThrough 8).map (fun frame =>
      (frame.1.lookup "previousPending_c1x", frame.1.lookup "previousC1X")) =
        .ok (some (.native 1), some (.native 2)) ∧
    wrongPreviousThrough 9 = .error "state transition guard failed" := by
  constructor <;> with_unfolding_all rfl

end OpenZeppelinPort.ConfidentialTokenMintRunExamples
