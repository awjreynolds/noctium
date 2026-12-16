import proofs.ConfidentialTokenMintRun
import proofs.ConfidentialTokenMintRunExamples

namespace OpenZeppelinPort.ConfidentialTokenMintObserver

open Noctium OpenZeppelinPort.ConfidentialTokenMintSupply

/- The observer sees only the public totalSupply cell immediately before and
after one successful source mint. This excludes other ledger fields, circuit
outputs, failed calls, timing, host traffic, proof bytes and ledger finality.
In particular, treating value as a private input does not hide the increase. -/

def observe (before after : LedgerState) : Option Value × Option Value :=
  (before.cells.lookup "totalSupply", after.cells.lookup "totalSupply")

/-- Reject absent, malformed, out-of-range or decreasing supply readings. -/
def recoverAmount : Option Value × Option Value → Option Nat
  | (some (.uint preMax pre), some (.uint postMax post)) =>
    if preMax = uint128Max ∧ postMax = uint128Max ∧ pre ≤ post ∧ post ≤ uint128Max then
      some (post - pre)
    else none
  | _ => none

/-- Only the initial supply and the value input are fixed. Each run has its
own context, other inputs, circuit outputs and remaining ledger contents. -/
def SuccessfulMint (before after : LedgerState) (supply amount : Nat) : Prop :=
  before.cells.lookup "totalSupply" = some (.uint uint128Max supply) ∧
  supply ≤ uint128Max ∧ amount ≤ uint128Max ∧
  ∃ (ctx : EvalContext) (env outputs : EvalEnv),
    ctx.modulus = Field.modulus ∧
    env.lookup "value" = some (.uint uint128Max amount) ∧
    mintEntry.run ctx env before = .ok (outputs, after)

variable {before after otherBefore otherAfter : LedgerState}
  {supply amount otherSupply otherAmount : Nat}

theorem mint_observation (run : SuccessfulMint before after supply amount) :
    observe before after =
      (some (.uint uint128Max supply), some (.uint uint128Max (supply + amount))) ∧
    supply + amount ≤ uint128Max := by
  obtain ⟨supplyCell, supplyBound, amountBound, ctx, env, outputs, modulus, input, success⟩ := run
  obtain ⟨fits, written, _⟩ := mint_run_success ctx env before outputs after supply amount
    modulus supplyCell input supplyBound amountBound success
  exact ⟨Prod.ext supplyCell written, fits⟩

/-- Recover the exact source amount without consulting the input environment. -/
theorem mint_amount_recovered (run : SuccessfulMint before after supply amount) :
    recoverAmount (observe before after) = some amount := by
  obtain ⟨seen, fits⟩ := mint_observation run
  rw [seen]
  simp [recoverAmount, fits]

/-- Two successful source calls produce the same pair of public supplies
exactly when they started with equal supplies and minted equal amounts. -/
theorem mint_observation_eq_iff (left : SuccessfulMint before after supply amount)
    (right : SuccessfulMint otherBefore otherAfter otherSupply otherAmount) :
    observe before after = observe otherBefore otherAfter ↔
      supply = otherSupply ∧ amount = otherAmount := by
  constructor
  · intro equal
    have first := congrArg Prod.fst equal
    rw [(mint_observation left).1, (mint_observation right).1] at first
    have recovered := congrArg recoverAmount equal
    rw [mint_amount_recovered left, mint_amount_recovered right] at recovered
    exact ⟨by simpa using first, Option.some.inj recovered⟩
  · rintro ⟨rfl, rfl⟩
    rw [(mint_observation left).1, (mint_observation right).1]

open OpenZeppelinPort.ConfidentialTokenMintRunExamples in
/-- The concrete checked mint exposes its one-unit increase at the cap. -/
theorem mint_example_recovers_one :
    recoverAmount (observe (initial (uint128Max - 1)) expectedState) = some 1 := by
  apply mint_amount_recovered (supply := uint128Max - 1)
  exact ⟨by with_unfolding_all rfl, Nat.sub_le _ _, by decide, testContext,
    inputs 6 1, expectedOutputs, rfl, by with_unfolding_all rfl, mint_run_at_cap⟩

-- Truncated subtraction alone would incorrectly report a zero-value mint.
example : recoverAmount (some (.uint uint128Max 7), some (.uint uint128Max 6)) = none := by
  rfl

end OpenZeppelinPort.ConfidentialTokenMintObserver
