import proofs.ConfidentialTokenBurnFromEpochSuccess
import proofs.ConfidentialTokenApproveHistory

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.EpochHistory

open Noctium ConfidentialTokenMintSupply MintTrace EpochTrace EpochInitialization
open ConfidentialTokenApprove (Burns)
open SourceEncoding (priorAt)

variable {ctx : EvalContext} {env outputs : EvalEnv} {state next final : LedgerState}
  {owner spender : List Nat} {prior : Option Nat}

private theorem ref_epoch {x : Nat}
    (run : (Expr.ref "spendEpoch" : Expr (.uint maximum)).eval ctx env = .ok x) :
    env.lookup "spendEpoch" = some (.uint maximum x) := by
  rw [Expr.eval.eq_65] at run
  split at run <;> try contradiction
  next raw lookup =>
    split at run <;> try contradiction
    next value obtained =>
      dsimp only at run
      split at run <;> try contradiction
      cases run
      rw [lookup]
      cases raw <;> simp [Value.as] at obtained ⊢ <;> simp_all

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem requested (run : burnFromEntry.run ctx env state = .ok (outputs,next)) :
    ∃ n, env.lookup "spendEpoch" = some (.uint maximum n) := by
  obtain ⟨values,circuit⟩ := circuit_success run
  obtain ⟨_,_,_,_,_,_,_,steps,_⟩ := burnFrom_witness_limit ctx env values circuit
  have splitSteps : limitSteps = limitSteps.take 8 ++
      (⟨"$helper8",.uint maximum,.ref "spendEpoch"⟩ :: limitSteps.drop 9) := by
    with_unfolding_all rfl
  rw [splitSteps, ConfidentialTokenMintBalanceConstruction.extend_append] at steps
  obtain ⟨middle,pre,rest⟩ := bind_ok steps
  obtain ⟨n,atEpoch,_⟩ := extendCons rest
  exact ⟨n,(unshadowed "spendEpoch" (by with_unfolding_all rfl) pre).symm.trans (ref_epoch atEpoch)⟩

theorem stored_prior {n : Nat} (stored : Stored state owner spender (some n)) :
    priorAt state owner spender (some n) := by
  obtain ⟨parents,children,root,outer,inner⟩ := stored
  exact ⟨parents,root,Or.inr ⟨children,outer,inner⟩⟩

theorem step (initial : priorAt state owner spender prior)
    (fromAt : env.lookup "fromAddress" = some (.bytes 32 owner))
    (spenderAt : env.lookup "spenderId" = some (.bytes 32 spender))
    (run : burnFromEntry.run ctx env state = .ok (outputs,next)) :
    env.lookup "spendEpoch" = some (.uint maximum (prior.getD 0 + 1)) ∧
    prior.getD 0 + 1 ≤ maximum ∧ Stored next owner spender (some (prior.getD 0 + 1)) := by
  obtain ⟨n,requestedAt⟩ := requested run
  obtain ⟨rfl,small,stored⟩ := EpochSuccess.advance
    (request := n) ⟨fromAt,spenderAt,requestedAt⟩ initial run
  exact ⟨requestedAt,small,stored⟩

/-- A second call with the same owner, spender and requested counter fails
even if the amount, seed and other private inputs change. -/
theorem replay_rejected {again : EvalEnv} (initial : priorAt state owner spender prior)
    (fromAt : env.lookup "fromAddress" = some (.bytes 32 owner))
    (spenderAt : env.lookup "spenderId" = some (.bytes 32 spender))
    (run : burnFromEntry.run ctx env state = .ok (outputs,next))
    (sameOwner : again.lookup "fromAddress" = env.lookup "fromAddress")
    (sameSpender : again.lookup "spenderId" = env.lookup "spenderId")
    (sameEpoch : again.lookup "spendEpoch" = env.lookup "spendEpoch") :
    ¬ ∃ out successor, burnFromEntry.run ctx again next = .ok (out,successor) := by
  obtain ⟨epochAt,_,stored⟩ := step initial fromAt spenderAt run
  exact EpochSuccess.stale (request := prior.getD 0 + 1)
    ⟨sameOwner.trans fromAt,sameSpender.trans spenderAt,sameEpoch.trans epochAt⟩
    (stored_prior stored) (Or.inl (Nat.ne_of_lt (Nat.lt_succ_self _)))

theorem history {values : List Nat} (initial : priorAt state owner spender prior)
    (runs : Burns ctx owner spender state values final) :
    values = [] ∧ final = state ∨
      prior.getD 0 + values.length ≤ maximum ∧
      Stored final owner spender (some (prior.getD 0 + values.length)) := by
  induction runs generalizing prior with
  | nil => exact Or.inl ⟨rfl,rfl⟩
  | cons fromAt spenderAt _ run _ ih =>
    obtain ⟨_,bound,stored⟩ := step initial fromAt spenderAt run
    right
    rw [List.length_cons]
    rcases ih (stored_prior stored) with ⟨rfl,rfl⟩ | ⟨small,doneRun⟩
    · exact ⟨bound,stored⟩
    · simp only [Option.getD_some] at small doneRun
      rw [← Nat.add_assoc, Nat.add_right_comm]
      exact ⟨small,doneRun⟩

theorem exhausted {values : List Nat} (initial : priorAt state owner spender (some maximum))
    (runs : Burns ctx owner spender state values final) :
    values = [] ∧ final = state := by
  cases runs with
  | nil => exact ⟨rfl,rfl⟩
  | cons fromAt spenderAt _ run _ =>
    have bound := (step initial fromAt spenderAt run).2.1
    exact False.elim (Nat.not_succ_le_self maximum bound)

end OpenZeppelinPort.ConfidentialTokenBurnFrom.EpochHistory
