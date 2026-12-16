import proofs.ConfidentialTokenMintRun
import proofs.ConfidentialTokenMintRunExamples

namespace OpenZeppelinPort.ConfidentialTokenMintSupply

open Noctium
open OpenZeppelinPort.ConfidentialTokenMintRunExamples

private theorem mint_disclosure_valid : Disclosure.entrypoint mintEntry = .ok () := by
  with_unfolding_all rfl

/-- Once the actual mint circuit succeeds, any exact error from its guarded
effects propagates through `Entrypoint.run`. The error result has no returned
environment or successor ledger state. This records evaluator behavior; it
does not claim transaction rollback by an external ledger. -/
theorem mint_run_effect_error (ctx : EvalContext) (env outputs : EvalEnv)
    (state : LedgerState) (message : String)
    (circuit : mintEntry.circuit.run ctx env = .ok outputs)
    (failure : runMintEffects (mintEffectContext ctx) (outputs ++ env)
      (mintInitial state) = .error message) :
    mintEntry.run ctx env state = .error message := by
  unfold Entrypoint.run Entrypoint.evalReturns
  rw [mint_disclosure_valid, mint_returns_empty, circuit]
  rw [mint_entry_no_paged_bindings, mint_entry_no_paged_bindings_v2]
  change (runMintEffects (mintEffectContext ctx) (outputs ++ env) (mintInitial state) >>= fun frame =>
    Except.ok (outputs ++ [], frame.2)) = .error message
  rw [failure]
  rfl

/-- A failed actual mint prefix returns its exact evaluator error through the
complete source entrypoint, without a successor frame. -/
theorem mint_run_prefix_error (ctx : EvalContext) (env outputs : EvalEnv)
    (state : LedgerState) (message : String)
    (circuit : mintEntry.circuit.run ctx env = .ok outputs)
    (failure : runMintPrefix (mintEffectContext ctx) (outputs ++ env)
      (mintInitial state) = .error message) :
    mintEntry.run ctx env state = .error message := by
  apply mint_run_effect_error ctx env outputs state message circuit
  exact mint_guarded_prefix_error (mintEffectContext ctx) (outputs ++ env)
    (mintInitial state) message failure

/-- If the actual guarded prefix succeeds but the checked UInt128 supply cast
overflows, the complete source entrypoint returns the cast error and no
successor frame. -/
theorem mint_run_supply_overflow (ctx : EvalContext) (env outputs : EvalEnv)
    (state : LedgerState) (supply value : Nat) (prefEnv : EvalEnv)
    (prefState : LedgerState)
    (modulus : ctx.modulus = Field.modulus)
    (supplyCell : (mintInitial state).cells.lookup "totalSupply" =
      some (.uint uint128Max supply))
    (valueInput : (outputs ++ env).lookup "value" =
      some (.uint uint128Max value))
    (supplyBound : supply ≤ uint128Max) (valueBound : value ≤ uint128Max)
    (circuit : mintEntry.circuit.run ctx env = .ok outputs)
    (prefixSuccess : runMintPrefix (mintEffectContext ctx) (outputs ++ env)
      (mintInitial state) = .ok (prefEnv, prefState))
    (overflow : uint128Max < supply + value) :
    mintEntry.run ctx env state =
      .error "scalar conversion exceeds unsigned bound" := by
  apply mint_run_effect_error ctx env outputs state
    "scalar conversion exceeds unsigned bound" circuit
  exact mint_guarded_overflow (mintEffectContext ctx) (outputs ++ env)
    (mintInitial state) supply value prefEnv prefState modulus
    (by simp [mintEffectContext, totalSupplyTargetUnbound]) supplyCell valueInput
    supplyBound valueBound prefixSuccess overflow

/-- Concrete full-source control: the fixture reaches the successful mint
prefix at total supply `uint128Max`, then the source cast rejects `+1`. -/
private theorem overflow_prefix_is_ok :
    (runMintPrefix (mintEffectContext testContext) (expectedOutputs ++ inputs 6 1)
      (mintInitial (initial uint128Max))).isOk = Bool.true := by
  with_unfolding_all rfl

private theorem overflow_prefix_succeeds :
    ∃ prefEnv prefState,
      runMintPrefix (mintEffectContext testContext) (expectedOutputs ++ inputs 6 1)
        (mintInitial (initial uint128Max)) = .ok (prefEnv, prefState) := by
  have prefixOk := overflow_prefix_is_ok
  cases result : runMintPrefix (mintEffectContext testContext)
      (expectedOutputs ++ inputs 6 1) (mintInitial (initial uint128Max)) with
  | error message => simp [result, Except.isOk, Except.toBool] at prefixOk
  | ok frame => exact ⟨frame.1, frame.2, by simp⟩

theorem mint_run_overflow_via_effect_lift :
    mintEntry.run testContext (inputs 6 1) (initial uint128Max) =
      .error "scalar conversion exceeds unsigned bound" := by
  obtain ⟨prefEnv, prefState, prefixSuccess⟩ := overflow_prefix_succeeds
  obtain ⟨_, circuitSuccess, _⟩ := mint_run_steps testContext (inputs 6 1)
    (initial (uint128Max - 1)) expectedOutputs expectedState mint_run_at_cap
  exact mint_run_supply_overflow testContext (inputs 6 1) expectedOutputs
    (initial uint128Max) uint128Max 1 prefEnv prefState rfl
    (by rfl) (by rfl) (by omega) (by decide) circuitSuccess prefixSuccess
    (by omega)

#print axioms mint_run_effect_error
#print axioms mint_run_prefix_error
#print axioms mint_run_supply_overflow
#print axioms mint_run_overflow_via_effect_lift

end OpenZeppelinPort.ConfidentialTokenMintSupply
