import proofs.ConfidentialTokenMintGuarded
import proofs.ConfidentialTokenMintFrame

/-!
The initial environment includes supplied circuit outputs. These results cover
source effects only. They leave disclosure and return checks in Entrypoint.run,
recipient credit, encryption, authorization, privacy, native preservation and
atomic settlement open.
-/

namespace OpenZeppelinPort.ConfidentialTokenMintSupply

open Noctium

/-- The final write frames the state left by the recipient updates. Both
operands come from the environment and ledger entering the guarded run. The
mint context must keep `totalSupply` outside paged OpaqueBytes protected names. -/
theorem mint_guarded_representable (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (supply value : Nat) (env' : EvalEnv) (state' : LedgerState)
    (modulus : ctx.modulus = Field.modulus)
    (targetUnbound : totalSupplyTargetUnbound ctx)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (valueInput : env.lookup "value" = some (.uint uint128Max value))
    (supplyBound : supply ≤ uint128Max) (valueBound : value ≤ uint128Max)
    (success : runMintPrefix ctx env state = .ok (env', state'))
    (fits : supply + value ≤ uint128Max) :
    runMintEffects ctx env state =
      .ok (("oldSupply", .uint uint128Max supply) :: env',
        supplyUpdatedState state' (supply + value)) := by
  obtain ⟨supplyEq, valueEq⟩ := mint_prefix_preserves ctx env state env' state' success
  rw [mint_guarded_split, success]
  exact mint_supply_suffix_representable ctx env' state' supply value modulus
    (supplyEq.trans supplyCell) (valueEq.trans valueInput) supplyBound valueBound targetUnbound fits

/-- An overflowing sum fails at the checked cast after a successful prefix. -/
theorem mint_guarded_overflow (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (supply value : Nat) (env' : EvalEnv) (state' : LedgerState)
    (modulus : ctx.modulus = Field.modulus)
    (targetUnbound : totalSupplyTargetUnbound ctx)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (valueInput : env.lookup "value" = some (.uint uint128Max value))
    (supplyBound : supply ≤ uint128Max) (valueBound : value ≤ uint128Max)
    (success : runMintPrefix ctx env state = .ok (env', state'))
    (overflow : uint128Max < supply + value) :
    runMintEffects ctx env state = .error "scalar conversion exceeds unsigned bound" := by
  obtain ⟨supplyEq, valueEq⟩ := mint_prefix_preserves ctx env state env' state' success
  rw [mint_guarded_split, success]
  exact mint_supply_suffix_overflow ctx env' state' supply value modulus
    (supplyEq.trans supplyCell) (valueEq.trans valueInput) supplyBound valueBound targetUnbound overflow

/-- Every successful effects run in a context where `totalSupply` is unbound
from paged OpaqueBytes targets has an exact, representable supply increase.
No separate premise about the prefix or the intermediate state is needed. -/
theorem mint_guarded_success (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (supply value : Nat) (finalEnv : EvalEnv) (finalState : LedgerState)
    (modulus : ctx.modulus = Field.modulus)
    (targetUnbound : totalSupplyTargetUnbound ctx)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (valueInput : env.lookup "value" = some (.uint uint128Max value))
    (supplyBound : supply ≤ uint128Max) (valueBound : value ≤ uint128Max)
    (success : runMintEffects ctx env state = .ok (finalEnv, finalState)) :
    supply + value ≤ uint128Max ∧
      finalState.cells.lookup "totalSupply" = some (.uint uint128Max (supply + value)) := by
  cases pre : runMintPrefix ctx env state with
  | error message =>
    rw [mint_guarded_split, pre] at success
    contradiction
  | ok frame =>
    obtain ⟨env', state'⟩ := frame
    by_cases fits : supply + value ≤ uint128Max
    · rw [mint_guarded_representable ctx env state supply value env' state' modulus
        targetUnbound supplyCell valueInput supplyBound valueBound pre fits] at success
      cases success
      exact ⟨fits, by simp [supplyUpdatedState, updateAssoc]⟩
    · rw [mint_guarded_overflow ctx env state supply value env' state' modulus
        targetUnbound supplyCell valueInput supplyBound valueBound pre
        (Nat.lt_of_not_ge fits)] at success
      contradiction

end OpenZeppelinPort.ConfidentialTokenMintSupply
