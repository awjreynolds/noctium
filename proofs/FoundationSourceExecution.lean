import proofs.FoundationSourceBridge

/-! Select the named entrypoint in each independently interpreted source fixture.
The outer option records selection, the inner option records execution. A missing
operation must never satisfy a claim about a refused call. -/
namespace Noctium.FoundationSourceExecution

open FoundationSourceSyntax FoundationSourceBridge

def selectEntry (source : Program) (contractName entryName : String) : Option Entrypoint := do
  let contract ← interpret source
  guard (contract.name == contractName)
  let [op] := contract.entrypoints.filter (·.name == entryName) | none
  return op

def invoke (source : Program) (contractName entryName : String)
    (ctx : EvalContext) (env : EvalEnv) (initial : LedgerState) :
    Option (Except String (EvalEnv × LedgerState)) :=
  (selectEntry source contractName entryName).map fun op => op.run ctx env initial

def execute (source : Program) (contractName entryName : String)
    (ctx : EvalContext) (env : EvalEnv) (initial : LedgerState) :=
  (invoke source contractName entryName ctx env initial).map Except.toOption

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private theorem erase_circuit (ctx : EvalContext) (env : EvalEnv) (original erased : Circuit)
    (valid : original.validate (evaluationCapabilities ctx) = .ok ())
    (checked : erased.validate (evaluationCapabilities ctx) = .ok ())
    (args : erased.inputs = original.inputs.map fun i => { i with span := {} })
    (results : erased.outputs = original.outputs.map fun o => { o with span := {} })
    (checks : erased.constraints = original.constraints) :
    erased.run ctx env = original.run ctx env := by
  simp only [Circuit.run, valid, checked, args, results, checks,
    List.any_map, List.forIn_map, List.mapM_map, Function.comp_def]
  congr 8 <;> funext <;> congr 8 <;> funext <;> try (congr 8 <;> funext)
  all_goals split <;> first | rfl | split <;> rfl

section Bounded
open BoundedScalarsVerification

private def normalizedApply : Entrypoint :=
  (BoundedScalarsElaboration.eraseLocations BoundedScalars).entrypoints.headD applyEntry

theorem bounded_execution (env : EvalEnv) (initial : LedgerState) :
    invoke boundedScalars "BoundedScalars" "apply" context env initial =
      some (applyEntry.run context env initial) := by
  unfold invoke selectEntry
  rw [bounded]
  change some (normalizedApply.run context env initial) = _
  unfold Entrypoint.run
  rw [erase_circuit context env applyEntry.circuit normalizedApply.circuit
    (by with_unfolding_all rfl) (by with_unfolding_all rfl) rfl rfl rfl]
  with_unfolding_all rfl

theorem bounded_decision (expected prior : Fin 511) (left right : Fin 256) :
    execute boundedScalars "BoundedScalars" "apply" context
      (inputEnvironment ⟨expected, left, right⟩) (state prior) =
        some (BoundedScalarsElaboration.meaning expected prior left right) := by
  unfold execute
  rw [bounded_execution, ← BoundedScalarsElaboration.decision]
  rfl

end Bounded

section Claim
open PrivateClaimProofs

private def normalized : Entrypoint :=
  (PrivateClaimElaboration.eraseLocations PrivateClaim).entrypoints.headD claimEntry

private theorem validated (ctx : EvalContext) (domains : 3 < ctx.modulus) :
    normalized.circuit.validate (evaluationCapabilities ctx) = .ok () := by
  have hd1 : ¬ ctx.modulus ≤ 1 := by omega
  have hd2 : ¬ ctx.modulus ≤ 2 := by omega
  have hd3 : ¬ ctx.modulus ≤ 3 := Nat.not_le.mpr domains
  have hNames : (["root", "campaign", "suppliedNullifier", "secret", "sibling0", "sibling1",
      "direction0", "direction1"] : List String).eraseDups.length = 8 := by decide
  have hOutputs : (["nullifier"] : List String).eraseDups.length = 1 := by decide
  simp! [normalized, PrivateClaimElaboration.eraseLocations, PrivateClaim, claimRelation,
    Circuit.validate, evaluationCapabilities, Ty.validate, ScalarPolicy.validate,
    validateConstraints, Expr.validate, uniqueNames, hNames, hOutputs, hd1, hd2, hd3,
    Except.pure, Except.bind, Except.map]
  rfl

theorem claim_execution (ctx : EvalContext) (domains : 3 < ctx.modulus)
    (env : EvalEnv) (initial : LedgerState) :
    invoke privateClaim "PrivateClaim" "claim" ctx env initial =
      some (claimEntry.run ctx env initial) := by
  unfold invoke selectEntry
  rw [claim]
  change some (normalized.run ctx env initial) = _
  unfold Entrypoint.run
  rw [erase_circuit ctx env claimEntry.circuit normalized.circuit
    (source_circuit_validate ctx domains) (validated ctx domains) rfl rfl rfl]
  with_unfolding_all rfl

theorem claim_decision (ctx : EvalContext) (input : InputValues) (canonical : CanonicalInputs ctx input)
    (root campaign : Nat) (values : List (Nat × _root_.Bool))
    (rootBound : root < ctx.modulus) (campaignBound : campaign < ctx.modulus) :
    execute privateClaim "PrivateClaim" "claim" ctx (inputEnvironment input) (state root campaign values) =
      some (PrivateClaimElaboration.meaning ctx input root campaign values) := by
  unfold execute
  rw [claim_execution ctx canonical.domains, ← PrivateClaimElaboration.decision ctx input canonical
    root campaign values rootBound campaignBound]
  rfl

end Claim

theorem crossed_entrypoints :
    selectEntry boundedScalars "BoundedScalars" "claim" = none ∧
    selectEntry privateClaim "PrivateClaim" "apply" = none ∧
    selectEntry privateClaim "BoundedScalars" "claim" = none ∧
    selectEntry boundedScalars "PrivateClaim" "apply" = none := by
  unfold selectEntry
  rw [bounded, claim]
  exact ⟨rfl, rfl, rfl, rfl⟩

end Noctium.FoundationSourceExecution
