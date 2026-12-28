import proofs.ConfidentialTokenMintCaller
import proofs.ConfidentialTokenMintPairExamples
import Noctium.Compiler

/-! The caller trace is the source `TokenMinter.claimMint` entry compiled through
`Zkir.lowerPrunedEntrypoint` and serialized with the production native plan
writer. The theorem below covers the symbolic checked plan and its exact JSON
operation row. Rust's serde decoding and composition assembly are separately
exercised by the focused native replay script. -/

namespace OpenZeppelinPort.ConfidentialTokenMintCallerNative

open Noctium Noctium.Backend.Impact
open OpenZeppelinPort.ConfidentialTokenMintCaller

private def compilerEntry : Entrypoint := Passes.pruneEntrypoint callerEntry

private def compilerPlan : Plan :=
  match Backend.Impact.lower OpenZeppelinPort.TokenMinter.state compilerEntry with
  | .ok plan => plan
  | .error _ => {}

private def productionWrapper :=
  Backend.Zkir.lowerPrunedEntrypoint OpenZeppelinPort.TokenMinter.state compilerEntry

theorem caller_lowering_succeeds :
    (Backend.Impact.lower OpenZeppelinPort.TokenMinter.state compilerEntry).isOk = Bool.true := by
  decide +kernel

theorem caller_plan_lowered :
    Backend.Impact.lower OpenZeppelinPort.TokenMinter.state compilerEntry = .ok compilerPlan := by
  cases lowered : Backend.Impact.lower OpenZeppelinPort.TokenMinter.state compilerEntry with
  | error diagnostic =>
      have h := caller_lowering_succeeds
      simp [Except.isOk, Except.toBool, lowered] at h
  | ok plan =>
      simp [compilerPlan, lowered]

private theorem except_bind_ok {ε α β : Type} (x : Except ε α)
    (f : α → Except ε β) (value : β) :
    Except.bind x f = .ok value ↔ ∃ a, x = .ok a ∧ f a = .ok value := by
  cases x <;> simp [Except.bind]

theorem accepted_production_wrapper_plan_is_compiler_plan {plan relation}
    (accepted : productionWrapper = .ok (plan, relation)) : plan = compilerPlan := by
  unfold productionWrapper Backend.Zkir.lowerPrunedEntrypoint at accepted
  simp only [bind, except_bind_ok] at accepted
  rcases accepted with ⟨loweredPlan, planAccepted, nested, _, gate⟩
  cases produced : (Backend.Zkir.lowerEntrypointBody compilerEntry nested).run {} with
  | mk value result =>
      simp only [produced] at gate
      simp only [except_bind_ok] at gate
      rcases gate with ⟨expected, expectedAccepted, gate⟩
      rcases gate with ⟨emitted, emittedAccepted, finalAccepted⟩
      have outputAccepted :
          (Except.ok (loweredPlan, emitted) : Except Diagnostic (Plan × Lean.Json)) =
            .ok (plan, relation) := by
        exact finalAccepted
      have outputEq := Except.ok.inj outputAccepted
      have wrapperPlan : loweredPlan = plan := congrArg Prod.fst outputEq
      have compilerPlanAccepted : loweredPlan = compilerPlan :=
        Except.ok.inj (planAccepted.symm.trans caller_plan_lowered)
      exact wrapperPlan.symm.trans compilerPlanAccepted

theorem caller_plan_is_checked : compilerPlan.validate compilerEntry = .ok () :=
  Backend.Impact.lower_validated _ _ _ caller_plan_lowered

theorem caller_source_claim_effect :
    callerEntry.effects = [routeRead, claimEffect, incrementCount] :=
  actual_effects.2.1

theorem caller_plan_claim_operation :
    compilerPlan.operations[3]? =
      some (.claimContractCall (.ref "target") (.bytes32Literal mintSelector) commitment) := by
  with_unfolding_all rfl

theorem compiler_native_operations_claim_row :
    (((Compiler.nativeOperationsJson compilerPlan).getArr?.toOption.getD #[])[3]!) =
      Compiler.nativeOperationJson none
        (.claimContractCall (.ref "target") (.bytes32Literal mintSelector) commitment) := by
  with_unfolding_all rfl

def ledgerPlan : Lean.Json :=
  Compiler.nativePlanJson TargetProfile.current `OpenZeppelinPort.TokenMinter
    TokenMinter.state TokenMinter.constructor compilerEntry compilerPlan Bool.false

theorem production_plan_json_arguments :
    ledgerPlan = Compiler.nativePlanJson TargetProfile.current `OpenZeppelinPort.TokenMinter
      TokenMinter.state (some {
        parameters := [⟨"route", .scalar (.bytes 32)⟩]
        initializers := [⟨"route", .scalar (.bytes 32), .scalar (.ref (ty := .bytes 32) "route")⟩] }) compilerEntry compilerPlan Bool.false := by
  with_unfolding_all rfl

#guard ledgerPlan.getObjValD "constructor" ==
  (json% {"parameters":[{"name":"route","type":"Bytes<32>"}],
    "initializers":[{"state":"route","type":"Bytes<32>","value":{"kind":"scalarExpression",
      "expression":{"tag":"reference","name":"route"}}}]})

#guard ((ledgerPlan.getObjValD "circuit").getObjVal? "file").toOption.isNone

theorem production_plan_json_operations :
    ledgerPlan.getObjVal? "operations" =
      .ok (Compiler.nativeOperationsJson compilerPlan) := by
  exact Compiler.nativePlanJson_operations TargetProfile.current
    `OpenZeppelinPort.TokenMinter OpenZeppelinPort.TokenMinter.state OpenZeppelinPort.TokenMinter.constructor
    compilerEntry compilerPlan Bool.false []

theorem source_claim_prepared_visible_tuple (v : Valid ctx req target digest) :
    evaluateClaim ctx (bindings req target) claimEffect =
      .ok ⟨target, mintSelector, digest⟩ :=
  claim_prepared v

theorem wrong_target_visible_tuple (v : Valid ctx req target digest)
    (badTarget : List Nat) (different : badTarget ≠ target) :
    evaluateClaim ctx (bindings req target) claimEffect ≠
      .ok ⟨badTarget, mintSelector, digest⟩ := by
  rw [source_claim_prepared_visible_tuple v]
  intro accepted
  exact different (congrArg Claim.target (Except.ok.inj accepted)).symm

theorem wrong_selector_visible_tuple (v : Valid ctx req target digest)
    (badSelector : List Nat) (different : badSelector ≠ mintSelector) :
    evaluateClaim ctx (bindings req target) claimEffect ≠
      .ok ⟨target, badSelector, digest⟩ := by
  rw [source_claim_prepared_visible_tuple v]
  intro accepted
  exact different (congrArg Claim.selector (Except.ok.inj accepted)).symm

theorem wrong_commitment_visible_tuple (v : Valid ctx req target digest)
    (badCommitment : Nat) (different : badCommitment ≠ digest) :
    evaluateClaim ctx (bindings req target) claimEffect ≠
      .ok ⟨target, mintSelector, badCommitment⟩ := by
  rw [source_claim_prepared_visible_tuple v]
  intro accepted
  exact different (congrArg Claim.commitment (Except.ok.inj accepted)).symm

/-- This is the source-pair model's swapped-order negative. Runtime assembly
order is checked separately by the native replay. -/
theorem source_pair_rejects_swapped_caller_callee :
    OpenZeppelinPort.ConfidentialTokenMintPairExamples.Refused
      (OpenZeppelinPort.ConfidentialTokenMintPair.pair
        OpenZeppelinPort.ConfidentialTokenMintPairExamples.ctx
        OpenZeppelinPort.ConfidentialTokenMintPairExamples.reversed
        OpenZeppelinPort.ConfidentialTokenMintPairExamples.request
        OpenZeppelinPort.ConfidentialTokenMintPairExamples.inputs)
      OpenZeppelinPort.ConfidentialTokenMintPairExamples.before :=
  OpenZeppelinPort.ConfidentialTokenMintPairExamples.wrong_order.2

end OpenZeppelinPort.ConfidentialTokenMintCallerNative
