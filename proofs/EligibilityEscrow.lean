import examples.EligibilityEscrow
import Noctium.Verification.SourceEffects

namespace Noctium.EligibilityEscrowProof

open Verification

def release : Entrypoint := EligibilityEscrow.entrypoints[0]'(by decide)

theorem operation :
    release.name = "release" ∧ release.circuit = proveEligibility ∧
    release.circuit.inputs.map (fun x => (x.name, x.visibility)) =
      [("beneficiary", .public), ("tag", .public), ("credential", .private)] ∧
    Disclosure.entrypoint release = .ok () := by
  with_unfolding_all exact ⟨rfl, rfl, rfl, rfl⟩

abbrev maxAmount : Nat := 2 ^ 64 - 1

def inputs (beneficiary tag credential : Nat) : EvalEnv :=
  [("beneficiary", .native beneficiary), ("tag", .native tag), ("credential", .native credential)]

def escrow (registered locked credited payee : Nat) : LedgerState := {
  cells := [("payee", .native payee), ("credited", .uint maxAmount credited),
    ("locked", .uint maxAmount locked), ("eligibilityTag", .native registered)]
}

variable {ctx : EvalContext} {beneficiary tag credential registered locked credited payee : Nat}

structure Canonical (ctx : EvalContext) (beneficiary tag credential : Nat) : Prop where
  modulus : ctx.modulus = Field.modulus
  beneficiary : beneficiary < ctx.modulus
  tag : tag < ctx.modulus
  credential : credential < ctx.modulus

private theorem circuit_result (valid : Canonical ctx beneficiary tag credential)
    (outputs : EvalEnv) :
    release.circuit.run ctx (inputs beneficiary tag credential) = .ok outputs ↔
      ctx.poseidon2 17 credential beneficiary = .ok tag ∧ outputs = [] := by
  have validated : release.circuit.validate (evaluationCapabilities ctx) = .ok () := by
    unfold evaluationCapabilities
    rw [valid.modulus]
    with_unfolding_all rfl
  have domain : ¬ ctx.modulus ≤ 17 := by rw [valid.modulus]; decide
  unfold Circuit.run
  rw [validated]
  simp! [release, EligibilityEscrow, proveEligibility, inputs, uniqueNames, Value.as,
    Expr.eval, canonical_eq, valid.beneficiary, valid.tag, valid.credential, domain,
    sameValue_native_eq, runConstraints, Except.pure, Except.bind, Bind.bind, Pure.pure,
    show ["beneficiary", "tag", "credential"].eraseDups.length = 3 by decide]
  cases hash : ctx.poseidon2 17 credential beneficiary with
  | error message => simp [Except.bind]
  | ok digest =>
    by_cases matched : digest = tag
    · subst digest
      simp [Except.bind, Nat.not_le.mpr valid.tag]
    · by_cases large : ctx.modulus ≤ digest <;>
        simp [Except.bind, large, matched, beq_eq_false_iff_ne.mpr matched]

private theorem effects_result (valid : Canonical ctx beneficiary tag credential)
    (legacy : ctx.pagedBindings = []) (v2 : ctx.pagedBindingsV2 = [])
    (registeredOk : registered < ctx.modulus) (funds : locked ≤ maxAmount)
    (previous : credited ≤ maxAmount) (payee : Nat) :
    runEffectsWithGuardsAndEnv ctx release.effects release.effectGuards
      (inputs beneficiary tag credential) (escrow registered locked credited payee) =
      if registered = tag ∧ locked ≠ 0 ∧ credited = 0 then
        .ok ([("previousCredit", .uint maxAmount credited), ("funded", .uint maxAmount locked),
          ("registered", .native registered)] ++ inputs beneficiary tag credential,
          escrow registered 0 locked beneficiary)
      else .error "state transition guard failed" := by
  have wide : maxAmount < ctx.modulus := by rw [valid.modulus]; decide
  have amountOk := Nat.lt_of_le_of_lt funds wide
  have creditedOk := Nat.lt_of_le_of_lt previous wide
  have effects : ∀ env ledger,
      runEffectsWithGuardsAndEnv ctx release.effects release.effectGuards env ledger =
        runEffectsWithEnv ctx release.effects env ledger := by intros; rfl
  rw [effects]
  have doneEffects : ∀ env state, runEffectsWithEnv ctx [] env state = .ok (env, state) := by
    intros; rfl
  have positive : 0 < ctx.modulus := by rw [valid.modulus]; decide
  by_cases authorized : registered = tag <;>
    by_cases empty : locked = 0 <;>
    by_cases unpaid : credited = 0 <;>
    simp! [release, EligibilityEscrow, inputs, escrow,
      SourceEffects.runEffectsWithEnv_cons_unpaged ctx legacy v2, doneEffects, legacy,
      runEffectWithEnv, Expr.eval, Value.as, Value.pack, sameValue_native_eq, canonical_eq,
      registeredOk, valid.beneficiary, valid.tag, funds, previous, amountOk, creditedOk,
      show maxAmount ≤ ScalarPolicy.maxUint by decide, Except.bind, Except.pure, Bind.bind,
      Pure.pure, updateAssoc, Nat.not_le.mpr registeredOk, Nat.not_le.mpr valid.tag,
      Nat.not_le.mpr valid.beneficiary, Nat.not_le.mpr amountOk, Nat.not_le.mpr creditedOk,
      Nat.not_lt.mpr funds, Nat.not_lt.mpr previous, authorized, positive,
      Nat.ne_of_gt positive, empty, unpaid, beq_eq_false_iff_ne] <;> try rfl

/-- This covers the real entrypoint on the four-cell state above. Both directions
use the supplied hash oracle, including its failure and noncanonical cases.
No collision resistance or successful circuit run is assumed. -/
theorem release_iff (valid : Canonical ctx beneficiary tag credential)
    (registeredOk : registered < ctx.modulus) (funds : locked ≤ maxAmount)
    (previous : credited ≤ maxAmount) (payee : Nat) (outputs : EvalEnv) (after : LedgerState) :
    release.run ctx (inputs beneficiary tag credential) (escrow registered locked credited payee) =
        .ok (outputs, after) ↔
      ctx.poseidon2 17 credential beneficiary = .ok tag ∧ registered = tag ∧
      locked ≠ 0 ∧ credited = 0 ∧ outputs = [] ∧ after = escrow registered 0 locked beneficiary := by
  unfold Entrypoint.run
  rw [operation.2.2.2]
  cases execution : release.circuit.run ctx (inputs beneficiary tag credential) with
  | error message =>
    have failed : ctx.poseidon2 17 credential beneficiary ≠ .ok tag := by
      intro eligible
      have ok := (circuit_result valid []).mpr ⟨eligible, rfl⟩
      rw [execution] at ok
      contradiction
    simp [failed, Bind.bind, Except.bind]
  | ok publicOutputs =>
    obtain ⟨eligible, rfl⟩ := (circuit_result valid publicOutputs).mp execution
    let bound := {ctx with
      pagedBindings := release.pagedBindings
      pagedBindingsV2 := release.pagedBindingsV2}
    have boundValid : Canonical bound beneficiary tag credential :=
      ⟨valid.modulus, valid.beneficiary, valid.tag, valid.credential⟩
    change ((do
        let (_, next) ← runEffectsWithGuardsAndEnv bound release.effects release.effectGuards
          (inputs beneficiary tag credential) (escrow registered locked credited payee)
        pure ([], next)) : Except String (EvalEnv × LedgerState)) = .ok (outputs, after) ↔ _
    rw [effects_result boundValid rfl rfl registeredOk funds previous payee]
    split
    · rename_i holds
      simp [eligible, holds.1, holds.2.1, holds.2.2, Bind.bind, Except.bind, Pure.pure,
        Except.pure, eq_comm]
    · rename_i failed
      simp only [Except.bind, Bind.bind, reduceCtorEq, false_iff]
      exact fun h => failed ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Every successful transition conserves the two balances. No second
canonical request succeeds, even with different public or private inputs. -/
theorem release_once (valid : Canonical ctx beneficiary tag credential)
    (registeredOk : registered < ctx.modulus) (funds : locked ≤ maxAmount)
    (previous : credited ≤ maxAmount) {outputs : EvalEnv} {after : LedgerState}
    (success : release.run ctx (inputs beneficiary tag credential)
      (escrow registered locked credited payee) = .ok (outputs, after)) :
    after = escrow registered 0 (locked + credited) beneficiary ∧
      ∀ b t c, Canonical ctx b t c →
        ∀ result, release.run ctx (inputs b t c) after ≠ .ok result := by
  obtain ⟨_, _, _, rfl, _, rfl⟩ :=
    (release_iff valid registeredOk funds previous payee outputs after).mp success
  refine ⟨rfl, ?_⟩
  rintro b t c second ⟨result, finalState⟩ accepted
  have facts := (release_iff second registeredOk (Nat.zero_le _) funds beneficiary result
    finalState).mp accepted
  exact facts.2.2.1 rfl

/-- Small deterministic test double. The general results above quantify over
the caller's oracle. This fixture makes no cryptographic claim. -/
def testContext : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun domain secret recipient => .ok (domain + secret + recipient)
}

theorem funded_example :
    release.run testContext (inputs 7 33 9) (escrow 33 42 0 0) =
      .ok ([], escrow 33 0 42 7) := by
  with_unfolding_all rfl

theorem wrong_credential :
    release.run testContext (inputs 7 33 8) (escrow 33 42 0 0) =
      .error "circuit constraint failed" := by
  with_unfolding_all rfl

theorem wrong_registration :
    release.run testContext (inputs 7 33 9) (escrow 34 42 0 0) =
      .error "state transition guard failed" := by
  with_unfolding_all rfl

/-- Deliberately rejected specification. Even a registered credential with
a matching hash does not authorize a second credit. -/
theorem eligibility_alone_is_insufficient :
    ¬ (∀ b t c amount paid recipient, Canonical testContext b t c →
      testContext.poseidon2 17 c b = .ok t → amount ≤ maxAmount → paid ≤ maxAmount →
      ∃ result, release.run testContext (inputs b t c) (escrow t amount paid recipient) =
        .ok result) := by
  intro claimed
  have valid : Canonical testContext 7 33 9 := ⟨rfl, by decide, by decide, by decide⟩
  obtain ⟨result, accepted⟩ := claimed 7 33 9 0 42 7 valid rfl (by decide) (by decide)
  exact (release_once valid (by decide) (by decide) (by decide) funded_example).2
    7 33 9 valid result accepted

end Noctium.EligibilityEscrowProof
