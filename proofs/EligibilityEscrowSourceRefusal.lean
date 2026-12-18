import proofs.EligibilityEscrow

namespace Noctium.EligibilityEscrowSourceRefusal

open Verification EligibilityEscrowProof

/-- Public arguments and the exact four-cell source ledger. -/
structure Request where
  beneficiary : Nat
  tag : Nat
  registered : Nat
  locked : Nat
  credited : Nat
  payee : Nat

structure InScope (ctx : EvalContext) (request : Request) (credential : Nat) : Prop where
  canonical : Canonical ctx request.beneficiary request.tag credential
  registered : request.registered < ctx.modulus
  locked : request.locked ≤ maxAmount
  credited : request.credited ≤ maxAmount
  payee : request.payee < ctx.modulus

def outcome (ctx : EvalContext) (request : Request) (credential : Nat) :
    Except String (EvalEnv × LedgerState) :=
  release.run ctx (inputs request.beneficiary request.tag credential)
    (escrow request.registered request.locked request.credited request.payee)

def ready (ctx : EvalContext) (request : Request) (credential : Nat) : Prop :=
  ctx.poseidon2 17 credential request.beneficiary = .ok request.tag ∧
  request.registered = request.tag ∧ request.locked ≠ 0 ∧ request.credited = 0

def payout (request : Request) : EvalEnv × LedgerState :=
  ([], escrow request.registered 0 request.locked request.beneficiary)

def released (ctx : EvalContext) (request : Request) (credential : Nat) : _root_.Bool :=
  (outcome ctx request credential).isOk

/-- The source observation releases a decision on every call and includes the
payout only on success. Refusal reasons, callbacks, timing, and other host
observations are outside this projection. -/
def observe (ctx : EvalContext) (request : Request) (credential : Nat) :
    _root_.Bool × Option (EvalEnv × LedgerState) :=
  (released ctx request credential, (outcome ctx request credential).toOption)

theorem decision_exact {ctx request credential} (valid : InScope ctx request credential) :
    released ctx request credential = Bool.true ↔ ready ctx request credential := by
  unfold released
  constructor
  · intro accepted
    cases found : outcome ctx request credential with
    | error _ => simp [found, Except.isOk, Except.toBool] at accepted
    | ok result =>
      rcases result with ⟨outputs, after⟩
      have facts := (release_iff valid.canonical valid.registered valid.locked valid.credited
        request.payee outputs after).mp found
      exact ⟨facts.1, facts.2.1, facts.2.2.1, facts.2.2.2.1⟩
  · rintro ⟨eligible, registered, funded, unspent⟩
    have accepted : outcome ctx request credential = .ok (payout request) :=
      (release_iff valid.canonical valid.registered valid.locked valid.credited request.payee [] _).mpr
        ⟨eligible, registered, funded, unspent, rfl, rfl⟩
    rw [accepted]
    rfl

theorem observe_exact {ctx request credential} (valid : InScope ctx request credential) :
    observe ctx request credential =
      (released ctx request credential,
        if released ctx request credential then some (payout request) else none) := by
  unfold observe
  cases found : outcome ctx request credential with
  | error _ => simp [released, found, Except.isOk, Except.toBool, Except.toOption]
  | ok result =>
    rcases result with ⟨outputs, after⟩
    obtain ⟨_, _, _, _, rfl, rfl⟩ :=
      (release_iff valid.canonical valid.registered valid.locked valid.credited request.payee outputs after).mp found
    simp [released, found, Except.isOk, Except.toBool, Except.toOption, payout]

/-- For the same public request, state and oracle, the bounded observer
distinguishes credentials exactly when their release decisions differ. -/
theorem observe_eq_iff_same_decision {ctx request left right}
    (leftScope : InScope ctx request left) (rightScope : InScope ctx request right) :
    observe ctx request left = observe ctx request right ↔
      released ctx request left = released ctx request right := by
  constructor
  · exact congrArg Prod.fst
  · intro same
    rw [observe_exact leftScope, observe_exact rightScope, same]

private theorem circuit_exact {ctx : EvalContext} {beneficiary tag credential : Nat}
    (valid : Canonical ctx beneficiary tag credential) :
    release.circuit.run ctx (inputs beneficiary tag credential) =
      match ctx.poseidon2 17 credential beneficiary with
      | .error message => .error message
      | .ok digest =>
        if ctx.modulus ≤ digest then .error "hash oracle returned noncanonical value"
        else if digest = tag then .ok [] else .error "circuit constraint failed" := by
  have validated : release.circuit.validate (evaluationCapabilities ctx) = .ok () := by
    unfold evaluationCapabilities
    rw [valid.modulus]
    with_unfolding_all rfl
  have domain : ¬ctx.modulus ≤ 17 := by rw [valid.modulus]; decide
  unfold Circuit.run
  rw [validated]
  simp! [release, EligibilityEscrow, proveEligibility, inputs, uniqueNames, Value.as,
    Expr.eval, canonical_eq, valid.beneficiary, valid.tag, valid.credential, domain,
    sameValue_native_eq, runConstraints, Except.pure, Except.bind, Bind.bind, Pure.pure,
    show ["beneficiary", "tag", "credential"].eraseDups.length = 3 by decide]
  cases result : ctx.poseidon2 17 credential beneficiary with
  | error message => simp [Except.bind]
  | ok digest =>
    by_cases matchesTag : digest = tag
    · subst digest
      simp [Except.bind, Nat.not_le.mpr valid.tag]
    · by_cases outOfRange : ctx.modulus ≤ digest <;>
        simp [Except.bind, outOfRange, matchesTag, beq_eq_false_iff_ne.mpr matchesTag] <;> rfl

private theorem guard_error {ctx request credential}
    (valid : InScope ctx request credential)
    (eligible : ctx.poseidon2 17 credential request.beneficiary = .ok request.tag)
    (failed : ¬ (request.registered = request.tag ∧ request.locked ≠ 0 ∧ request.credited = 0)) :
    outcome ctx request credential = .error "state transition guard failed" := by
  rcases request with ⟨beneficiary, tag, registered, locked, credited, payee⟩
  obtain ⟨canonical, registeredOk, funds, previous, _⟩ := valid
  change Canonical ctx beneficiary tag credential at canonical
  dsimp only at registeredOk funds previous eligible failed
  have circuit : release.circuit.run ctx (inputs beneficiary tag credential) = .ok [] := by
    have notWide : ¬ctx.modulus ≤ tag := Nat.not_le.mpr canonical.tag
    simp [circuit_exact canonical, eligible, notWide]
  unfold outcome Entrypoint.run
  rw [operation.2.2.2, circuit]
  let bound := {ctx with pagedBindings := release.pagedBindings, pagedBindingsV2 := release.pagedBindingsV2}
  change ((do
    let (_, next) ← runEffectsWithGuardsAndEnv bound release.effects release.effectGuards
      (inputs beneficiary tag credential) (escrow registered locked credited payee)
    pure ([], next)) : Except String (EvalEnv × LedgerState)) = _
  change ((do
    let (_, next) ← runEffectsWithEnv bound release.effects
      (inputs beneficiary tag credential) (escrow registered locked credited payee)
    pure ([], next)) : Except String (EvalEnv × LedgerState)) = _
  have legacy : bound.pagedBindings = [] := rfl
  have v2 : bound.pagedBindingsV2 = [] := rfl
  have validBound : Canonical bound beneficiary tag credential :=
    ⟨canonical.modulus, canonical.beneficiary, canonical.tag, canonical.credential⟩
  have registeredBound : registered < bound.modulus := registeredOk
  have wide : maxAmount < bound.modulus := by rw [validBound.modulus]; decide
  have amountOk := Nat.lt_of_le_of_lt funds wide
  have creditedOk := Nat.lt_of_le_of_lt previous wide
  have positive : 0 < bound.modulus := by rw [validBound.modulus]; decide
  by_cases authorized : registered = tag <;>
    by_cases empty : locked = 0 <;>
    by_cases unpaid : credited = 0
  all_goals first
  | exact (failed ⟨authorized, empty, unpaid⟩).elim
  | simp! [release, EligibilityEscrow, inputs, escrow,
      SourceEffects.runEffectsWithEnv_cons_unpaged bound legacy v2, legacy,
      runEffectWithEnv, Expr.eval, Value.as, Value.pack, sameValue_native_eq, canonical_eq,
      registeredBound, validBound.beneficiary, validBound.tag, funds, previous, amountOk, creditedOk,
      show maxAmount ≤ ScalarPolicy.maxUint by decide, Except.bind, Except.pure, Bind.bind,
      Pure.pure, updateAssoc, Nat.not_le.mpr registeredBound, Nat.not_le.mpr validBound.tag,
      Nat.not_le.mpr validBound.beneficiary, Nat.not_le.mpr amountOk, Nat.not_le.mpr creditedOk,
      Nat.not_lt.mpr funds, Nat.not_lt.mpr previous, authorized, positive,
      Nat.ne_of_gt positive, empty, unpaid, beq_eq_false_iff_ne] <;> rfl

private theorem circuit_error {ctx request credential message}
    (failed : release.circuit.run ctx (inputs request.beneficiary request.tag credential) = .error message) :
    outcome ctx request credential = .error message := by
  unfold outcome Entrypoint.run
  rw [operation.2.2.2, failed]
  rfl

/-- Canonical calls expose distinct raw failure paths in precedence order.
The hash oracle can supply an arbitrary error string. A malformed digest,
a valid wrong digest, and a rejected ledger guard have the listed messages. -/
theorem raw_outcome_exact {ctx request credential} (valid : InScope ctx request credential) :
    outcome ctx request credential =
      match ctx.poseidon2 17 credential request.beneficiary with
      | .error message => .error message
      | .ok digest =>
        if ctx.modulus ≤ digest then .error "hash oracle returned noncanonical value"
        else if digest ≠ request.tag then .error "circuit constraint failed"
        else if request.registered = request.tag ∧ request.locked ≠ 0 ∧ request.credited = 0 then
          .ok (payout request)
        else .error "state transition guard failed" := by
  have circuit := circuit_exact valid.canonical
  cases result : ctx.poseidon2 17 credential request.beneficiary with
  | error reason =>
    apply circuit_error
    simpa only [result] using circuit
  | ok digest =>
    change outcome ctx request credential =
      if ctx.modulus ≤ digest then .error "hash oracle returned noncanonical value"
      else if digest ≠ request.tag then .error "circuit constraint failed"
      else if request.registered = request.tag ∧ request.locked ≠ 0 ∧ request.credited = 0 then
        .ok (payout request)
      else .error "state transition guard failed"
    by_cases wide : ctx.modulus ≤ digest
    · rw [ite_eq_left wide]
      apply circuit_error
      simpa [result, wide] using circuit
    · rw [ite_eq_right wide]
      by_cases wrong : digest ≠ request.tag
      · rw [ite_eq_left wrong]
        apply circuit_error
        simpa [result, wide, wrong] using circuit
      · rw [ite_eq_right wrong]
        have equal : digest = request.tag := Classical.byContradiction wrong
        subst digest
        split
        · rename_i guards
          exact (release_iff valid.canonical valid.registered valid.locked valid.credited request.payee [] _).mpr
            ⟨result, guards.1, guards.2.1, guards.2.2, rfl, rfl⟩
        · exact guard_error valid result (by assumption)

private def fixtureRequest : Request := ⟨7, 33, 33, 42, 0, 0⟩

private def fixtureContext : EvalContext :=
  {testContext with poseidon2 := fun domain credential beneficiary =>
    if credential = 10 then .error "fixture oracle refused"
    else testContext.poseidon2 domain credential beneficiary}

/-- With one public request and test oracle, credential 9 releases. Both
8 and 10 refuse, but their raw failure reasons distinguish the credentials. -/
theorem failure_reason_exceeds_decision :
    released fixtureContext fixtureRequest 9 = Bool.true ∧
    observe fixtureContext fixtureRequest 8 = (Bool.false, none) ∧
    observe fixtureContext fixtureRequest 10 = (Bool.false, none) ∧
    outcome fixtureContext fixtureRequest 8 = .error "circuit constraint failed" ∧
    outcome fixtureContext fixtureRequest 10 = .error "fixture oracle refused" := by
  with_unfolding_all exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem fixture_scope (credential : Nat) (canonicalCredential : credential < Field.modulus) :
    InScope fixtureContext fixtureRequest credential :=
  ⟨⟨rfl, by decide, by decide, canonicalCredential⟩, by decide, by decide, by decide, by decide⟩

/-- Even with permission to disclose the decision bit, an observer of raw
errors violates the bounded policy. Both compared calls are in scope. -/
theorem raw_error_policy_rejected :
    ¬ ∀ ctx request left right, InScope ctx request left → InScope ctx request right →
      released ctx request left = released ctx request right →
      outcome ctx request left = outcome ctx request right := by
  intro claimed
  obtain ⟨_, refusedLeft, refusedRight, failureLeft, failureRight⟩ := failure_reason_exceeds_decision
  have decisionEq := congrArg Prod.fst (refusedLeft.trans refusedRight.symm)
  have rawEq := claimed fixtureContext fixtureRequest 8 10
    (fixture_scope 8 (by decide)) (fixture_scope 10 (by decide)) decisionEq
  rw [failureLeft, failureRight] at rawEq
  exact (by decide : "circuit constraint failed" ≠ "fixture oracle refused") (Except.error.inj rawEq)

end Noctium.EligibilityEscrowSourceRefusal
