import Voucher
import Noctium.Verification
import Noctium.Verification.SourceEffects

namespace VoucherProof
open Noctium Verification

def redeem : Entrypoint := Voucher.entrypoints[0]'(by decide)

def inputs (tag amount code : Nat) : EvalEnv :=
  [("tag", .native tag), ("amount", .uint (2 ^ 32 - 1) amount), ("code", .native code)]

def state (tag remaining : Nat) : LedgerState :=
  { cells := [("remaining", .uint (2 ^ 32 - 1) remaining), ("voucherTag", .native tag)] }

def testContext : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun domain left right => .ok (domain + left + right)
}

theorem spends : redeem.run testContext (inputs 30 12 9) (state 30 42) = .ok ([], state 30 30) := by
  with_unfolding_all rfl
theorem wrong_code : (redeem.run testContext (inputs 30 12 8) (state 30 42)).isOk = Bool.false := by
  with_unfolding_all rfl
theorem wrong_tag : (redeem.run testContext (inputs 31 12 10) (state 30 42)).isOk = Bool.false := by
  with_unfolding_all rfl
theorem overdraw : (redeem.run testContext (inputs 30 43 9) (state 30 42)).isOk = Bool.false := by
  with_unfolding_all rfl

structure Canonical (ctx : EvalContext) (tag amount code : Nat) : Prop where
  modulus : ctx.modulus = Field.modulus
  tag : tag < ctx.modulus
  amount : amount ≤ 2 ^ 32 - 1
  code : code < ctx.modulus

theorem disclosed : Disclosure.entrypoint redeem = .ok () := by with_unfolding_all rfl

theorem circuit_result (valid : Canonical ctx tag amount code) (outputs : EvalEnv) :
    redeem.circuit.run ctx (inputs tag amount code) = .ok outputs ↔
      ctx.poseidon2 21 code 0 = .ok tag ∧ outputs = [] := by
  have validated : redeem.circuit.validate (evaluationCapabilities ctx) = .ok () := by
    unfold evaluationCapabilities
    rw [valid.modulus]
    with_unfolding_all rfl
  have domain : ¬ ctx.modulus ≤ 21 := by rw [valid.modulus]; decide
  have zero : 0 < ctx.modulus := by rw [valid.modulus]; decide
  have small : amount < ctx.modulus := by
    rw [valid.modulus]; exact Nat.lt_of_le_of_lt valid.amount (by decide)
  have amountOk := valid.amount
  unfold Circuit.run
  rw [validated]
  simp! [redeem, Voucher, redeemInputs, inputs,
    uniqueNames, Value.as, Expr.eval, canonical_eq, valid.tag, small, amountOk,
    valid.code, domain, zero, show ¬ ScalarPolicy.maxUint < 4294967295 by decide,
    sameValue_native_eq, runConstraints, Except.pure, Except.bind, Bind.bind, Pure.pure,
    show ["tag", "amount", "code"].eraseDups.length = 3 by decide]
  cases hash : ctx.poseidon2 21 code 0 with
  | error message => simp [Except.bind]
  | ok digest =>
    by_cases matched : digest = tag
    · subst digest
      simp [Except.bind, Nat.not_le.mpr valid.tag]
    · by_cases large : ctx.modulus ≤ digest <;>
        simp [Except.bind, large, matched, beq_eq_false_iff_ne.mpr matched]

theorem effects_result (valid : Canonical ctx tag amount code)
    (legacy : ctx.pagedBindings = []) (v2 : ctx.pagedBindingsV2 = [])
    (registeredOk : registered < ctx.modulus) (remainingOk : remaining ≤ 2 ^ 32 - 1) :
    (runEffectsWithGuardsAndEnv ctx redeem.effects redeem.effectGuards (inputs tag amount code)
      (state registered remaining)).map Prod.snd =
      if registered = tag then
        if remaining < amount then .error "unsigned subtraction underflow"
        else .ok (state registered (remaining - amount))
      else .error "state transition guard failed" := by
  have effects : ∀ env ledger,
      runEffectsWithGuardsAndEnv ctx redeem.effects redeem.effectGuards env ledger =
        runEffectsWithEnv ctx redeem.effects env ledger := by intros; rfl
  rw [effects]
  have doneEffects : ∀ env state, runEffectsWithEnv ctx [] env state = .ok (env, state) := by
    intros; rfl
  have width {value : Nat} (bound : value ≤ 2 ^ 32 - 1) :
      ¬ 4294967295 < value ∧ ¬ ctx.modulus ≤ value := by
    have field : 4294967295 < ctx.modulus := by rw [valid.modulus]; decide
    omega
  have amountWidth := width valid.amount
  have remainingWidth := width remainingOk
  have differenceWidth := width (Nat.le_trans (Nat.sub_le remaining amount) remainingOk)
  by_cases tagMatches : registered = tag <;> by_cases short : remaining < amount <;>
    simp! [redeem, Voucher, inputs, state,
      SourceEffects.runEffectsWithEnv_cons_unpaged ctx legacy v2, doneEffects,
      runEffectWithEnv, Expr.eval, Value.as, Value.pack, canonical_eq,
      sameValue_native_eq, valid.tag, valid.code, registeredOk,
      amountWidth, remainingWidth, differenceWidth, Nat.not_le.mp differenceWidth.2,
      show 4294967295 ≤ ScalarPolicy.maxUint by decide,
      Nat.not_le.mpr valid.tag, Nat.not_le.mpr registeredOk,
      show ¬ ScalarPolicy.maxUint < 4294967295 by decide,
      updateAssoc, legacy, v2, beq_eq_false_iff_ne, Except.pure, Except.bind,
      Bind.bind, Pure.pure, Except.map, tagMatches, short]
  · rfl
  · rw [ite_eq_left (by omega : remaining ≤ 4294967295 + amount)]
    rfl
  all_goals rfl

/-- A redemption succeeds exactly when the code opens the registered tag and
the voucher holds enough. It then takes the amount and changes nothing else. -/
theorem redeem_iff (valid : Canonical ctx tag amount code)
    (registeredOk : registered < ctx.modulus) (remainingOk : remaining ≤ 2 ^ 32 - 1)
    (outputs : EvalEnv) (after : LedgerState) :
    redeem.run ctx (inputs tag amount code) (state registered remaining) = .ok (outputs, after) ↔
      ctx.poseidon2 21 code 0 = .ok tag ∧ registered = tag ∧ amount ≤ remaining ∧
      outputs = [] ∧ after = state registered (remaining - amount) := by
  unfold Entrypoint.run
  rw [disclosed]
  cases execution : redeem.circuit.run ctx (inputs tag amount code) with
  | error message =>
    have rejected : ctx.poseidon2 21 code 0 ≠ .ok tag := by
      intro opened
      rw [(circuit_result valid []).mpr ⟨opened, rfl⟩] at execution
      contradiction
    simp [rejected, Bind.bind, Except.bind]
  | ok published =>
    obtain ⟨opened, rfl⟩ := (circuit_result valid published).mp execution
    let bound := {ctx with
      pagedBindings := redeem.pagedBindings
      pagedBindingsV2 := redeem.pagedBindingsV2}
    have effects := effects_result (ctx := bound) (registered := registered)
      (remaining := remaining) ⟨valid.modulus, valid.tag, valid.amount, valid.code⟩ rfl rfl
      registeredOk remainingOk
    change ((do
        let (_, next) ← runEffectsWithGuardsAndEnv bound redeem.effects redeem.effectGuards
          (inputs tag amount code) (state registered remaining)
        pure ([], next)) : Except String (EvalEnv × LedgerState)) = .ok (outputs, after) ↔ _
    cases frame : runEffectsWithGuardsAndEnv bound redeem.effects redeem.effectGuards
        (inputs tag amount code) (state registered remaining) with
    | error message =>
      rw [frame] at effects
      by_cases matched : registered = tag <;> by_cases short : remaining < amount <;>
        simp_all [Except.map, Bind.bind, Except.bind]
      omega
    | ok result =>
      rw [frame] at effects
      by_cases matched : registered = tag <;> by_cases short : remaining < amount <;>
        simp_all [Except.map, Bind.bind, Except.bind, Pure.pure, Except.pure, eq_comm]

def initial (before : LedgerState) : Prop :=
  ∃ tag remaining, tag < Field.modulus ∧ remaining ≤ 2 ^ 32 - 1 ∧ before = state tag remaining

def invariant : LedgerState → Prop := initial

def precondition (ctx : EvalContext) (supplied : EvalEnv) (_before : LedgerState) : Prop :=
  ∃ tag amount code, supplied = inputs tag amount code ∧ Canonical ctx tag amount code

def enabled (ctx : EvalContext) (supplied : EvalEnv) (before : LedgerState) : Prop :=
  ∃ tag amount code remaining, supplied = inputs tag amount code ∧
    before = state tag remaining ∧ ctx.poseidon2 21 code 0 = .ok tag ∧ amount ≤ remaining

/-- The tag is kept, and the balance falls by the public amount without going below zero. -/
def postcondition (_ctx : EvalContext) (supplied : EvalEnv) (before : LedgerState)
    (_outputs : EvalEnv) (after : LedgerState) : Prop :=
  ∃ amount remaining,
    supplied.lookup "amount" = some (.uint (2 ^ 32 - 1) amount) ∧ amount ≤ remaining ∧
    before.cells.lookup "remaining" = some (.uint (2 ^ 32 - 1) remaining) ∧
    after.cells.lookup "remaining" = some (.uint (2 ^ 32 - 1) (remaining - amount)) ∧
    after.cells.lookup "voucherTag" = before.cells.lookup "voucherTag"

def specification : Specification :=
  { initial, invariant, precondition, enabled, postcondition }

def policy : AuditPolicy := {
  subject := { contract := Voucher, entrypoint := ⟨0, by decide⟩, specification }
  privacy := { releases := .none, scope := .successfulOnly }
  functionalGuarantee := "The clauses of postcondition."
  privacyGuarantee := "Not part of this exercise."
}

theorem covers_states (tag remaining : Nat) (tagOk : tag < Field.modulus)
    (remainingOk : remaining ≤ 2 ^ 32 - 1) : initial (state tag remaining) :=
  ⟨tag, remaining, tagOk, remainingOk, rfl⟩

theorem covers_requests (ctx : EvalContext) (tag amount code : Nat) (before : LedgerState)
    (modulus : ctx.modulus = Field.modulus) (tagOk : tag < Field.modulus)
    (amountOk : amount ≤ 2 ^ 32 - 1) (codeOk : code < Field.modulus) :
    precondition ctx (inputs tag amount code) before :=
  ⟨tag, amount, code, rfl, modulus, modulus ▸ tagOk, amountOk, modulus ▸ codeOk⟩

theorem covers_honest (ctx : EvalContext) (tag amount code remaining : Nat)
    (opened : ctx.poseidon2 21 code 0 = .ok tag) (enough : amount ≤ remaining) :
    enabled ctx (inputs tag amount code) (state tag remaining) :=
  ⟨tag, amount, code, remaining, rfl, rfl, opened, enough⟩

theorem functional : FunctionalObligation policy := by
  refine ⟨fun _ holds => holds, ?_, ?_, ?_⟩
  · rintro ctx _ _ outputs after ⟨registered, remaining, registeredOk, remainingOk, rfl⟩
      ⟨tag, amount, code, rfl, valid⟩ run
    have registeredSmall : registered < ctx.modulus := by rw [valid.modulus]; exact registeredOk
    obtain ⟨_, _, enough, _, rfl⟩ :=
      (redeem_iff valid registeredSmall remainingOk outputs after).mp run
    exact ⟨⟨amount, remaining, rfl, enough, rfl, rfl, rfl⟩,
      registered, remaining - amount, registeredOk,
      Nat.le_trans (Nat.sub_le remaining amount) remainingOk, rfl⟩
  · rintro ctx _ _ ⟨registered, remaining, registeredOk, remainingOk, stored⟩
      ⟨tag, amount, code, rfl, valid⟩ ⟨tag', amount', code', remaining', same, rfl, opened, enough⟩
    simp only [inputs, List.cons.injEq, Prod.mk.injEq, Value.native.injEq, true_and,
      and_true] at same
    obtain ⟨rfl, amounts, rfl⟩ := same
    injection amounts with _ amounts
    subst amount'
    simp only [state, LedgerState.mk.injEq, List.cons.injEq, Prod.mk.injEq, true_and,
      and_true] at stored
    obtain ⟨balances, _⟩ := stored
    injection balances with _ balances
    subst remaining'
    exact ⟨[], state tag (remaining - amount),
      (redeem_iff valid valid.tag remainingOk _ _).mpr ⟨opened, rfl, enough, rfl, rfl⟩⟩
  · exact ⟨testContext, inputs 30 12 9, state 30 42, ⟨30, 42, by decide, by decide, rfl⟩,
      ⟨30, 12, 9, rfl, rfl, by decide, by decide, by decide⟩,
      ⟨30, 12, 9, 42, rfl, rfl, rfl, by decide⟩⟩

theorem rejects_free_redemption :
    ¬ postcondition testContext (inputs 30 12 9) (state 30 42) [] (state 30 42) := by
  rintro ⟨amount, remaining, supplied, _, before, after, _⟩
  cases supplied
  cases before
  exact absurd after (by decide)

theorem rejects_new_tag :
    ¬ postcondition testContext (inputs 30 12 9) (state 30 42) [] (state 31 30) := by
  rintro ⟨_, _, _, _, _, _, kept⟩
  exact absurd kept (by decide)

/-- Rejected on purpose. A failed redemption tells an observer the code was wrong. -/
theorem all_outcomes_refuted :
    ¬ PrivacyCorrect policy.subject { releases := .none, scope := .allOutcomes } := by
  intro proposed
  let request (code : Nat) : Invocation := ⟨testContext, inputs 30 12 code, state 30 42⟩
  have admissible (code : Nat) (small : code < Field.modulus) :
      policy.subject.admissible (request code) :=
    ⟨⟨30, 42, by decide, by decide, rfl⟩,
      30, 12, code, rfl, rfl, (by decide : 30 < Field.modulus), by decide, small⟩
  have same := proposed (request 9) (request 8) (admissible 9 (by decide))
    (admissible 8 (by decide)) ⟨rfl, rfl, rfl⟩ trivial trivial
  change redeem.run testContext (inputs 30 12 9) (state 30 42) =
    redeem.run testContext (inputs 30 12 8) (state 30 42) at same
  have failed := wrong_code
  rw [← same, spends] at failed
  contradiction

end VoucherProof
