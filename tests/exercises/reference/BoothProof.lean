import Booth

namespace BoothProof
open Noctium Terms Verification

def sell : Entrypoint := Booth.entrypoints[0]'(by decide)

def state (address : List Nat) (sold : Nat) : LedgerState :=
  { cells := [("sold", .uint most sold), ("quota", .bytes 32 address)] }

def address : List Nat := List.replicate 32 1

theorem sells_twelve : callerStep testContext sell ⟨address, 5, 12⟩ (state address 3) =
    some (⟨address, takeSelector, 12⟩, state address 15) := by
  with_unfolding_all rfl

private theorem width {ctx : EvalContext} (admitted : Admitted ctx) {value : Nat}
    (bound : value ≤ most) : ¬ 4294967295 < value ∧ ¬ ctx.modulus ≤ value := by
  have field : 4294967295 < ctx.modulus := by rw [admitted.modulus]; decide
  have bound : value ≤ 4294967295 := bound
  omega

private theorem circuit_ok {ctx : EvalContext} (admitted : Admitted ctx) {opening count : Nat}
    (openingOk : opening < Field.modulus) (countOk : count ≤ most) :
    sell.circuit.run ctx [("opening", .native opening), ("count", .uint most count)] = .ok [] := by
  have validated : sell.circuit.validate (evaluationCapabilities ctx) = .ok () := by
    unfold evaluationCapabilities
    rw [admitted.modulus]
    with_unfolding_all rfl
  have openingField : ¬ ctx.modulus ≤ opening := by
    rw [admitted.modulus]; exact Nat.not_le.mpr openingOk
  unfold Circuit.run
  rw [validated]
  simp! [sell, Booth, sellInputs, uniqueNames, Value.as, canonical_eq, width admitted countOk,
    openingField, Nat.not_le.mp openingField,
    show ¬ ScalarPolicy.maxUint < 4294967295 by decide, runConstraints,
    show ["opening", "count"].eraseDups.length = 2 by decide,
    Except.pure, Except.bind, Bind.bind, Pure.pure]

private theorem step_result {ctx : EvalContext} (admitted : Admitted ctx) (call : Call)
    (canonical : Canonical call) (address : List Nat) (length : address.length = 32)
    (bytes : address.all (· ≤ 255) = Bool.true) (sold : Nat) (soldOk : sold ≤ most) :
    callerStep ctx sell call (state address sold) =
      match ctx.transientHash [call.opening, call.count] with
      | .error _ => none
      | .ok commitment =>
        if ctx.modulus ≤ commitment then none
        else if sold + call.count ≤ 4294967295 then
          some (⟨address, takeSelector, commitment⟩, state address (sold + call.count))
        else none := by
  have done : ∀ env state, runEffectsWithEnv ctx [] env state = .ok (env, state) := by
    intros; rfl
  have openingField : ¬ ctx.modulus ≤ call.opening := by
    rw [admitted.modulus]; exact Nat.not_le.mpr canonical.opening
  have countWidth := width admitted canonical.count
  have soldWidth := width admitted soldOk
  unfold callerStep
  have disclosed : (Disclosure.entrypoint sell).isOk = Bool.true := by with_unfolding_all rfl
  have unguarded : sell.effectGuards.all (·.isNone) = Bool.true := by rfl
  have before : sell.effects.takeWhile (!isClaim ·) =
      [.readCell "quota" "target" (.bytes 32)] := by rfl
  have each : ∀ x ∈ address, x ≤ 255 := by simpa using bytes
  have small : ¬ ∃ x, x ∈ address ∧ 255 < x :=
    fun ⟨byte, inside, large⟩ => Nat.not_lt.mpr (each byte inside) large
  have total : sold + call.count ≤ 8589934590 ∧ sold + call.count < ctx.modulus := by
    have field : 8589934590 < ctx.modulus := by rw [admitted.modulus]; decide
    omega
  simp only [disclosed, unguarded, before, circuit_ok admitted canonical.opening canonical.count]
  cases hash : ctx.transientHash [call.opening, call.count] with
  | error message =>
    simp! [sell, Booth, state, isClaim,
      SourceEffects.runEffectsWithEnv_cons_unpaged ctx admitted.legacy admitted.v2,
      done, runEffectWithEnv, Expr.eval, Value.as, Value.pack, canonical_eq, hash,
      countWidth, soldWidth, openingField, Nat.not_le.mp openingField, Nat.not_le.mp countWidth.2,
      length, small, eq_true each, List.dropWhile,
      show ¬ ScalarPolicy.maxUint < 4294967295 by decide,
      show 4294967295 ≤ ScalarPolicy.maxUint by decide,
      show ¬ Types.maxCryptoOperands < 2 by decide,
      updateAssoc, admitted.legacy, admitted.v2, Except.pure, Except.bind, Bind.bind, Pure.pure,
      Except.map, Except.toOption, Option.bind, guard, takeSelector]
  | ok commitment =>
    by_cases large : ctx.modulus ≤ commitment <;>
      by_cases fits : sold + call.count ≤ 4294967295 <;>
      simp! [sell, Booth, state, isClaim,
        SourceEffects.runEffectsWithEnv_cons_unpaged ctx admitted.legacy admitted.v2,
      done, runEffectWithEnv, Expr.eval, Value.as, Value.pack, canonical_eq, hash,
        countWidth, soldWidth, openingField, Nat.not_le.mp openingField, Nat.not_le.mp countWidth.2,
        length, small, eq_true each, List.dropWhile, large, fits, total,
        show 8589934590 ≤ ScalarPolicy.maxUint by decide,
        show ¬ ScalarPolicy.maxUint < 4294967295 by decide,
        show 4294967295 ≤ ScalarPolicy.maxUint by decide,
        show ¬ Types.maxCryptoOperands < 2 by decide,
        updateAssoc, admitted.legacy, admitted.v2, Except.pure, Except.bind, Bind.bind, Pure.pure,
        Except.map, Except.toOption, Option.bind, guard, takeSelector]
    all_goals exact fun _ ran => nomatch ran

theorem sound (ctx : EvalContext) (call : Call) (address : List Nat) (sold : Nat) (claim : Claim)
    (after : LedgerState) (admitted : Admitted ctx) (canonical : Canonical call)
    (length : address.length = 32) (bytes : address.all (· ≤ 255) = Bool.true)
    (soldOk : sold ≤ most)
    (ran : callerStep ctx sell call (state address sold) = some (claim, after)) :
    ({call with address} : Call).claim ctx = some claim ∧
      sold + call.count ≤ most ∧ after = state address (sold + call.count) := by
  rw [step_result admitted call canonical address length bytes sold soldOk] at ran
  unfold Call.claim
  cases hash : ctx.transientHash [call.opening, call.count] with
  | error message => simp [hash] at ran
  | ok commitment =>
    by_cases large : ctx.modulus ≤ commitment <;>
      by_cases fits : sold + call.count ≤ 4294967295 <;> simp [hash, large, fits] at ran
    obtain ⟨rfl, rfl⟩ := ran
    exact ⟨rfl, fits, rfl⟩

def certified : CertifiedCaller := ⟨sell, state, sound⟩

end BoothProof
