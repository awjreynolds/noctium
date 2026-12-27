import Voucher
import Noctium.Verification
import Noctium.Verification.SourceEffects

/- Replace the five `True` clauses and every `sorry`. Keep the rest. -/
namespace VoucherProof
open Noctium Verification

def redeem : Entrypoint := Voucher.entrypoints[0]'(by decide)

def inputs (tag amount code : Nat) : EvalEnv :=
  [("tag", .native tag), ("amount", .uint (2 ^ 32 - 1) amount), ("code", .native code)]

def state (tag remaining : Nat) : LedgerState :=
  { cells := [("remaining", .uint (2 ^ 32 - 1) remaining), ("voucherTag", .native tag)] }

/-- A stand-in hash which adds its inputs. Use it only for examples. -/
def testContext : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun domain left right => .ok (domain + left + right)
}

theorem spends : redeem.run testContext (inputs 30 12 9) (state 30 42) = .ok ([], state 30 30) := by
  sorry
theorem wrong_code :
    redeem.run testContext (inputs 30 12 8) (state 30 42) = .error "circuit constraint failed" := by
  sorry
theorem wrong_tag :
    redeem.run testContext (inputs 31 12 10) (state 30 42) = .error "state transition guard failed" := by
  sorry
theorem overdraw :
    redeem.run testContext (inputs 30 43 9) (state 30 42) = .error "unsigned subtraction underflow" := by
  sorry

def initial (_before : LedgerState) : Prop :=
  True

def invariant (_before : LedgerState) : Prop :=
  True

def precondition (_ctx : EvalContext) (_supplied : EvalEnv) (_before : LedgerState) : Prop :=
  True

def enabled (_ctx : EvalContext) (_supplied : EvalEnv) (_before : LedgerState) : Prop :=
  True

def postcondition (_ctx : EvalContext) (_supplied : EvalEnv) (_before : LedgerState)
    (_outputs : EvalEnv) (_after : LedgerState) : Prop :=
  True

def specification : Specification :=
  { initial, invariant, precondition, enabled, postcondition }

def policy : AuditPolicy := {
  subject := { contract := Voucher, entrypoint := ⟨0, by decide⟩, specification }
  privacy := { releases := .none, scope := .successfulOnly }
  functionalGuarantee := "The clauses of postcondition."
  privacyGuarantee := "Not part of this exercise."
}

/-- The specification must cover every well-formed voucher. -/
theorem covers_states (tag remaining : Nat) (_tagOk : tag < Field.modulus)
    (_remainingOk : remaining ≤ 2 ^ 32 - 1) : initial (state tag remaining) := by
  sorry

/-- The specification must cover every well-formed request, honest or not. -/
theorem covers_requests (ctx : EvalContext) (tag amount code : Nat) (before : LedgerState)
    (_modulus : ctx.modulus = Field.modulus) (_tagOk : tag < Field.modulus)
    (_amountOk : amount ≤ 2 ^ 32 - 1) (_codeOk : code < Field.modulus) :
    precondition ctx (inputs tag amount code) before := by
  sorry

/-- An honest request for no more than the balance must be promised success. -/
theorem covers_honest (ctx : EvalContext) (tag amount code remaining : Nat)
    (_opened : ctx.poseidon2 21 code 0 = .ok tag) (_enough : amount ≤ remaining) :
    enabled ctx (inputs tag amount code) (state tag remaining) := by
  sorry

/-- A redemption which leaves the balance alone must break the property. -/
theorem rejects_free_redemption :
    ¬ postcondition testContext (inputs 30 12 9) (state 30 42) [] (state 30 42) := by
  sorry

/-- A redemption which replaces the tag must break the property. -/
theorem rejects_new_tag :
    ¬ postcondition testContext (inputs 30 12 9) (state 30 42) [] (state 31 30) := by
  sorry

theorem functional : FunctionalObligation policy := by
  sorry

/-- The intended rejection. The stronger privacy claim covers failed calls and is false. -/
theorem all_outcomes_refuted :
    ¬ PrivacyCorrect policy.subject { releases := .none, scope := .allOutcomes } := by
  sorry

end VoucherProof
