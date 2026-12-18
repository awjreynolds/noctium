import proofs.SDKPairArgumentsVerification
import proofs.SDKPairWitnessElaboration

namespace Noctium.SDKPairArgumentsElaboration

open Verification SDKPairArgumentsVerification
open SDKPairWitnessElaboration (frame recover env_injective)

private theorem circuit_success (ctx : EvalContext) (env out : EvalEnv)
    (before after : LedgerState) (ran : subject.entry.run ctx env before = .ok (out, after)) :
    ∃ values, TypedWitness.pairRelation.run ctx env = .ok values := by
  have disclosed : Disclosure.entrypoint subject.entry = .ok () := by with_unfolding_all rfl
  unfold Entrypoint.run at ran
  rw [disclosed, show subject.entry.circuit = TypedWitness.pairRelation from rfl] at ran
  cases checked : TypedWitness.pairRelation.run ctx env with
  | ok values => exact ⟨values, rfl⟩
  | error message => simp [checked, Bind.bind, Except.bind] at ran

/-- The raw frame has exactly one typed explanation for a successful source call,
including the selected argument order, disclosed pair, UInt8 return and ledger. -/
theorem run_iff (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (e a b c d : Value) (old : Fin 256) (out : EvalEnv) (after : LedgerState) :
    subject.entry.run ctx (frame e a b c d) (ledger old) = .ok (out, after) ↔
      ∃ r : Request, frame e a b c d = r.env ∧ r.valid ∧
        selectedArguments (frame e a b c d) = some (arguments r) ∧
        out = result r.expected ∧ after = ledger r.expected ∧
        ∀ s : Request, frame e a b c d = s.env → s = r := by
  constructor
  · intro success
    obtain ⟨_, circuit⟩ := circuit_success _ _ _ _ _ success
    obtain ⟨r, same⟩ := recover ctx modulus _ _ _ _ _ _ circuit
    rw [same, accepted ctx modulus] at success
    obtain ⟨valid, returned, written⟩ := success
    exact ⟨r, same, valid, same.symm ▸ argument_values r, returned, written,
      fun _ other => env_injective _ _ (other.symm.trans same)⟩
  · rintro ⟨r, same, valid, _, returned, written, _⟩
    rw [same, accepted ctx modulus]
    exact ⟨valid, returned, written⟩

/-- Ill-typed frames and typed frames with invalid replies both fail source execution. -/
theorem rejection_iff (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (e a b c d : Value) (old : Fin 256) :
    (∃ message, subject.entry.run ctx (frame e a b c d) (ledger old) = .error message) ↔
      ¬ ∃ r : Request, frame e a b c d = r.env ∧ r.valid := by
  constructor
  · rintro ⟨message, failed⟩ ⟨r, same, valid⟩
    have success := (accepted ctx modulus r old (result r.expected) (ledger r.expected)).mpr
      ⟨valid, rfl, rfl⟩
    rw [same, success] at failed
    contradiction
  · intro noRequest
    cases ran : subject.entry.run ctx (frame e a b c d) (ledger old) with
    | error message => exact ⟨message, rfl⟩
    | ok pair =>
      obtain ⟨out, after⟩ := pair
      obtain ⟨r, same, valid, _⟩ := (run_iff ctx modulus e a b c d old out after).mp ran
      exact False.elim (noRequest ⟨r, same, valid⟩)

end Noctium.SDKPairArgumentsElaboration
