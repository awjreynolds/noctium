import Noctium.Verification.HelperCertificate
import Noctium.Verification.ShippedCertificate

/-!
Join the helper check to the shipped-artifact check. A relation file that passes
both accepts exactly the finished runs of the source helper, with the same ledger
state and return values. A helper branch lowers to effect guards built with
`boolAnd`, which the shipped-artifact checks do not admit. `proofs/HelperCalls.lean`
joins the helper check to the whole-call check instead, which reads those guards.
-/

namespace Noctium.Verification.HelperShipped

open Lean Backend NativeRelation NativeState ScalarNormalization
open HelperCertificate (inspect checked_entrypoint named shape outcome Matches)
open ScalarCellZkirByteBinding (decodeScalarCallBytes)
open ShippedCertificate (returnedValues)

variable {program : Helpers.Program} {entryName : String} {built : Entrypoint}
  {depth budget left : Nat}

/-- An accepted entrypoint finishes exactly when its source helper does, and any
statement about the results carries over. -/
theorem finished_iff (lowered : inspect program entryName built depth budget = .ok left)
    (ctx : EvalContext) (field : ctx.modulus = Field.modulus) (values : EvalEnv)
    (initial : LedgerState) (holds : EvalEnv → LedgerState → Prop) :
    (∃ result next, built.run ctx values initial = .ok (result, next) ∧ holds result next) ↔
      ∃ value next,
        HelperSource.run program entryName ctx.poseidon2 values initial = .ok (value, next) ∧
        holds (named (shape built.returns) value.leaves) next := by
  have agrees := checked_entrypoint lowered ctx field values initial
  cases source : HelperSource.run program entryName ctx.poseidon2 values initial with
  | ok ran =>
    obtain ⟨value, next⟩ := ran
    rw [source] at agrees
    cases target : built.run ctx values initial with
    | error message => simp [target, Matches, outcome] at agrees
    | ok finished =>
      simp only [target, Matches, outcome, Except.ok.injEq] at agrees
      subst agrees
      constructor
      · rintro ⟨_, _, same, held⟩
        cases same
        exact ⟨value, next, rfl, held⟩
      · rintro ⟨_, _, same, held⟩
        cases same
        exact ⟨_, next, rfl, held⟩
  | error fault =>
    rw [source] at agrees
    cases fault with
    | unsupported message => exact agrees.elim
    | failed reason =>
      obtain ⟨message, failed⟩ := agrees
      cases target : built.run ctx values initial with
      | error message => simp
      | ok finished => simp [target, outcome] at failed

/-- A finished source run admitted its inputs, and the entrypoint declares the same. -/
theorem finished_inputs (lowered : inspect program entryName built depth budget = .ok left)
    {hash : HelperSource.Hash} {values : EvalEnv} {initial : LedgerState}
    {ran : HelperSource.Val Nat × LedgerState}
    (finished : HelperSource.run program entryName hash values initial = .ok ran) :
    HelperSource.admitted (built.circuit.inputs.map fun input => (input.name, input.ty))
      values = _root_.Bool.true := by
  unfold inspect at lowered
  split at lowered
  · cases lowered
  next source declaration found =>
  split at lowered
  · cases lowered
  next inputs listed =>
  have same := of_decide_eq_true (HelperCertificate.ensure_bind lowered).1
  unfold HelperSource.run at finished
  rw [found, Option.bind_some, listed] at finished
  rw [same]
  by_cases admits : HelperSource.admitted inputs values = _root_.Bool.true
  · exact admits
  · simp [admits] at finished

/-- The native values a call returns for the leaves of a source result. -/
def returnedLeaves (built : Entrypoint) (leaves : List Nat) : List Scalar :=
  (named (shape built.returns) leaves).map fun value => scalar (valueNumber value.2)

/-- An accepted entrypoint has no circuit outputs before its returns. -/
theorem returnedValues_leaves
    (lowered : inspect program entryName built depth budget = .ok left) (leaves : List Nat) :
    returnedValues built (named (shape built.returns) leaves) = returnedLeaves built leaves := by
  unfold inspect at lowered
  split at lowered
  · cases lowered
  split at lowered
  · cases lowered
  obtain ⟨_, lowered⟩ := HelperCertificate.ensure_bind lowered
  obtain ⟨_, lowered⟩ := HelperCertificate.ensure_bind lowered
  have outputs := List.isEmpty_iff.mp (HelperCertificate.ensure_bind lowered).1
  simp [returnedValues, returnedLeaves, outputs]

/-- A helper with a scalar result returns one native value of that type. -/
theorem returnedLeaves_scalar
    (lowered : inspect program entryName built depth budget = .ok left)
    {source : Helpers.Export} {declaration : Helpers.Declaration} {ty : Ty}
    (found : HelperSource.exported program entryName = some (source, declaration))
    (result : declaration.result = .scalar ty) (number : Nat) :
    returnedLeaves built [number] = [scalar (valueNumber (HelperSource.encode ty number))] := by
  unfold inspect at lowered
  rw [found] at lowered
  simp only at lowered
  split at lowered
  · cases lowered
  obtain ⟨_, lowered⟩ := HelperCertificate.ensure_bind lowered
  obtain ⟨_, lowered⟩ := HelperCertificate.ensure_bind lowered
  obtain ⟨_, lowered⟩ := HelperCertificate.ensure_bind lowered
  obtain ⟨_, lowered⟩ := HelperCertificate.ensure_bind lowered
  obtain ⟨_, lowered⟩ := HelperCertificate.ensure_bind lowered
  have same := (HelperCertificate.ensure_bind lowered).1
  simp only [result, decide_eq_true_eq] at same
  cases returns : built.returns with
  | nil => simp [returns] at same
  | cons first rest =>
    simp only [returns, List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at same
    simp [returnedLeaves, named, shape, returns, same.1]

/-- The native names an accepted run reads its scalar inputs from. -/
def assignment (values : EvalEnv) : Assignment := fun name =>
  scalar (((values.find? fun value => "%input_" ++ value.1 == name).map
    (valueNumber ·.2)).getD 0)

theorem assignment_lookup {values : EvalEnv} {name : String} {value : Value}
    (found : values.lookup name = some value) :
    assignment values ("%input_" ++ name) = scalar (valueNumber value) := by
  have same : values.find? (fun value => "%input_" ++ value.1 == "%input_" ++ name) =
      some (name, value) := by
    induction values with
    | nil => cases found
    | cons first rest ih =>
      by_cases equal : name = first.1
      · subst equal
        have same : first.2 = value := by simpa [List.lookup] using found
        subst same
        simp
      · have skip : (name == first.1) = _root_.Bool.false := by simpa using equal
        simp only [List.lookup, skip] at found
        rw [List.find?_cons_of_neg (by simpa using fun same => equal same.symm), ih found]
  simp [assignment, same]

/-- Every input set the source helper admits has a canonical native form. -/
theorem canonical_inputs {circuit : Circuit} {values : EvalEnv}
    (admits : HelperSource.admitted
      (circuit.inputs.map fun input => (input.name, input.ty)) values = _root_.Bool.true) :
    CanonicalInputs circuit values (assignment values) := by
  simp only [HelperSource.admitted, Bool.and_eq_true, List.all_eq_true, List.any_map,
    List.any_eq_true, List.forall_mem_map] at admits
  obtain ⟨⟨unique, declared⟩, complete⟩ := admits
  refine ⟨unique, ?_, ?_, ?_⟩
  · intro name raw inside
    obtain ⟨input, listed, same⟩ := declared _ inside
    exact ⟨input, listed, by simpa using same⟩
  · intro input inside
    have present := complete input inside
    unfold HelperSource.inputValue at present
    cases found : values.lookup input.name with
    | none => simp [found] at present
    | some value =>
      simp only [found, Option.bind_eq_bind, Option.bind_some] at present
      obtain ⟨name, ty, visibility, span⟩ := input
      cases ty <;> cases value <;> simp only [HelperSource.decode] at present <;>
        first | (cases present; done) | skip
      · next number =>
        split at present
        · next small => exact ⟨number, rfl, small, trivial⟩
        · cases present
      · next value => exact ⟨value, rfl, by cases value <;> exact ⟨by decide, trivial⟩⟩
      · next maximum stored number =>
        split at present
        · next bounds =>
          obtain ⟨rfl, small, supported⟩ := bounds
          exact ⟨number, rfl,
            Nat.lt_of_le_of_lt (Nat.le_trans small supported) (by decide), supported, small⟩
        · cases present
  · intro input inside value lookup canonical
    rw [assignment_lookup lookup, valueNumber_pack_scalar]

variable {state : List StateDecl} {bytes : ArtifactBytes.Bytes}

/-- Emitted bytes of an entrypoint without effect guards accept exactly the
finished runs of the source helper, for every hash, inputs and admitted state. -/
theorem bytes_follow_helper (lowered : inspect program entryName built depth budget = .ok left)
    (shipped : ShippedCertificate.check state built bytes = _root_.Bool.true) :
    ∃ call,
      decodeScalarCallBytes bytes = .ok call ∧
      ∀ (ctx : EvalContext) (hash : Hash), HashAgreement ctx hash →
        ∀ (values : EvalEnv) (initial : LedgerState) (slots nextSlots : List Slot)
          (returned : List Scalar),
          GenericStateEncoding.AdmittedState state initial slots →
          (ShippedCertificate.Accepted built call hash values slots nextSlots returned ↔
            ∃ value next,
              HelperSource.run program entryName ctx.poseidon2 values initial =
                .ok (value, next) ∧
              GenericStateEncoding.encodeState state next = some nextSlots ∧
              returned = returnedLeaves built value.leaves) := by
  obtain ⟨call, parsed, exact⟩ :=
    ShippedCertificate.checked_bytes_accepted_iff shipped
  refine ⟨call, parsed,
    fun ctx hash agreement values initial slots nextSlots returned admitted => ?_⟩
  have carried inputs (canonical : CanonicalInputs built.circuit values inputs) :=
    (exact ctx hash agreement values inputs initial slots nextSlots returned canonical
      admitted).trans (finished_iff lowered ctx agreement.modulus values initial fun result next =>
        GenericStateEncoding.encodeState state next = some nextSlots ∧
          returned = returnedValues built result)
  simp only [returnedValues_leaves lowered] at carried
  constructor
  · intro accepted
    have ⟨inputs, canonical, _⟩ := accepted
    exact (carried inputs canonical).mp accepted
  · intro ran
    have ⟨value, next, finished, _⟩ := ran
    exact (carried _ (canonical_inputs (finished_inputs lowered finished))).mpr ran

end Noctium.Verification.HelperShipped
