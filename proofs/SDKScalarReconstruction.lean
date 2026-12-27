import proofs.SDKScalarOperation

namespace Noctium.SDKScalarReconstruction

open Lean Verification NativeRelation SDKScalarImpact SDKScalarVerification

/-- The public operand and ordered tape fix all seven fields, including the seed. -/
theorem request_unique (a b : Request) (publicEq : embed a.expected = embed b.expected)
    (tapeEq : a.privateFields = b.privateFields) : a = b := by
  have injective (x y : Fin 256) : embed x = embed y ↔ x = y := by
    simp [embed, Fin.ext_iff]
  cases a
  cases b
  simp only [Request.privateFields, List.cons.injEq, injective, and_true] at publicEq tapeEq
  simp only [Request.mk.injEq]
  exact ⟨publicEq, tapeEq⟩

/-- Reconstruct the unique source call from an arbitrary accepted native execution.
Only the entering ledger needs an external UInt8 invariant. -/
theorem reconstruct (plan call : Json) (matched : Matches plan)
    (checked : SDKScalarRelation.checked call = Bool.true) (hash : Hash)
    (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (old : Fin 256) (x given proposed : Scalar) (inputs : List Scalar) (after : NativeState.Machine)
    (native : Accepted plan call hash x (embed old) given proposed inputs after) :
    ∃ r : Request, embed r.expected = x ∧ r.privateFields = inputs ∧ SourceOutcome ctx r old ∧
      given = x ∧ proposed = x ∧ after = successor x ∧
      ∀ other : Request, embed other.expected = x → other.privateFields = inputs → other = r := by
  obtain ⟨bound, ⟨seed, seedBound, rfl⟩, inputEq, outputEq, final⟩ :=
    (accepted_iff plan call matched checked hash _ _ _ _ _ _).mp native
  let expected : Fin 256 := ⟨x.val, bound⟩
  let r : Request := ⟨expected, ⟨seed.val, seedBound⟩, 1, 1, expected, 1, expected⟩
  have valid : r.valid := ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨r, rfl, rfl, ?_, inputEq, outputEq, final, ?_⟩
  · exact (accepted ctx modulus r old _ _).mpr ⟨valid, rfl, rfl⟩
  · intro other publicEq tapeEq
    exact request_unique other r publicEq tapeEq

/-- The first private field supplies the candidate seed. Check the whole
ordered tape, including its length, before accepting it. -/
def checkInputs (x supplied proposed : Scalar) (inputs : List Scalar) : _root_.Bool :=
  match inputs with
  | [] => Bool.false
  | seed :: rest => decide (x.val < 256 ∧ seed.val < 256 ∧
      seed :: rest = SDKScalarRelation.slots x seed ∧ supplied = x ∧ proposed = x)

/-- An executable test for existence of an accepted successor under both
artifact checks. It intentionally does not check the old cell. -/
theorem checkInputs_iff (plan call : Json) (matched : Matches plan)
    (checked : SDKScalarRelation.checked call = Bool.true) (hash : Hash)
    (x old given proposed : Scalar) (inputs : List Scalar) :
    checkInputs x given proposed inputs = Bool.true ↔
      ∃ after, Accepted plan call hash x old given proposed inputs after := by
  constructor
  · cases inputs with
    | nil => intro h; cases h
    | cons seed rest =>
      simp only [checkInputs, decide_eq_true_eq]
      rintro ⟨bound, seedBound, tape, inputEq, outputEq⟩
      exact ⟨_, (accepted_iff plan call matched checked hash _ _ _ _ _ _).mpr
        ⟨bound, ⟨seed, seedBound, tape⟩, inputEq, outputEq, rfl⟩⟩
  · rintro ⟨after, native⟩
    obtain ⟨bound, ⟨seed, seedBound, rfl⟩, rfl, rfl, rfl⟩ :=
      (accepted_iff plan call matched checked hash _ _ _ _ _ _).mp native
    simp [checkInputs, SDKScalarRelation.slots, bound, seedBound]

end Noctium.SDKScalarReconstruction
