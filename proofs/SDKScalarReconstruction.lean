import proofs.SDKScalarOperation

namespace Noctium.SDKScalarReconstruction

open Lean Verification NativeRelation SDKScalarImpact SDKScalarVerification
open ImpactWireDecoder ImpactScheduledAgreement ImpactExpressionEvaluation

/-- A successful field push must first accept the UInt8 operand of the cast. -/
private theorem push_bound (env : EvalEnv) (name : String) (value : Scalar)
    (lookup : env.lookup name = some (.uint 255 value.val)) (storage : _root_.Bool)
    (raw child : Json) (cast : ImpactExpressionNode.decode raw = .ok (.cast "Native" child))
    (ref : ImpactExpressionNode.decode child = .ok (.reference name))
    (ops : List NativeState.Op)
    (ran : evaluateScheduledOperation 2 context env ⟨none, .push storage "field" raw⟩ = some ops) :
    value.val ≤ 255 := by
  by_cases bound : value.val ≤ 255
  · exact bound
  have invalidRef : ImpactExpressionEvaluation.evaluate 1 context env child = none := by
    rw [evaluate_decoded 0 context env ref]
    simp [evaluateNode, evaluateReference, lookup, ImpactScalarPrimitives.canonical, bound]
  have invalidCast : ImpactExpressionEvaluation.evaluate 2 context env raw = none := by
    rw [evaluate_decoded 1 context env cast]
    simp [evaluateNode, invalidRef]
  simp [evaluateScheduledOperation, evaluateActivityGuard, ImpactOperationAgreement.evaluateOperation,
    ImpactOperationAgreement.evaluateAligned, invalidCast] at ran

/-- The first and fourth operations independently check the public operand and
the proposed write. The old cell is overwritten without a range check. -/
theorem operand_bounds (plan : Json) (matched : Matches plan)
    (given proposed : Scalar) (ops : List NativeState.Op)
    (ran : ImpactPlanAgreement.evaluatePlan 2 context (environment given proposed) plan = some ops) :
    given.val ≤ 255 ∧ proposed.val ≤ 255 := by
  rw [(ImpactScheduleComparison.evaluations_eq_of_matches matched 2 context
    (environment given proposed) (fun _ => none)).1] at ran
  have decoded : decodePlanOperations referencePlan = .ok schedule := by with_unfolding_all rfl
  unfold ImpactPlanAgreement.evaluatePlan at ran
  rw [decoded] at ran
  change (schedule.mapM (evaluateScheduledOperation 2 context
    (environment given proposed))).map List.flatten = _ at ran
  simp only [schedule, Option.map_eq_some_iff, List.mapM_cons, Bind.bind,
    Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at ran
  obtain ⟨_, ⟨_, first, _, ⟨_, _, _, ⟨_, _, _, ⟨_, fourth, _⟩, _⟩, _⟩, _⟩, _⟩ := ran
  constructor
  · exact push_bound _ "expected" given rfl _ _ (json% {"name":"expected","tag":"reference"})
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) _ first
  · exact push_bound _ "result" proposed rfl _ _ (json% {"name":"result","tag":"reference"})
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) _ fourth

/-- No operand or private tape is assumed to be an encoded source value. -/
theorem accepted_raw_iff (plan call : Json) (matched : Matches plan)
    (checked : SDKScalarRelation.checked call = Bool.true) (hash : Hash)
    (x old given proposed : Scalar) (inputs : List Scalar) (after : NativeState.Machine) :
    Accepted plan call hash x old given proposed inputs after ↔
      x.val < 256 ∧ (∃ seed : Scalar, seed.val < 256 ∧ inputs = SDKScalarRelation.slots x seed) ∧
      given = x ∧ proposed = x ∧ after = successor x := by
  constructor
  · intro native
    have bounds : given.val ≤ 255 ∧ proposed.val ≤ 255 := by
      obtain ⟨ops, _, _, ran, _⟩ := native
      exact operand_bounds plan matched given proposed ops ran
    obtain ⟨inputEq, outputEq⟩ := bounds
    exact (accepted_iff plan call matched checked hash x old given proposed inputs after inputEq outputEq).mp native
  · rintro ⟨bound, slots, rfl, rfl, rfl⟩
    exact (accepted_iff plan call matched checked hash _ old _ _ inputs _
      (Nat.le_of_lt_succ bound) (Nat.le_of_lt_succ bound)).mpr ⟨bound, slots, rfl, rfl, rfl⟩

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
    (accepted_raw_iff plan call matched checked hash _ _ _ _ _ _).mp native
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
      exact ⟨_, (accepted_raw_iff plan call matched checked hash _ _ _ _ _ _).mpr
        ⟨bound, ⟨seed, seedBound, tape⟩, inputEq, outputEq, rfl⟩⟩
  · rintro ⟨after, native⟩
    obtain ⟨bound, ⟨seed, seedBound, rfl⟩, rfl, rfl, rfl⟩ :=
      (accepted_raw_iff plan call matched checked hash _ _ _ _ _ _).mp native
    simp [checkInputs, SDKScalarRelation.slots, bound, seedBound]

end Noctium.SDKScalarReconstruction
