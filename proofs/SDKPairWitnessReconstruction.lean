import proofs.SDKPairWitnessOperation

namespace Noctium.SDKPairWitnessReconstruction

open Lean Verification NativeRelation SDKPairWitnessImpact SDKPairWitnessVerification
open ImpactWireDecoder ImpactScheduledAgreement ImpactExpressionEvaluation

private theorem public_bound (supplied proposed : Scalar) (raw : Json)
    (decoded : ImpactExpressionNode.decode raw =
      .ok (.cast "Native" (json% {"name":"expected","tag":"reference"})))
    (ops : List NativeState.Op)
    (ran : evaluateScheduledOperation 3 context (environment supplied proposed)
      ⟨none, .push Bool.false "field" raw⟩ = some ops) :
    supplied.val ≤ 255 := by
  by_cases bound : supplied.val ≤ 255
  · exact bound
  let env := environment supplied proposed
  let child := json% {"name":"expected","tag":"reference"}
  have ref : ImpactExpressionNode.decode child = .ok (.reference "expected") := by
    with_unfolding_all rfl
  have invalid : ImpactExpressionEvaluation.evaluate 2 context env child = none := by
    have lookup : env.lookup "expected" = some (.uint 255 supplied.val) := rfl
    rw [evaluate_decoded 1 context env ref]
    simp [evaluateNode, evaluateReference, lookup, ImpactScalarPrimitives.canonical, bound]
  have cast : ImpactExpressionEvaluation.evaluate 3 context env raw = none := by
    dsimp only [child] at invalid
    rw [evaluate_decoded 2 context env decoded]
    simp [evaluateNode, invalid]
  dsimp only [env] at cast
  simp [evaluateScheduledOperation, evaluateActivityGuard, ImpactOperationAgreement.evaluateOperation,
    ImpactOperationAgreement.evaluateAligned, cast] at ran

/-- The storage expression narrows a Native amount to UInt8 before casting
back to a field. A non-byte at this position fails the inner cast. -/
private theorem write_bound (supplied proposed : Scalar) (raw inner : Json)
    (outer : ImpactExpressionNode.decode raw = .ok (.cast "Native" inner))
    (narrow : ImpactExpressionNode.decode inner =
      .ok (.cast "UIntRange<256>" (json% {"name":"result.amount","tag":"reference"})))
    (ops : List NativeState.Op)
    (ran : evaluateScheduledOperation 3 context (environment supplied proposed)
      ⟨none, .push Bool.true "field" raw⟩ = some ops) :
    proposed.val ≤ 255 := by
  by_cases bound : proposed.val ≤ 255
  · exact bound
  let env := environment supplied proposed
  let child := json% {"name":"result.amount","tag":"reference"}
  have ref : ImpactExpressionNode.decode child = .ok (.reference "result.amount") := by
    with_unfolding_all rfl
  have value : ImpactExpressionEvaluation.evaluate 1 context env child = some (.native proposed.val) := by
    have lookup : env.lookup "result.amount" = some (.native proposed.val) := rfl
    rw [evaluate_decoded 0 context env ref]
    simp [evaluateNode, evaluateReference, lookup, ImpactScalarPrimitives.canonical, context]
  have invalid : ImpactExpressionEvaluation.evaluate 2 context env inner = none := by
    have parsed : ImpactScalarType.parseScalarTypeName "UIntRange<256>" = some (.uint 255) :=
      ImpactScalarType.parseScalarTypeName_uint 255 (by decide)
    dsimp only [child] at value
    rw [evaluate_decoded 1 context env narrow]
    simp only [evaluateNode, value, parsed]
    simp [context, ImpactScalarPrimitives.cast, ImpactScalarPrimitives.scalarNumber?,
      ImpactScalarPrimitives.canonical, ImpactScalarPrimitives.uintLiteral, guard, bound]
  have cast : ImpactExpressionEvaluation.evaluate 3 context env raw = none := by
    rw [evaluate_decoded 2 context env outer]
    simp [evaluateNode, invalid]
  dsimp only [env] at cast
  simp [evaluateScheduledOperation, evaluateActivityGuard, ImpactOperationAgreement.evaluateOperation,
    ImpactOperationAgreement.evaluateAligned, cast] at ran

theorem operand_bounds (plan : Json) (matched : Matches plan)
    (supplied proposed : Scalar) (ops : List NativeState.Op)
    (ran : ImpactPlanAgreement.evaluatePlan 3 context (environment supplied proposed) plan = some ops) :
    supplied.val ≤ 255 ∧ proposed.val ≤ 255 := by
  rw [(ImpactScheduleComparison.evaluations_eq_of_matches matched.2 3 context
    (environment supplied proposed) (fun _ => none)).1] at ran
  have decoded : decodePlanOperations referencePlan = .ok schedule := by with_unfolding_all rfl
  unfold ImpactPlanAgreement.evaluatePlan at ran
  rw [decoded] at ran
  change (schedule.mapM (evaluateScheduledOperation 3 context
    (environment supplied proposed))).map List.flatten = _ at ran
  simp only [schedule, Option.map_eq_some_iff, List.mapM_cons, Bind.bind,
    Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at ran
  obtain ⟨_, ⟨_, first, _, ⟨_, _, _, ⟨_, _, _, ⟨_, fourth, _⟩, _⟩, _⟩, _⟩, _⟩ := ran
  exact ⟨public_bound _ _ _ (by with_unfolding_all rfl) _ first,
    write_bound _ _ _ (json% {"tag":"cast","type":"UIntRange<256>",
      "value":{"name":"result.amount","tag":"reference"}})
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) _ fourth⟩

/-- Neither public nor private field stream assumes the source layout. -/
def RawAccepted (plan call : Json) (hash : Hash) (old supplied proposed : Scalar)
    (raw : InputStreams) (after : NativeState.Machine) : Prop :=
  ∃ ops p w,
    ImpactPlanAgreement.evaluatePlan 3 context (environment supplied proposed) plan = some ops ∧
    NativeRelationJson.decode call = .ok p ∧
    CircuitSatisfies hash p raw w (NativeState.groups ops) ∧
    ImpactTranscriptSchedule.evaluateSchedule 3 context (environment supplied proposed)
      (fun _ => none) plan = some (p.skips w) ∧ NativeState.run ops (initial old) = some after

variable {plan call : Json} {hash : Hash} {old supplied proposed : Scalar}
  {raw : InputStreams} {after : NativeState.Machine}

theorem accepted_raw_iff (matched : Matches plan)
    (checked : SDKPairWitnessRelation.checked call = Bool.true) :
    RawAccepted plan call hash old supplied proposed raw after ↔
      raw.publicValues = [supplied] ∧ supplied.val < 256 ∧
      (∃ a b : Scalar, a.val < 256 ∧ b.val < 2 ∧ raw.privateValues = [a, b, supplied, one]) ∧
      proposed = supplied ∧ after = successor supplied := by
  obtain ⟨pub, priv⟩ := raw
  constructor
  · rintro ⟨ops, p, w, ran, decoded, sat, skips, final⟩
    obtain ⟨hs, hp⟩ := operand_bounds plan matched supplied proposed ops ran
    have shape : pub = [w "%input_expected"] := by
      rw [SDKPairWitnessRelation.decode_checked checked] at decoded
      cases decoded
      exact sat.publicInputs.symm
    subst pub
    have native : Accepted plan call hash (w "%input_expected") old supplied proposed priv after :=
      ⟨ops, p, w, ran, decoded, sat, skips, final⟩
    obtain ⟨byte, tape, rfl, writeEq, stateEq⟩ :=
      (accepted_iff plan call matched checked hash _ _ _ _ _ _ hs hp).mp native
    exact ⟨rfl, byte, tape, writeEq, stateEq⟩
  · rintro ⟨shape, byte, tape, writeEq, rfl⟩
    subst proposed
    change pub = [supplied] at shape
    subst pub
    exact (accepted_iff plan call matched checked hash supplied old supplied supplied priv _
      (Nat.le_of_lt_succ byte) (Nat.le_of_lt_succ byte)).mpr ⟨byte, tape, rfl, rfl, rfl⟩


private theorem bit_value (x : Scalar) (bound : x.val < 2) : bit (decide (x = one)) = x := by
  by_cases eq : x = one
  · simp [eq, bit]
  · have ne : x.val ≠ 1 := fun h => eq (Fin.ext h)
    rw [decide_eq_false eq]
    exact Fin.ext (show 0 = x.val by omega)

/-- The private request is recoverable from the full ordered private stream.
The successful public transcript by itself does not identify the request. -/
theorem request_unique (a b : Request) (publicEq : embed a.expected = embed b.expected)
    (tapeEq : a.privateFields = b.privateFields) : a = b := by
  have amount (x y : Fin 256) : embed x = embed y ↔ x = y := by simp [embed, Fin.ext_iff]
  have flag (x y : _root_.Bool) : bit x = bit y ↔ x = y := by
    cases x <;> cases y <;> decide
  rcases a with ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩
  rcases b with ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩
  simp only [Request.privateFields, List.cons.injEq, amount, flag, and_true] at publicEq tapeEq
  simp only [Request.mk.injEq, Pair.mk.injEq]
  exact ⟨publicEq, ⟨tapeEq.1, tapeEq.2.1⟩, tapeEq.2.2⟩

/-- The entering cell is overwritten without a read. Only the source state
requires a UInt8 prior. Both plan operand bounds follow from execution. -/
theorem reconstruct (matched : Matches plan)
    (checked : SDKPairWitnessRelation.checked call = Bool.true)
    (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus) (prior : Fin 256)
    (native : RawAccepted plan call hash (embed prior) supplied proposed raw after) :
    ∃ r : Request, raw.publicValues = [embed r.expected] ∧ raw.privateValues = r.privateFields ∧
      r.valid ∧ SourceOutcome ctx r prior ∧ supplied = embed r.expected ∧
      proposed = embed r.expected ∧ after = successor (embed r.expected) ∧
      ∀ other : Request, raw.publicValues = [embed other.expected] →
        raw.privateValues = other.privateFields → other = r := by
  obtain ⟨pub, byte, ⟨a, b, ha, hb, tape⟩, written, final⟩ := (accepted_raw_iff matched checked).mp native
  let x : Fin 256 := ⟨supplied.val, byte⟩
  let r : Request := ⟨x, ⟨⟨a.val, ha⟩, decide (b = one)⟩, ⟨x, Bool.true⟩⟩
  have valid : r.valid := ⟨rfl, rfl⟩
  have priv : raw.privateValues = r.privateFields := by
    change raw.privateValues = [a, bit (decide (b = one)), supplied, one]
    rw [bit_value b hb, tape]
  refine ⟨r, pub, priv, valid, (accepted ctx modulus r prior _ _).mpr ⟨valid, rfl, rfl⟩,
    rfl, written, final, ?_⟩
  intro other samePublic samePrivate
  exact request_unique other r (List.cons.inj (samePublic.symm.trans pub)).1
    (samePrivate.symm.trans priv)

/-- Test both raw streams and both plan values for existence of a native run.
The full private tape includes the request amount and Boolean flag, followed
by the matching reply amount and true flag. -/
def checkInputs (raw : InputStreams) (supplied proposed : Scalar) : _root_.Bool :=
  match raw.privateValues with
  | a :: b :: rest => decide (raw.publicValues = [supplied] ∧ supplied.val < 256 ∧
      a.val < 256 ∧ b.val < 2 ∧ rest = [supplied, one] ∧ proposed = supplied)
  | _ => Bool.false

theorem checkInputs_iff (matched : Matches plan)
    (checked : SDKPairWitnessRelation.checked call = Bool.true)
    (hash : Hash) (old supplied proposed : Scalar) (raw : InputStreams) :
    checkInputs raw supplied proposed = Bool.true ↔
      ∃ after, RawAccepted plan call hash old supplied proposed raw after := by
  constructor
  · intro valid
    unfold checkInputs at valid
    split at valid
    · rename_i a b rest tape
      obtain ⟨pub, byte, ha, hb, rfl, written⟩ := of_decide_eq_true valid
      exact ⟨_, (accepted_raw_iff matched checked).mpr
        ⟨pub, byte, ⟨a, b, ha, hb, tape⟩, written, rfl⟩⟩
    · contradiction
  · rintro ⟨after, native⟩
    obtain ⟨pub, byte, ⟨a, b, ha, hb, tape⟩, written, _⟩ := (accepted_raw_iff matched checked).mp native
    simp [checkInputs, tape, pub, byte, ha, hb, written]

end Noctium.SDKPairWitnessReconstruction
