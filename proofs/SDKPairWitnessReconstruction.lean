import proofs.SDKPairWitnessOperation

namespace Noctium.SDKPairWitnessReconstruction

open Lean Verification NativeRelation SDKPairWitnessImpact SDKPairWitnessVerification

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
    have shape : pub = [w "%input_expected"] := by
      rw [SDKPairWitnessRelation.decode_checked checked] at decoded
      cases decoded
      exact sat.publicInputs.symm
    subst pub
    have native : Accepted plan call hash (w "%input_expected") old supplied proposed priv after :=
      ⟨ops, p, w, ran, decoded, sat, skips, final⟩
    obtain ⟨byte, tape, rfl, writeEq, stateEq⟩ :=
      (accepted_iff plan call matched checked hash _ _ _ _ _ _).mp native
    exact ⟨rfl, byte, tape, writeEq, stateEq⟩
  · rintro ⟨shape, byte, tape, writeEq, rfl⟩
    subst proposed
    change pub = [supplied] at shape
    subst pub
    exact (accepted_iff plan call matched checked hash supplied old supplied supplied priv _).mpr
      ⟨byte, tape, rfl, rfl, rfl⟩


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
