import proofs.BoundedScalarsObservedSoundness
import proofs.BoundedScalarsSourceHistory

/-! A sequence of modeled native steps uses each decoded successor as the
next actual prior. A refused step requires a failed feasibility check for
the same frame and actual cell. A preparation failure on an otherwise
valid request need not imply source refusal.
This relation assumes neither source outputs nor source error labels. -/
namespace Noctium.BoundedScalarsObservedHistory

open Verification NativeRelation BoundedScalarsVerification
open BoundedScalarsABI (encode project project_iff checkFrame checkFrame_iff accepted_iff decode_iff)
open BoundedScalarsReconstruction (invocation unpack_iff checkInputs)
open BoundedScalarsOperation (certifiedBytes)
open BoundedScalarsObservedSoundness (applyPlan)
open BoundedScalarsSourceHistory (Call replay writes Shape)

def cellTotal (machine : NativeState.Machine) : Option Nat :=
  match machine.stack with
  | [.vector [.cell ⟨.bytes 2, value⟩]] => some value.val
  | _ => none

private theorem successorTotal (expected prior : Nat) (bounded : expected ≤ 510) :
    cellTotal (BoundedScalarsImpact.successor expected prior) = some expected := by
  change some (scalar expected).val = some expected
  rw [scalar_no_wrap expected (Nat.lt_of_le_of_lt bounded (by decide))]

private theorem encode_injective {left right : Inputs} (same : encode left = encode right) :
    left = right := by
  have natural (n : Nat) : ImpactDecimal.parseCanonical n.repr = some n :=
    ImpactDecimal.parseCanonical_toString n
  have fields := congrArg (List.map (BoundedScalarsABI.parse ∘ Prod.snd)) same
  cases left
  cases right
  simpa [encode, BoundedScalarsABI.parse, natural] using fields

inductive Step (plan call : ArtifactBytes.Bytes) (hash : Hash) :
    Nat → Call → Option Nat → Nat → Prop
  | accepted {actual submitted next : Nat} {request : Call}
      {raw : InputStreams} {target : NativeRelationJson.ScalarCall} {w : Assignment}
      {groups : List (List Scalar)} {after : NativeState.Machine}
      (projected : project (encode request.input) submitted = some raw)
      (parsed : BoundedScalarsOperation.decode call = .ok target)
      (satisfies : CircuitSatisfies hash target.body raw w groups)
      (executed : applyPlan plan (encode request.input) submitted actual = some after)
      (observed : cellTotal after = some next) :
      Step plan call hash actual request (some next) next
  | refused {actual : Nat} {request : Call}
      (impossible : checkFrame (encode request.input) actual = Bool.false) :
      Step plan call hash actual request none actual

/-- The accepted output and state follow from the observed machine and
the certificate. In a refused step the source supplies its own error. -/
theorem source_step_decoded {plan call : ArtifactBytes.Bytes} {hash : Hash}
    (schedule : BoundedScalarsImpact.Matches (ArtifactBytes.tree plan))
    (relation : BoundedScalarsOperation.decode call = .ok ⟨[], BoundedScalarsRelation.program⟩)
    {actual next : Nat} (bound : actual ≤ 510)
    {request : Call} {decision : Option Nat} (step : Step plan call hash actual request decision next) :
    next ≤ 510 ∧
    match decision with
    | some amount => amount = request.input.expected ∧
      applyEntry.run context (inputEnvironment request.input) (state actual) =
        .ok ([("result", .uint 510 amount)], state next)
    | none => next = actual ∧
      ∃ reason, applyEntry.run context (inputEnvironment request.input) (state actual) = .error reason := by
  cases step with
  | accepted projected parsed satisfies executed observed =>
    obtain ⟨input, frameEq, encoded⟩ := (project_iff _ _ _).mp projected
    have sameFrame := encode_injective frameEq
    subst input
    have targetEq := Except.ok.inj (parsed.symm.trans relation)
    rw [targetEq, encoded.fields] at satisfies
    obtain ⟨sum, zero, _⟩ := BoundedScalarsRelation.soundness hash _ _ _ _ _ _
      request.expected request.left request.right encoded.old satisfies
    rw [zero] at executed
    have frameDecoded := (decode_iff (encode request.input) request.input).mpr
      ⟨rfl, request.expected, request.left, request.right⟩
    unfold applyPlan at executed
    rw [frameDecoded] at executed
    change (ImpactPlanAgreement.evaluatePlan 2 BoundedScalarsImpact.context
      (BoundedScalarsImpact.environment request.input.expected request.input.left request.input.right 0)
      (ArtifactBytes.tree plan) >>= fun program =>
        NativeState.run program (BoundedScalarsImpact.initial actual)) = some _ at executed
    rw [BoundedScalarsImpact.evaluate _ schedule _ _ _ _ request.expected (by decide : 0 ≤ 510)] at executed
    change NativeState.run (BoundedScalarsImpact.operations request.input.expected 0)
      (BoundedScalarsImpact.initial actual) = some _ at executed
    have actualZero : actual = 0 := by
      by_cases same : 0 = actual
      · exact same.symm
      · rw [BoundedScalarsImpact.rejectChangedRead request.input.expected 0 actual (by decide) bound same]
          at executed
        contradiction
    subst actual
    rw [BoundedScalarsImpact.execution] at executed
    rw [← Option.some.inj executed, successorTotal request.input.expected 0 request.expected] at observed
    have nextEq := Option.some.inj observed
    change next ≤ 510 ∧ next = request.input.expected ∧
      applyEntry.run context (inputEnvironment request.input) (state 0) =
        .ok ([("result", .uint 510 next)], state next)
    rw [← nextEq]
    exact ⟨request.expected, rfl, apply_runs_when_enabled request.input sum request.left request.right⟩
  | refused impossible =>
    refine ⟨bound, rfl, ?_⟩
    cases result : applyEntry.run context (inputEnvironment request.input) (state actual) with
    | error reason => exact ⟨reason, rfl⟩
    | ok pair =>
      obtain ⟨outputs, after⟩ := pair
      obtain ⟨sum, zero, _, _⟩ :=
        (apply_success_iff request.input actual outputs after bound request.expected request.left request.right).mp result
      let raw := BoundedScalarsRelation.streams request.input.expected request.input.left request.input.right actual
      have encoded : BoundedScalarsReconstruction.Encodes raw request.input actual :=
        ⟨rfl, request.expected, request.left, request.right, bound⟩
      have projected := (project_iff (encode request.input) actual raw).mpr ⟨request.input, rfl, encoded⟩
      have valid : checkFrame (encode request.input) actual = Bool.true := by
        unfold checkFrame
        rw [projected]
        change checkInputs raw = Bool.true
        unfold checkInputs
        rw [unpack_iff.mpr encoded]
        exact decide_eq_true ⟨sum, zero⟩
      rw [impossible] at valid
      contradiction

/-- The accepted output and state follow from the observed machine and
the certificate. In a refused step the source supplies its own error. -/
theorem source_step {plan call : ArtifactBytes.Bytes} {hash : Hash}
    (checked : certifiedBytes plan call) {actual next : Nat} (bound : actual ≤ 510)
    {request : Call} {decision : Option Nat} (step : Step plan call hash actual request decision next) :
    next ≤ 510 ∧
    match decision with
    | some amount => amount = request.input.expected ∧
      applyEntry.run context (inputEnvironment request.input) (state actual) =
        .ok ([("result", .uint 510 amount)], state next)
    | none => next = actual ∧
      ∃ reason, applyEntry.run context (inputEnvironment request.input) (state actual) = .error reason := by
  have cert := BoundedScalarsIdentity.check_sound checked
  exact source_step_decoded cert.matched cert.decoded bound step

inductive History (plan call : ArtifactBytes.Bytes) (hash : Hash) :
    Nat → List Call → List (Option Nat) → Nat → Prop
  | empty (prior : Nat) : History plan call hash prior [] [] prior
  | step {prior next final : Nat} {request : Call} {rest : List Call}
      {decision : Option Nat} {decisions : List (Option Nat)}
      (one : Step plan call hash prior request decision next)
      (tail : History plan call hash next rest decisions final) :
      History plan call hash prior (request :: rest) (decision :: decisions) final

theorem source_history_decoded {plan call : ArtifactBytes.Bytes} {hash : Hash}
    (schedule : BoundedScalarsImpact.Matches (ArtifactBytes.tree plan))
    (relation : BoundedScalarsOperation.decode call = .ok ⟨[], BoundedScalarsRelation.program⟩)
    {prior final : Nat}
    {requests : List Call} {decisions : List (Option Nat)}
    (steps : History plan call hash prior requests decisions final) (bound : prior ≤ 510) :
    (replay requests (state prior)).1.map Except.toOption = decisions ∧
    (replay requests (state prior)).2 = state final := by
  induction steps with
  | empty => exact ⟨rfl, rfl⟩
  | @step prior next final request rest decision decisions one tail ih =>
    obtain ⟨nextBound, source⟩ := source_step_decoded schedule relation bound one
    obtain ⟨responses, stateEq⟩ := ih nextBound
    cases decision with
    | none =>
      obtain ⟨rfl, reason, failed⟩ := source
      simp [replay, failed, Except.toOption, responses, stateEq]
    | some amount =>
      obtain ⟨rfl, ran⟩ := source
      simp [replay, ran, Except.toOption, responses, stateEq]

theorem history_shape_decoded {plan call : ArtifactBytes.Bytes} {hash : Hash}
    (schedule : BoundedScalarsImpact.Matches (ArtifactBytes.tree plan))
    (relation : BoundedScalarsOperation.decode call = .ok ⟨[], BoundedScalarsRelation.program⟩)
    {prior final : Nat}
    {requests : List Call} {decisions : List (Option Nat)}
    (steps : History plan call hash prior requests decisions final) (bound : prior ≤ 510) :
    Shape prior (decisions.filterMap id) (state final) := by
  obtain ⟨checkedDecisions, checkedState⟩ := source_history_decoded schedule relation steps bound
  rw [← checkedDecisions, ← checkedState, List.filterMap_map]
  exact BoundedScalarsSourceHistory.history requests prior bound

theorem source_history {plan call : ArtifactBytes.Bytes} {hash : Hash}
    (checked : certifiedBytes plan call) {prior final : Nat}
    {requests : List Call} {decisions : List (Option Nat)}
    (steps : History plan call hash prior requests decisions final) (bound : prior ≤ 510) :
    (replay requests (state prior)).1.map Except.toOption = decisions ∧
    (replay requests (state prior)).2 = state final := by
  have cert := BoundedScalarsIdentity.check_sound checked
  exact source_history_decoded cert.matched cert.decoded steps bound

theorem history_shape {plan call : ArtifactBytes.Bytes} {hash : Hash}
    (checked : certifiedBytes plan call) {prior final : Nat}
    {requests : List Call} {decisions : List (Option Nat)}
    (steps : History plan call hash prior requests decisions final) (bound : prior ≤ 510) :
    Shape prior (decisions.filterMap id) (state final) := by
  have cert := BoundedScalarsIdentity.check_sound checked
  exact history_shape_decoded cert.matched cert.decoded steps bound

/-- The decoded sequence relation has a witnessed successful step for every
canonical correct sum at zero. The source run constructs the witness here,
whereas `source_step` above recovers the source run from arbitrary witnesses. -/
theorem accepts_at_zero {plan call : ArtifactBytes.Bytes} (checked : certifiedBytes plan call)
    (hash : Hash) (request : Call)
    (sum : request.input.expected = request.input.left + request.input.right) :
    Step plan call hash 0 request (some request.input.expected) request.input.expected := by
  have source := apply_runs_when_enabled request.input sum request.left request.right
  obtain ⟨_, _, _, target, assignment, groups, parsed, _, satisfies, _, modeled⟩ :=
    BoundedScalarsOperation.completeness plan call checked hash request.input 0 request.expected
      request.left request.right (by decide) _ _ source
  have projected := (BoundedScalarsABI.project_iff (encode request.input) 0 _).mpr
    ⟨request.input, rfl, rfl, request.expected, request.left, request.right, by decide⟩
  have decoded := (BoundedScalarsABI.decode_iff (encode request.input) request.input).mpr
    ⟨rfl, request.expected, request.left, request.right⟩
  refine .accepted projected parsed satisfies ?_ (successorTotal _ 0 request.expected)
  unfold applyPlan
  rw [decoded]
  change (ImpactPlanAgreement.evaluatePlan 2 context
    (BoundedScalarsOperation.ledgerEnv request.input 0) (ArtifactBytes.tree plan) >>= fun program =>
      NativeState.run program (BoundedScalarsImpact.initial 0)) =
        some (BoundedScalarsImpact.successor request.input.expected 0)
  rw [modeled.evaluated]
  exact modeled.executed

theorem refuses_at_positive {plan call : ArtifactBytes.Bytes} (checked : certifiedBytes plan call)
    (hash : Hash) (request : Call) (actual : Nat) (positive : 0 < actual) :
    Step plan call hash actual request none actual := by
  apply Step.refused
  by_cases valid : checkFrame (encode request.input) actual = Bool.true
  · have modeled := (checkFrame_iff checked hash _ actual).mp valid
    obtain ⟨input, _, expected, left, right, bounded, source⟩ := (accepted_iff checked hash _ actual).mp modeled
    have zero := ((apply_success_iff input actual _ _ bounded expected left right).mp source).2.1
    exact False.elim ((Nat.ne_of_gt positive) zero)
  · cases result : checkFrame (encode request.input) actual <;> simp_all

private def zeroCall : Call := ⟨⟨0, 0, 0⟩, by decide, by decide, by decide⟩
private def positiveCall : Call := ⟨⟨3, 1, 2⟩, by decide, by decide, by decide⟩

example {plan call : ArtifactBytes.Bytes} (checked : certifiedBytes plan call) (hash : Hash) :
    History plan call hash 0 [zeroCall, positiveCall, zeroCall] [some 0, some 3, none] 3 :=
  .step (accepts_at_zero checked hash zeroCall rfl)
    (.step (accepts_at_zero checked hash positiveCall rfl)
      (.step (refuses_at_positive checked hash zeroCall 3 (by decide)) (.empty 3)))

/-- A stale preparation attempt can fail even though the canonical request
is valid at the actual state. The sequence relation therefore requires a
refusal check for the frame paired with the actual predecessor. -/
theorem stale_preparation_refuses_valid_source_call {plan call : ArtifactBytes.Bytes}
    (checked : certifiedBytes plan call) :
    applyPlan plan (encode positiveCall.input) 1 0 = none ∧
    applyEntry.run context (inputEnvironment positiveCall.input) (state 0) =
      .ok ([("result", .uint 510 3)], state 3) := by
  refine ⟨?_, apply_runs_when_enabled positiveCall.input rfl positiveCall.left positiveCall.right⟩
  have decoded := (BoundedScalarsABI.decode_iff _ _).mpr
    ⟨rfl, positiveCall.expected, positiveCall.left, positiveCall.right⟩
  have checkedPlan := BoundedScalarsIdentity.check_sound checked
  unfold applyPlan
  rw [decoded]
  change (ImpactPlanAgreement.evaluatePlan 2 BoundedScalarsImpact.context
    (BoundedScalarsImpact.environment 3 1 2 1) (ArtifactBytes.tree plan) >>= fun program =>
      NativeState.run program (BoundedScalarsImpact.initial 0)) = none
  have operations := BoundedScalarsImpact.evaluate _ checkedPlan.matched 3 1 2 1 (by decide) (by decide)
  rw [operations]
  exact BoundedScalarsImpact.rejectChangedRead 3 1 0 (by decide) (by decide) (by decide)

#print axioms accepts_at_zero
#print axioms refuses_at_positive
#print axioms source_step
#print axioms source_history
#print axioms history_shape
#print axioms stale_preparation_refuses_valid_source_call

end Noctium.BoundedScalarsObservedHistory
