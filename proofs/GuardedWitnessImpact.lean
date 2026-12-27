import Noctium.Verification.ImpactScheduleComparison
import proofs.GuardedWitnessRelation

namespace Noctium.GuardedWitnessImpact

open Lean Verification NativeRelation NativeState
open ImpactWireDecoder ImpactPlanAgreement ImpactScheduledAgreement
open ImpactOperationAgreement ImpactExpressionEvaluation

def initial (old : Scalar) : Machine := ⟨[.vector [.cell (field old)]], []⟩

def successor (x : Scalar) : Machine :=
  ⟨[.vector [.cell (field x)]], [field x]⟩

/-- Keep the public input and the proposed write independent until the
circuit transcript forces them to agree. The old cell is never read. -/
def operations (x proposed : Scalar) : List Op :=
  [.push (field x) Bool.false, .popeq (field x), .push (slotKey 0) Bool.false,
   .push (field proposed) Bool.true, .insert 1]

theorem execution (x old : Scalar) :
    run (operations x x) (initial old) = some (successor x) := by
  unfold operations initial
  rw [run_push, run_popeq, ite_eq_left rfl, run_push, run_push]
  rfl

theorem transcript_iff (x supplied proposed : Scalar) :
    NativeState.groups (operations supplied proposed) = GuardedWitnessRelation.groups x ↔
      supplied = x ∧ proposed = x := by
  simp [NativeState.groups, operations, Op.fields, Cell.fields, field, slotKey, sized,
    Alignment.scalar, GuardedWitnessRelation.groups]
  <;> simp [show scalar 1 = one by rfl, show scalar 0 = zero by rfl]

def context : EvalContext :=
  {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}

def environment (x proposed : Scalar) : EvalEnv :=
  [("expected", .native x.val), ("result", .native proposed.val)]

private def reference (name : String) : Json :=
  Json.mkObj [("name", .str name), ("tag", .str "reference")]

private def indexZero : Json := json% {"tag":"constant","value":"0"}

def referencePlan : Json :=
  json% {"operations":[
    {"op":"push","alignment":"field","expression":$(reference "expected"),"storage":false},
    {"op":"popeq","alignment":"field","expression":$(reference "expected")},
    {"op":"push","alignment":"bytes:1","expression":$(indexZero),"storage":false},
    {"op":"push","alignment":"field","expression":$(reference "result"),"storage":true},
    {"op":"insert","n":1}]}

def planHeader (raw : Json) : _root_.Bool :=
  NativeRelationJson.currentPlan raw ["constructor", "returns"] &&
    NativeRelationJson.sameJson 3 (raw.getObjValD "constructor")
      (json% {"parameters":[],"initializers":[]})

def Matches (raw : Json) : Prop :=
  planHeader raw = Bool.true ∧
    ImpactScheduleComparison.«matches» 4 raw referencePlan = Bool.true

private def schedule : List ScheduledOperation :=
  [⟨none, .push Bool.false "field" (reference "expected")⟩,
   ⟨none, .popeq "field" (reference "expected")⟩,
   ⟨none, .push Bool.false "bytes:1" indexZero⟩,
   ⟨none, .push Bool.true "field" (reference "result")⟩,
   ⟨none, .insert 1⟩]

private theorem decoded : decodePlanOperations referencePlan = .ok schedule := by
  with_unfolding_all rfl

theorem activity (raw : Json) (matched : Matches raw) (env : EvalEnv) :
    ImpactTranscriptSchedule.evaluateSchedule 2 context env (fun _ => none) raw =
      some (List.replicate 5 none) := by
  rw [(ImpactScheduleComparison.evaluations_eq_of_matches matched.2 2 context env
    (fun _ => none)).2]
  unfold ImpactTranscriptSchedule.evaluateSchedule
  rw [decoded]
  rfl

private theorem nativeRead (name : String) (env : EvalEnv) (value : Scalar)
    (lookup : env.lookup name = some (.native value.val)) :
    evaluateAligned 2 context env "field" (reference name) = some (field value) := by
  have decodedName : ImpactExpressionNode.decode (reference name) =
      .ok (.reference name) := by with_unfolding_all rfl
  have found : ImpactExpressionEvaluation.evaluate 2 context env (reference name) =
      some (.native value.val) := by
    rw [evaluate_decoded 1 context env decodedName]
    simp [evaluateNode, evaluateReference, lookup, ImpactScalarPrimitives.canonical,
      context, value.isLt]
  have canonical : scalar value.val = value := Fin.ext (scalar_no_wrap _ value.isLt)
  unfold evaluateAligned
  rw [found]
  change some (field (scalar value.val)) = _
  rw [canonical]

private theorem zeroOperand (env : EvalEnv) :
    evaluateAligned 2 context env "bytes:1" indexZero = some (slotKey 0) := by
  have decodedZero : ImpactExpressionNode.decode indexZero =
      .ok (.native (toString (0 : Nat))) := by with_unfolding_all rfl
  unfold evaluateAligned
  rw [evaluate_decoded 1 context env decodedZero]
  simp only [evaluateNode, ImpactDecimal.parseCanonical_toString]
  rfl

theorem evaluate (raw : Json) (matched : Matches raw) (x proposed : Scalar) :
    ImpactPlanAgreement.evaluatePlan 2 context (environment x proposed) raw =
      some (operations x proposed) := by
  let env := environment x proposed
  have publicInput := nativeRead "expected" env x (by rfl)
  have result := nativeRead "result" env proposed (by rfl)
  rw [(ImpactScheduleComparison.evaluations_eq_of_matches matched.2 2 context env
    (fun _ => none)).1]
  unfold ImpactPlanAgreement.evaluatePlan
  rw [decoded]
  change (schedule.mapM (evaluateScheduledOperation 2 context env)).map List.flatten = _
  simp only [schedule, List.mapM_cons, List.mapM_nil, evaluateScheduledOperation,
    evaluateActivityGuard, Option.getD_none, ite_true, evaluateOperation, publicInput, result, zeroOperand]
  rfl

/-- An arbitrary decoded witness and the independently evaluated plan must
agree on the complete ordered transcript, including the write value. -/
def Accepted (raw call : Json) (hash : Hash) (x old supplied proposed : Scalar) (inputs : List Scalar)
    (after : Machine) : Prop :=
  ∃ ops p w,
    ImpactPlanAgreement.evaluatePlan 2 context (environment supplied proposed) raw = some ops ∧
    GuardedWitnessRelation.decode call = .ok p ∧
    CircuitSatisfies hash p ⟨[x], inputs⟩ w (NativeState.groups ops) ∧
    ImpactTranscriptSchedule.evaluateSchedule 2 context (environment supplied proposed) (fun _ => none) raw =
      some (p.skips w) ∧ run ops (initial old) = some after

theorem accepted_iff (raw call : Json) (matched : Matches raw)
    (checked : GuardedWitnessRelation.checked call = Bool.true)
    (hash : Hash) (x old supplied proposed : Scalar) (inputs : List Scalar) (after : Machine) :
    Accepted raw call hash x old supplied proposed inputs after ↔
      (∃ choice, inputs = GuardedWitnessRelation.slots x choice) ∧
      supplied = x ∧ proposed = x ∧ after = successor x := by
  have decoded : GuardedWitnessRelation.decode call = .ok GuardedWitnessRelation.program := by
    unfold GuardedWitnessRelation.checked at checked
    split at checked
    · rename_i p hp
      rw [hp, of_decide_eq_true checked]
    · contradiction
  constructor
  · rintro ⟨ops, p, w, evaluated, relation, sat, _, ran⟩
    rw [evaluate raw matched] at evaluated
    cases evaluated
    rw [decoded] at relation
    cases relation
    obtain ⟨slots, transcript, _⟩ := GuardedWitnessRelation.sound hash x inputs w _ sat
    obtain ⟨given, written⟩ := (transcript_iff x supplied proposed).mp transcript
    subst supplied proposed
    rw [execution] at ran
    exact ⟨slots, rfl, rfl, (Option.some.inj ran).symm⟩
  · rintro ⟨⟨choice, rfl⟩, rfl, rfl, rfl⟩
    obtain ⟨w, sat⟩ := GuardedWitnessRelation.complete hash proposed choice
    refine ⟨operations proposed proposed, _, w, evaluate raw matched _ _, decoded, ?_, ?_,
      execution proposed old⟩
    · rw [(transcript_iff proposed proposed proposed).mpr ⟨rfl, rfl⟩]
      exact sat
    · rw [activity raw matched]
      rfl

end Noctium.GuardedWitnessImpact
