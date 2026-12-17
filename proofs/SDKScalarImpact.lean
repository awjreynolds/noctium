import proofs.SDKScalarRelation
import Noctium.Verification.ImpactExpressionEvaluation
import Noctium.Verification.ImpactExpressionNode
import Noctium.Verification.ImpactPlanAgreement
import Noctium.Verification.ImpactScheduleComparison
import Noctium.Verification.ImpactScheduledAgreement
import Noctium.Verification.ImpactTranscriptSchedule
import Noctium.Verification.NativeState

namespace Noctium.SDKScalarImpact

open Lean Verification NativeRelation NativeState ImpactWireDecoder
open ImpactExpressionEvaluation ImpactPlanAgreement ImpactScheduleComparison
open ImpactTranscriptSchedule ImpactScheduledAgreement

private def reference (name : String) : Json :=
  Json.mkObj [("name", .str name), ("tag", .str "reference")]

private def nativeValue (name : String) : Json :=
  Json.mkObj [("tag", .str "cast"), ("type", .str "Native"),
    ("value", reference name)]

private def zero : Json := json% {"tag":"constant","value":"0"}

/-- Independent schema for the five operations emitted by claim. -/
def referencePlan : Json := json% {"operations":[
  {"op":"push","alignment":"field","expression":$(nativeValue "expected"),"storage":false},
  {"op":"popeq","alignment":"field","expression":$(nativeValue "expected")},
  {"op":"push","alignment":"field","expression":$(zero),"storage":false},
  {"op":"push","alignment":"field","expression":$(nativeValue "result"),"storage":true},
  {"op":"insert","n":1}]}

def schedule : List ScheduledOperation := [
  ⟨none, .push Bool.false "field" (nativeValue "expected")⟩,
  ⟨none, .popeq "field" (nativeValue "expected")⟩,
  ⟨none, .push Bool.false "field" zero⟩,
  ⟨none, .push Bool.true "field" (nativeValue "result")⟩,
  ⟨none, .insert 1⟩]

def Matches (raw : Json) : Prop :=
  ImpactScheduleComparison.«matches» 4 raw referencePlan = Bool.true

def context : EvalContext :=
  {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}

def environment (expected result : Scalar) : EvalEnv :=
  [("expected", .uint 255 expected.val), ("result", .uint 255 result.val)]

def operations (expected result : Scalar) : List NativeState.Op :=
  [.push (NativeState.field expected) Bool.false, .popeq (NativeState.field expected),
   .push (NativeState.field NativeRelation.zero) Bool.false,
   .push (NativeState.field result) Bool.true, .insert 1]

def initial (old : Scalar) : Machine :=
  ⟨[.vector [.cell (NativeState.field old)]], []⟩

def successor (value : Scalar) : Machine :=
  ⟨[.vector [.cell (NativeState.field value)]], [NativeState.field value]⟩

private theorem decoded : decodePlanOperations referencePlan = .ok schedule := by
  with_unfolding_all rfl

private theorem evaluatedNative (expected result : Scalar) (name : String)
    (value : Scalar) (bound : value.val ≤ 255)
    (lookup : (environment expected result).lookup name = some (.uint 255 value.val)) :
    ImpactOperationAgreement.evaluateAligned 2 context (environment expected result)
      "field" (nativeValue name) = some (NativeState.field value) := by
  have childDecoded : ImpactExpressionNode.decode (reference name) =
      .ok (.reference name) := by with_unfolding_all rfl
  have child : ImpactExpressionEvaluation.evaluate 1 context (environment expected result)
      (reference name) = some (.uint 255 value.val) := by
    rw [ImpactExpressionEvaluation.evaluate_decoded 0 context (environment expected result) childDecoded]
    simp [ImpactExpressionEvaluation.evaluateNode,
      ImpactExpressionEvaluation.evaluateReference, ImpactScalarPrimitives.canonical,
      context, lookup, bound, show 255 ≤ ScalarPolicy.maxUint by decide]
  have castDecoded : ImpactExpressionNode.decode (nativeValue name) =
      .ok (.cast "Native" (reference name)) := by with_unfolding_all rfl
  have parsed : ImpactScalarType.parseScalarTypeName "Native" = some .native := rfl
  have castEval : ImpactExpressionEvaluation.evaluate 2 context (environment expected result)
      (nativeValue name) = some (.native value.val) := by
    rw [ImpactExpressionEvaluation.evaluate_decoded 1 context (environment expected result) castDecoded]
    simp only [ImpactExpressionEvaluation.evaluateNode, parsed, child]
    simp [ImpactScalarPrimitives.cast, ImpactScalarPrimitives.canonical,
      ImpactScalarPrimitives.scalarNumber?, ImpactScalarPrimitives.nativeLiteral,
      context, value.isLt, guard, bound, show 255 ≤ ScalarPolicy.maxUint by decide]
  have noWrap : NativeRelation.scalar value.val = value :=
    Fin.ext (NativeRelation.scalar_no_wrap _ value.isLt)
  unfold ImpactOperationAgreement.evaluateAligned
  rw [castEval]
  change some (NativeState.field (NativeRelation.scalar value.val)) =
    some (NativeState.field value)
  rw [noWrap]

private theorem zeroCell (expected result : Scalar) :
    ImpactOperationAgreement.evaluateAligned 2 context (environment expected result)
      "field" zero = some (NativeState.field NativeRelation.zero) := by
  have decodedZero : ImpactExpressionNode.decode zero = .ok (.native "0") := by
    with_unfolding_all rfl
  have parseZero : ImpactDecimal.parseCanonical "0" = some 0 := by
    rw [← ImpactDecimal.parseCanonical_toString 0]
    rfl
  unfold ImpactOperationAgreement.evaluateAligned
  rw [ImpactExpressionEvaluation.evaluate_decoded 1 context (environment expected result) decodedZero]
  have literalZero : ImpactExpressionEvaluation.evaluateNode context
      (ImpactExpressionEvaluation.evaluate 1 context) (environment expected result) (.native "0") =
        some (.native 0) := by
    simp [ImpactExpressionEvaluation.evaluateNode, parseZero,
      ImpactScalarPrimitives.nativeLiteral, context,
      show 0 < Field.modulus by decide]
  rw [literalZero]
  change some (NativeState.field (NativeRelation.scalar 0)) =
    some (NativeState.field NativeRelation.zero)
  congr 1

private theorem referencePlanEvaluates (expected result : Scalar)
    (expectedBound : expected.val ≤ 255) (resultBound : result.val ≤ 255) :
    ImpactPlanAgreement.evaluatePlan 2 context (environment expected result) referencePlan =
      some (operations expected result) := by
  unfold ImpactPlanAgreement.evaluatePlan
  rw [decoded]
  change (schedule.mapM (ImpactScheduledAgreement.evaluateScheduledOperation 2 context
    (environment expected result))).map List.flatten = _
  have expectedRead := evaluatedNative expected result "expected" expected expectedBound (by rfl)
  have resultRead := evaluatedNative expected result "result" result resultBound (by rfl)
  simp [schedule, List.mapM_cons, List.mapM_nil,
    ImpactScheduledAgreement.evaluateScheduledOperation,
    ImpactScheduledAgreement.evaluateActivityGuard, Option.getD_none,
    ImpactOperationAgreement.evaluateOperation, expectedRead, resultRead,
    zeroCell, operations]
  rfl

theorem evaluate (raw : Json) (matched : Matches raw) (expected result : Scalar)
    (expectedBound : expected.val ≤ 255) (resultBound : result.val ≤ 255) :
    ImpactPlanAgreement.evaluatePlan 2 context (environment expected result) raw =
      some (operations expected result) := by
  have same := (ImpactScheduleComparison.evaluations_eq_of_matches matched 2 context
    (environment expected result) (fun _ => none)).1
  rw [same]
  exact referencePlanEvaluates expected result expectedBound resultBound

theorem execute (raw : Json) (matched : Matches raw) (expected result old : Scalar)
    (bound : expected.val ≤ 255) (resultIsExpected : result = expected) :
    (ImpactPlanAgreement.evaluatePlan 2 context (environment expected result) raw).bind
      (fun ops => NativeState.run ops (initial old)) = some (successor expected) := by
  subst result
  rw [evaluate raw matched _ _ bound bound]
  change NativeState.run (operations expected expected) (initial old) =
    some (successor expected)
  unfold operations initial successor
  rw [NativeState.run_push, NativeState.run_popeq, ite_eq_left rfl,
    NativeState.run_push, NativeState.run_push]
  rfl

theorem transcript_iff (x supplied proposed : Scalar) :
    NativeState.groups (operations supplied proposed) = SDKScalarRelation.groups x ↔
      supplied = x ∧ proposed = x := by
  simp [NativeState.groups, operations, Op.fields, Cell.fields, NativeState.field, SDKScalarRelation.groups]
  <;> simp [show scalar 1 = one by rfl, show scalar 0 = zero by rfl]

theorem activity (raw : Json) (matched : Matches raw) (env : EvalEnv) :
    ImpactTranscriptSchedule.evaluateSchedule 2 context env (fun _ => none) raw =
      some (List.replicate 5 none) := by
  rw [(ImpactScheduleComparison.evaluations_eq_of_matches matched 2 context env
    (fun _ => none)).2]
  unfold ImpactTranscriptSchedule.evaluateSchedule
  rw [decoded]
  rfl

/-- An arbitrary decoded witness and the independently evaluated plan must
agree on the complete ordered transcript, including the write value. -/
def Accepted (raw call : Json) (hash : Hash) (x old supplied proposed : Scalar) (inputs : List Scalar)
    (after : Machine) : Prop :=
  ∃ ops p w,
    ImpactPlanAgreement.evaluatePlan 2 context (environment supplied proposed) raw = some ops ∧
    SDKScalarRelation.decode call = .ok p ∧
    CircuitSatisfies hash p ⟨[x], inputs⟩ w (NativeState.groups ops) ∧
    ImpactTranscriptSchedule.evaluateSchedule 2 context (environment supplied proposed) (fun _ => none) raw =
      some (p.skips w) ∧ run ops (initial old) = some after

theorem accepted_iff (raw call : Json) (matched : Matches raw)
    (checked : SDKScalarRelation.checked call = Bool.true)
    (hash : Hash) (x old supplied proposed : Scalar) (inputs : List Scalar) (after : Machine)
    (suppliedBound : supplied.val ≤ 255) (proposedBound : proposed.val ≤ 255) :
    Accepted raw call hash x old supplied proposed inputs after ↔
      x.val < 256 ∧ (∃ seed : Scalar, seed.val < 256 ∧ inputs = SDKScalarRelation.slots x seed) ∧
      supplied = x ∧ proposed = x ∧ after = successor x := by
  have decodedCall := SDKScalarRelation.decode_checked call checked
  constructor
  · rintro ⟨ops, p, w, evaluated, relation, sat, _, ran⟩
    rw [evaluate raw matched _ _ suppliedBound proposedBound] at evaluated
    cases evaluated
    rw [decodedCall] at relation
    cases relation
    obtain ⟨bound, slots, seedBound, transcript, _⟩ := SDKScalarRelation.sound hash x inputs w _ sat
    obtain ⟨given, written⟩ := (transcript_iff x supplied proposed).mp transcript
    subst supplied proposed
    have final := execute raw matched x x old proposedBound rfl
    rw [evaluate raw matched _ _ proposedBound proposedBound, Option.bind_some, ran] at final
    exact ⟨bound, ⟨_, seedBound, slots⟩, rfl, rfl, Option.some.inj final⟩
  · rintro ⟨bound, ⟨seed, seedBound, rfl⟩, rfl, rfl, rfl⟩
    obtain ⟨w, sat⟩ := SDKScalarRelation.complete hash proposed seed bound seedBound
    refine ⟨operations proposed proposed, _, w, evaluate raw matched _ _ proposedBound proposedBound, decodedCall, ?_, ?_, ?_⟩
    · rw [(transcript_iff proposed proposed proposed).mpr ⟨rfl, rfl⟩]
      exact sat
    · rw [activity raw matched]
      rfl
    · have final := execute raw matched proposed proposed old proposedBound rfl
      rw [evaluate raw matched _ _ proposedBound proposedBound] at final
      exact final

end Noctium.SDKScalarImpact
