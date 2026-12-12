import Noctium.Verification.ImpactScheduleComparison

namespace Noctium.Verification.BoundedScalarsImpact

open Lean NativeRelation NativeState
open ImpactWireDecoder ImpactPlanAgreement ImpactScheduledAgreement
open ImpactOperationAgreement ImpactExpressionEvaluation

/-- The sole state slot holds the bounded total as one field. -/
def initial (total : Nat) : Machine :=
  ⟨[.vector [.cell (field (scalar total))]], []⟩

def reads (expected total : Nat) : List Cell :=
  [field (scalar expected), field (scalar total)]

def successor (expected total : Nat) : Machine :=
  {initial expected with reads := reads expected total}

/-- The first comparison binds the public input. The second observes the old
slot. The last three instructions replace that slot with the circuit result. -/
def operations (expected total : Nat) : List Op :=
  [.push (field (scalar expected)) Bool.false, .popeq (field (scalar expected)),
   .dup, .index 0 Bool.false, .popeq (field (scalar total)),
   .push (field (scalar 0)) Bool.false, .push (field (scalar expected)) Bool.true, .insert 1]

/-- The VM comparisons append both actual values in order. The zero
requirement belongs to the circuit assertions. -/
private theorem runWithRead (expected observed total : Nat) :
    run (operations expected observed) (initial total) =
      if field (scalar total) = field (scalar observed) then some (successor expected total)
      else none := by
  unfold operations initial
  rw [run_push, run_popeq, ite_eq_left rfl, run_dup]
  rw [run_index_vector _ _ _ (.cell (field (scalar total))) _ _ _ rfl]
  change run (.popeq (field (scalar observed)) :: _) ⟨.cell (field (scalar total)) :: _, _⟩ = _
  rw [run_popeq]
  rfl

theorem execution (expected total : Nat) :
    run (operations expected total) (initial total) = some (successor expected total) := by
  rw [runWithRead, ite_eq_left rfl]

/-- A witness for another admitted total cannot stand in for the read from
the actual starting slot, even when the circuit result is unchanged. -/
theorem rejectChangedRead (expected observed total : Nat)
    (ho : observed ≤ 510) (ht : total ≤ 510) (changed : observed ≠ total) :
    run (operations expected observed) (initial total) = none := by
  rw [runWithRead, ite_eq_right]
  intro same
  have values := congrArg Fin.val ((field_inj _ _).mp same)
  rw [scalar_no_wrap total (Nat.lt_of_le_of_lt ht (by decide)),
      scalar_no_wrap observed (Nat.lt_of_le_of_lt ho (by decide))] at values
  exact changed values.symm

def context : EvalContext :=
  {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}

/-- This is the post-read environment. The assignment proof establishes the
internal result independently. No private operand enters the public read tape. -/
def environment (expected left right total : Nat) : EvalEnv :=
  [("old", .uint 510 total), ("result", .uint 510 expected),
   ("expected", .uint 510 expected), ("left", .uint 255 left), ("right", .uint 255 right)]

private def reference (name : String) : Json :=
  Json.mkObj [("name", .str name), ("tag", .str "reference")]

private def asField (name : String) : Json :=
  Json.mkObj [("tag", .str "cast"), ("type", .str "Native"), ("value", reference name)]

private def indexZero : Json :=
  Json.mkObj [("tag", .str "constant"), ("value", .str "0")]

private def push (expr : Json) (storage : _root_.Bool) : Json :=
  Json.mkObj [("alignment", .str "field"), ("expression", expr),
    ("op", .str "push"), ("storage", .bool storage)]

private def popeq (name : String) : Json :=
  Json.mkObj [("alignment", .str "field"), ("expression", asField name), ("op", .str "popeq")]

/-- Independent schedule used only for comparing decoded operations. The
artifact certificate checks the rest of the plan and the exact bytes. -/
def referencePlan : Json :=
  Json.mkObj [("operations", .arr #[
    push (asField "expected") Bool.false, popeq "expected",
    Json.mkObj [("op", .str "dup")],
    Json.mkObj [("op", .str "index"), ("pushPath", .bool Bool.false), ("slot", toJson (0 : Nat))],
    popeq "old", push indexZero Bool.false, push (asField "result") Bool.true,
    Json.mkObj [("n", toJson (1 : Nat)), ("op", .str "insert")]])]

def Matches (raw : Json) : Prop :=
  ImpactScheduleComparison.«matches» 4 raw referencePlan = Bool.true

private def schedule : List ScheduledOperation :=
  [⟨none, .push Bool.false "field" (asField "expected")⟩,
   ⟨none, .popeq "field" (asField "expected")⟩,
   ⟨none, .dup⟩, ⟨none, .index 0 Bool.false none⟩,
   ⟨none, .popeq "field" (asField "old")⟩,
   ⟨none, .push Bool.false "field" indexZero⟩,
   ⟨none, .push Bool.true "field" (asField "result")⟩,
   ⟨none, .insert 1⟩]

private theorem decoded : decodePlanOperations referencePlan = .ok schedule := by
  with_unfolding_all rfl

theorem activity (raw : Json) (matched : Matches raw) (env : EvalEnv) :
    ImpactTranscriptSchedule.evaluateSchedule 2 context env (fun _ => none) raw =
      some (List.replicate 8 none) := by
  rw [(ImpactScheduleComparison.evaluations_eq_of_matches matched 2 context env
    (fun _ => none)).2]
  unfold ImpactTranscriptSchedule.evaluateSchedule
  rw [decoded]
  rfl

private theorem castOperand (name : String) (env : EvalEnv) (n : Nat)
    (lookup : env.lookup name = some (.uint 510 n)) (bounded : n ≤ 510) :
    evaluateAligned 2 context env "field" (asField name) = some (field (scalar n)) := by
  have decodedCast : ImpactExpressionNode.decode (asField name) =
      .ok (.cast "Native" (reference name)) := by with_unfolding_all rfl
  have decodedName : ImpactExpressionNode.decode (reference name) =
      .ok (.reference name) := by with_unfolding_all rfl
  have fits : n < Field.modulus := Nat.lt_of_le_of_lt bounded (by decide)
  have maximum : 510 ≤ ScalarPolicy.maxUint := by decide
  have valid : ImpactScalarPrimitives.canonical context.modulus (.uint 510 n) = Bool.true := by
    simp [ImpactScalarPrimitives.canonical, context, maximum, bounded, fits]
  have found : ImpactExpressionEvaluation.evaluate 1 context env (reference name) =
      some (.uint 510 n) := by
    rw [evaluate_decoded 0 context env decodedName]
    simp [evaluateNode, evaluateReference, lookup, valid]
  have casted : ImpactExpressionEvaluation.evaluate 2 context env (asField name) =
      some (.native n) := by
    rw [evaluate_decoded 1 context env decodedCast]
    have parsed : ImpactScalarType.parseScalarTypeName "Native" = some .native := by rfl
    have fitsContext : n < context.modulus := fits
    simp [evaluateNode, found, parsed, ImpactScalarPrimitives.cast, valid,
      ImpactScalarPrimitives.scalarNumber?, ImpactScalarPrimitives.nativeLiteral, fitsContext]
    rfl
  unfold evaluateAligned
  rw [casted]
  rfl

private theorem zeroOperand (env : EvalEnv) :
    evaluateAligned 2 context env "field" indexZero = some (field (scalar 0)) := by
  have decodedZero : ImpactExpressionNode.decode indexZero =
      .ok (.native (toString (0 : Nat))) := by with_unfolding_all rfl
  unfold evaluateAligned
  rw [evaluate_decoded 1 context env decodedZero]
  simp only [evaluateNode, ImpactDecimal.parseCanonical_toString]
  rfl

theorem evaluate (raw : Json) (matched : Matches raw) (expected left right total : Nat)
    (he : expected ≤ 510) (ht : total ≤ 510) :
    ImpactPlanAgreement.evaluatePlan 2 context (environment expected left right total) raw =
      some (operations expected total) := by
  let env := environment expected left right total
  have publicInput := castOperand "expected" env expected (by rfl) he
  have oldCell := castOperand "old" env total (by rfl) ht
  have result := castOperand "result" env expected (by rfl) he
  rw [(ImpactScheduleComparison.evaluations_eq_of_matches matched 2 context env
    (fun _ => none)).1]
  unfold ImpactPlanAgreement.evaluatePlan
  rw [decoded]
  change (schedule.mapM (evaluateScheduledOperation 2 context env)).map List.flatten = _
  simp only [schedule, List.mapM_cons, List.mapM_nil, evaluateScheduledOperation,
    evaluateActivityGuard, Option.getD_none, ite_true, evaluateOperation,
    publicInput, oldCell, result, zeroOperand]
  rfl

end Noctium.Verification.BoundedScalarsImpact
