import Noctium.Verification.ImpactScheduleComparison

namespace Noctium.EligibilityRegistryImpact

open Lean Verification Verification.NativeRelation Verification.NativeState
open ImpactWireDecoder ImpactPlanAgreement ImpactScheduledAgreement
open ImpactOperationAgreement ImpactExpressionEvaluation

/-- The stored Bool is a cell of one byte, as in the generated Impact plan. -/
def initial (registered registeredTag : Scalar) (used : _root_.Bool) : Machine :=
  ⟨[.vector [.cell (field registered), .cell (field registeredTag), .cell (boolean used)]], []⟩

def reads (registered registeredTag : Scalar) (used : _root_.Bool) : List Cell :=
  [field registered, field registeredTag, boolean used]

def successor (registered registeredTag : Scalar) (used : _root_.Bool) : Machine :=
  {initial registered registeredTag Bool.true with reads := reads registered registeredTag used}

def operations (registered registeredTag : Scalar) (used : _root_.Bool) : List Op :=
  [.dup, .index 0 Bool.false, .popeq (field registered),
   .dup, .index 1 Bool.false, .popeq (field registeredTag),
   .dup, .index 2 Bool.false, .popeq (boolean used),
   .push (slotKey 2) Bool.false, .push (boolean Bool.true) Bool.true, .insert 1]

private theorem runWithRead (registered registeredTag : Scalar) (observed used : _root_.Bool) :
    run (operations registered registeredTag observed) (initial registered registeredTag used) =
      if boolean used = boolean observed then some (successor registered registeredTag used)
      else none := by
  unfold operations initial
  rw [run_dup, run_index_vector _ _ _ (.cell (field registered)) _ _ _ rfl]
  change run (.popeq (field registered) :: _) ⟨.cell (field registered) :: _, _⟩ = _
  rw [run_popeq, ite_eq_left rfl, ite_eq_right (by decide : Bool.false ≠ Bool.true), run_dup,
    run_index_vector _ _ _ (.cell (field registeredTag)) _ _ _ rfl]
  change run (.popeq (field registeredTag) :: _) ⟨.cell (field registeredTag) :: _, _⟩ = _
  rw [run_popeq, ite_eq_left rfl, ite_eq_right (by decide : Bool.false ≠ Bool.true), run_dup,
    run_index_vector _ _ _ (.cell (boolean used)) _ _ _ rfl]
  change run (.popeq (boolean observed) :: _) ⟨.cell (boolean used) :: _, _⟩ = _
  rw [run_popeq]
  rfl

/-- A matching public read records the old flag. The circuit separately
requires the old flag to be false before it accepts the authorization. -/
theorem execution (registered registeredTag : Scalar) (used : _root_.Bool) :
    run (operations registered registeredTag used) (initial registered registeredTag used) =
      some (successor registered registeredTag used) := by
  rw [runWithRead, ite_eq_left rfl]

theorem rejectChangedRead (registered registeredTag : Scalar) (observed used : _root_.Bool)
    (changed : observed ≠ used) :
    run (operations registered registeredTag observed) (initial registered registeredTag used) =
      none := by
  rw [runWithRead, ite_eq_right]
  cases used <;> cases observed <;> first | exact (changed rfl).elim | decide

/-- Successful comparisons force all three observed inputs to equal the
actual entering cells, even when supplied by an arbitrary witness. -/
theorem reads_exact {a b registered registeredTag : Scalar} {flag used : _root_.Bool}
    {after : Machine}
    (ran : run (operations a b flag) (initial registered registeredTag used) = some after) :
    a = registered ∧ b = registeredTag ∧ flag = used ∧
      after = successor registered registeredTag used := by
  by_cases first : a = registered
  · subst a
    by_cases second : b = registeredTag
    · subst b
      by_cases last : flag = used
      · subst flag
        rw [execution] at ran
        exact ⟨rfl, rfl, rfl, (Option.some.inj ran).symm⟩
      · rw [rejectChangedRead _ _ _ _ last] at ran
        contradiction
    · unfold operations initial at ran
      rw [run_dup, run_index_vector _ _ _ (.cell (field registered)) _ _ _ rfl] at ran
      change run (.popeq (field registered) :: _) ⟨.cell (field registered) :: _, _⟩ = _ at ran
      rw [run_popeq, ite_eq_left rfl, ite_eq_right (by decide : Bool.false ≠ Bool.true),
        run_dup, run_index_vector _ _ _ (.cell (field registeredTag)) _ _ _ rfl] at ran
      change run (.popeq (field b) :: _) ⟨.cell (field registeredTag) :: _, _⟩ = _ at ran
      rw [run_popeq, ite_eq_right (fun h => second ((field_inj _ _).mp h).symm)] at ran
      contradiction
  · unfold operations initial at ran
    rw [run_dup, run_index_vector _ _ _ (.cell (field registered)) _ _ _ rfl] at ran
    change run (.popeq (field a) :: _) ⟨.cell (field registered) :: _, _⟩ = _ at ran
    rw [run_popeq, ite_eq_right (fun h => first ((field_inj _ _).mp h).symm)] at ran
    contradiction

def context : EvalContext :=
  {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}

/-- Only the three public ledger reads occur in the operation expressions. -/
def environment (registered registeredTag : Scalar) (used : _root_.Bool) : EvalEnv :=
  [("registeredBeneficiary", .native registered.val),
   ("registeredTag", .native registeredTag.val), ("spent", .bool used)]

private def reference (name : String) : Json :=
  Json.mkObj [("name", .str name), ("tag", .str "reference")]

private def spent : Json :=
  Json.mkObj [("tag", .str "cast"), ("type", .str "Native"), ("value", reference "spent")]

private def constant (value : Nat) : Json :=
  Json.mkObj [("tag", .str "constant"), ("value", .str (toString value))]

private def enabled : Json :=
  Json.mkObj [("tag", .str "bool"), ("value", .bool Bool.true)]

private def setUsed : Json :=
  Json.mkObj [("tag", .str "select"), ("condition", enabled),
    ("yes", constant 1), ("no", constant 0)]

private def index (slot : Nat) : Json :=
  Json.mkObj [("op", .str "index"), ("pushPath", .bool Bool.false), ("slot", toJson slot)]

private def popeq (alignment : String) (expr : Json) : Json :=
  Json.mkObj [("alignment", .str alignment), ("expression", expr), ("op", .str "popeq")]

private def push (expr : Json) (storage : _root_.Bool) : Json :=
  Json.mkObj [("alignment", .str "bytes:1"), ("expression", expr),
    ("op", .str "push"), ("storage", .bool storage)]

def referencePlan : Json :=
  Json.mkObj [("operations", .arr #[
    Json.mkObj [("op", .str "dup")], index 0, popeq "field" (reference "registeredBeneficiary"),
    Json.mkObj [("op", .str "dup")], index 1, popeq "field" (reference "registeredTag"),
    Json.mkObj [("op", .str "dup")], index 2, popeq "bytes:1" spent,
    push (constant 2) Bool.false, push setUsed Bool.true,
    Json.mkObj [("n", toJson (1 : Nat)), ("op", .str "insert")]])]

def Matches (raw : Json) : Prop :=
  ImpactScheduleComparison.«matches» 4 raw referencePlan = Bool.true

private def schedule : List ScheduledOperation :=
  [⟨none, .dup⟩, ⟨none, .index 0 Bool.false none⟩,
   ⟨none, .popeq "field" (reference "registeredBeneficiary")⟩,
   ⟨none, .dup⟩, ⟨none, .index 1 Bool.false none⟩,
   ⟨none, .popeq "field" (reference "registeredTag")⟩,
   ⟨none, .dup⟩, ⟨none, .index 2 Bool.false none⟩,
   ⟨none, .popeq "bytes:1" spent⟩,
   ⟨none, .push Bool.false "bytes:1" (constant 2)⟩,
   ⟨none, .push Bool.true "bytes:1" setUsed⟩,
   ⟨none, .insert 1⟩]

private theorem decoded : decodePlanOperations referencePlan = .ok schedule := by
  with_unfolding_all rfl

theorem activity (raw : Json) (matched : Matches raw) (env : EvalEnv) :
    ImpactTranscriptSchedule.evaluateSchedule 2 context env (fun _ => none) raw =
      some (List.replicate 12 none) := by
  rw [(ImpactScheduleComparison.evaluations_eq_of_matches matched 2 context env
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

private theorem spentRead (env : EvalEnv) (used : _root_.Bool)
    (lookup : env.lookup "spent" = some (.bool used)) :
    evaluateAligned 2 context env "bytes:1" spent = some (boolean used) := by
  have decodedCast : ImpactExpressionNode.decode spent =
      .ok (.cast "Native" (reference "spent")) := by with_unfolding_all rfl
  have decodedName : ImpactExpressionNode.decode (reference "spent") =
      .ok (.reference "spent") := by with_unfolding_all rfl
  have found : ImpactExpressionEvaluation.evaluate 1 context env (reference "spent") =
      some (.bool used) := by
    rw [evaluate_decoded 0 context env decodedName]
    simp [evaluateNode, evaluateReference, lookup, ImpactScalarPrimitives.canonical]
  unfold evaluateAligned
  rw [evaluate_decoded 1 context env decodedCast]
  simp only [evaluateNode, found]
  cases used <;> rfl

private theorem literal (env : EvalEnv) (fuel value : Nat) (bound : value < context.modulus) :
    ImpactExpressionEvaluation.evaluate (fuel + 1) context env (constant value) =
      some (.native value) := by
  have decodedLiteral : ImpactExpressionNode.decode (constant value) =
      .ok (.native (toString value)) := by with_unfolding_all rfl
  rw [evaluate_decoded fuel context env decodedLiteral]
  simp only [evaluateNode, ImpactDecimal.parseCanonical_toString, Bind.bind, Option.bind_some,
    ImpactScalarPrimitives.nativeLiteral, ite_eq_left bound]

private theorem slotOperand (env : EvalEnv) :
    evaluateAligned 2 context env "bytes:1" (constant 2) = some (slotKey 2) := by
  unfold evaluateAligned
  rw [literal env 1 2 (by decide)]
  rfl

private theorem updateOperand (env : EvalEnv) :
    evaluateAligned 2 context env "bytes:1" setUsed = some (boolean Bool.true) := by
  have decodedSelect : ImpactExpressionNode.decode setUsed =
      .ok (.select enabled (constant 1) (constant 0)) := by with_unfolding_all rfl
  have decodedBool : ImpactExpressionNode.decode enabled =
      .ok (.bool Bool.true) := by with_unfolding_all rfl
  unfold evaluateAligned
  rw [evaluate_decoded 1 context env decodedSelect]
  simp only [evaluateNode, evaluate_decoded 0 context env decodedBool,
    literal env 0 1 (by decide), literal env 0 0 (by decide)]
  rfl

theorem evaluate (raw : Json) (matched : Matches raw) (registered registeredTag : Scalar)
    (used : _root_.Bool) :
    ImpactPlanAgreement.evaluatePlan 2 context (environment registered registeredTag used) raw =
      some (operations registered registeredTag used) := by
  let env := environment registered registeredTag used
  have beneficiary := nativeRead "registeredBeneficiary" env registered (by rfl)
  have tag := nativeRead "registeredTag" env registeredTag (by rfl)
  have flag := spentRead env used (by rfl)
  rw [(ImpactScheduleComparison.evaluations_eq_of_matches matched 2 context env
    (fun _ => none)).1]
  unfold ImpactPlanAgreement.evaluatePlan
  rw [decoded]
  change (schedule.mapM (evaluateScheduledOperation 2 context env)).map List.flatten = _
  simp only [schedule, List.mapM_cons, List.mapM_nil, evaluateScheduledOperation,
    evaluateActivityGuard, Option.getD_none, ite_true, evaluateOperation,
    beneficiary, tag, flag, slotOperand, updateOperand]
  rfl

end Noctium.EligibilityRegistryImpact
