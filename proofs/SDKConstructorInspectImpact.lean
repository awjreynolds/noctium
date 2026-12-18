import proofs.SDKConstructorInspectRelation
import Noctium.Verification.ImpactExpressionEvaluation
import Noctium.Verification.ImpactPlanAgreement
import Noctium.Verification.ImpactScheduleComparison
import Noctium.Verification.ImpactScheduledAgreement
import Noctium.Verification.ImpactTranscriptSchedule

namespace Noctium.SDKConstructorInspectImpact

open Lean Verification NativeRelation NativeState ImpactWireDecoder

private def reference (name : String) : Json := json% {"name":$(name),"tag":"reference"}
private def native (name : String) : Json :=
  json% {"tag":"cast","type":"Native","value":$(reference name)}
private def slot : Json := json% {"tag":"constant","value":"1"}
private def inactive : Json := json% {"tag":"constant","value":"0"}
private def enabled : Json := json% {"tag":"bool","value":true}
private def writeValue : Json := json% {"tag":"select","condition":$(enabled),
  "yes":$(slot),"no":$(inactive)}

def referencePlan : Json := json% {"operations":[
  {"op":"push","alignment":"field","expression":$(native "allowCall"),"storage":false},
  {"op":"popeq","alignment":"field","expression":$(native "allowCall")},
  {"op":"dup"},{"op":"index","slot":0,"pushPath":false},
  {"op":"popeq","alignment":"field","expression":$(native "observedAmount")},
  {"op":"dup"},{"op":"index","slot":1,"pushPath":false},
  {"op":"popeq","alignment":"field","expression":$(native "wasSpent")},
  {"op":"push","alignment":"field","expression":$(slot),"storage":false},
  {"op":"push","alignment":"field","expression":$(writeValue),"storage":true},
  {"op":"insert","n":1}]}

def schedule : List ScheduledOperation := [
  ⟨none, .push Bool.false "field" (native "allowCall")⟩,
  ⟨none, .popeq "field" (native "allowCall")⟩,
  ⟨none, .dup⟩, ⟨none, .index 0 Bool.false none⟩,
  ⟨none, .popeq "field" (native "observedAmount")⟩,
  ⟨none, .dup⟩, ⟨none, .index 1 Bool.false none⟩,
  ⟨none, .popeq "field" (native "wasSpent")⟩,
  ⟨none, .push Bool.false "field" slot⟩,
  ⟨none, .push Bool.true "field" writeValue⟩,
  ⟨none, .insert 1⟩]

private def returnExpression (raw : Json) : Option Json := do
  let #[arg] ← (raw.getObjValAs? (Array Json) "returns").toOption | none
  guard ((arg.getObjValAs? String "name").toOption == some "amountResult")
  guard ((arg.getObjValAs? String "visibility").toOption == some "public")
  guard ((arg.getObjValAs? String "type").toOption == some "UIntRange<65536>")
  (arg.getObjVal? "expression").toOption

/-- Inspect starts with a typed two-cell state. The constructor is a separate
operation. Neither this match nor execution assumes how those cells arose. -/
def identified (raw : Json) : _root_.Bool :=
  (raw.getObjValAs? String "contractName").toOption == some "ConstructorPreflight" &&
  (raw.getObjValAs? String "entrypoint").toOption == some "inspect" &&
  (raw.getObjValAs? String "nativeCircuitFile").toOption == some "ConstructorPreflight.inspect.zkir" &&
  (raw.getObjValAs? String "target").toOption == some "midnight-ledger-9-zkir-3.2.1" &&
  (raw.getObjValAs? Nat "schemaVersion").toOption == some 1 &&
  !(raw.getObjVal? "callInputs").isOk &&
  (raw.getObjVal? "circuit").toOption == some (json% {
    "name":"constructorPreflightInputs","inputs":[{"name":"allowCall","type":"Bool","visibility":"public"}],
    "outputs":[],"constraints":[{"tag":"eq","left":$(reference "allowCall"),
      "right":{"tag":"bool","value":true}}]}) &&
  (raw.getObjVal? "state").toOption == some (json% [
    {"kind":{"cell":"UIntRange<65536>"},"name":"initialAmount","sealed":true},
    {"kind":{"cell":"Bool"},"name":"spent"}]) &&
  (raw.getObjVal? "reads").toOption == some (json% [
    {"name":"allowCall","type":"Bool"},{"name":"observedAmount","type":"UIntRange<65536>"},
    {"name":"wasSpent","type":"Bool"}]) &&
  (raw.getObjVal? "guards").toOption == some (json% [
    {"tag":"eq","left":$(reference "wasSpent"),"right":{"tag":"bool","value":false}}]) &&
  (returnExpression raw).any (fun expr => ImpactExpressionComparison.«matches» 2 expr (reference "observedAmount"))

def Matches (raw : Json) : Prop :=
  identified raw = Bool.true ∧ ImpactScheduleComparison.«matches» 4 raw referencePlan = Bool.true

def matchesPlan (raw : Json) : _root_.Bool :=
  identified raw && ImpactScheduleComparison.«matches» 4 raw referencePlan

def context : EvalContext :=
  {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}

def environment (allow : _root_.Bool) (amount : Scalar) (spent : _root_.Bool) : EvalEnv :=
  [("allowCall", .bool allow), ("observedAmount", .uint 65535 amount.val), ("wasSpent", .bool spent)]

def operations (allow : _root_.Bool) (amount : Scalar) (spent : _root_.Bool) : List NativeState.Op :=
  [.push (field (bit allow)) Bool.false, .popeq (field (bit allow)),
   .dup, .index 0 Bool.false, .popeq (field amount),
   .dup, .index 1 Bool.false, .popeq (field (bit spent)),
   .push (field one) Bool.false, .push (field one) Bool.true, .insert 1]

def initial (amount : Scalar) (spent : _root_.Bool) : Machine :=
  ⟨[.vector [.cell (field amount), .cell (field (bit spent))]], []⟩

def successor (amount : Scalar) : Machine :=
  ⟨[.vector [.cell (field amount), .cell (field one)]], [field one, field amount, field zero]⟩

private theorem decoded : decodePlanOperations referencePlan = .ok schedule := by
  with_unfolding_all rfl

private theorem readAmount (allow : _root_.Bool) (x : Scalar) (spent : _root_.Bool)
    (bound : x.val < 65536) (fuel : Nat) :
    ImpactExpressionEvaluation.evaluate (fuel + 1) context (environment allow x spent)
      (reference "observedAmount") = some (.uint 65535 x.val) := by
  have dec : ImpactExpressionNode.decode (reference "observedAmount") =
      .ok (.reference "observedAmount") := by with_unfolding_all rfl
  have lookup : (environment allow x spent).lookup "observedAmount" = some (.uint 65535 x.val) := rfl
  rw [ImpactExpressionEvaluation.evaluate_decoded fuel context _ dec]
  simp [ImpactExpressionEvaluation.evaluateNode, ImpactExpressionEvaluation.evaluateReference,
    ImpactScalarPrimitives.canonical, context, lookup, Nat.le_of_lt_succ bound,
    show 65535 ≤ ScalarPolicy.maxUint by decide]

private theorem amountCell (allow : _root_.Bool) (x : Scalar) (spent : _root_.Bool)
    (bound : x.val < 65536) :
    ImpactOperationAgreement.evaluateAligned 3 context (environment allow x spent)
      "field" (native "observedAmount") = some (field x) := by
  have castDec : ImpactExpressionNode.decode (native "observedAmount") =
      .ok (.cast "Native" (reference "observedAmount")) := by with_unfolding_all rfl
  have parsed : ImpactScalarType.parseScalarTypeName "Native" = some .native := rfl
  have eq : ImpactExpressionEvaluation.evaluate 3 context (environment allow x spent)
      (native "observedAmount") = some (.native x.val) := by
    rw [ImpactExpressionEvaluation.evaluate_decoded 2 context _ castDec]
    simp only [ImpactExpressionEvaluation.evaluateNode, parsed, readAmount allow x spent bound 1]
    simp [ImpactScalarPrimitives.cast, ImpactScalarPrimitives.canonical,
      ImpactScalarPrimitives.scalarNumber?, ImpactScalarPrimitives.nativeLiteral, context,
      guard, Nat.le_of_lt_succ bound, show 65535 ≤ ScalarPolicy.maxUint by decide]
  unfold ImpactOperationAgreement.evaluateAligned
  rw [eq]
  change some (field (scalar x.val)) = _
  rw [show scalar x.val = x from Fin.ext (scalar_no_wrap _ x.isLt)]

private theorem constantValue (env : EvalEnv) (fuel : Nat) (raw : Json)
    (text : String) (n : Nat) (decodedValue : ImpactExpressionNode.decode raw = .ok (.native text))
    (parsed : ImpactDecimal.parseCanonical text = some n) (bound : n < Field.modulus) :
    ImpactExpressionEvaluation.evaluate (fuel + 1) context env raw = some (.native n) := by
  rw [ImpactExpressionEvaluation.evaluate_decoded fuel context _ decodedValue]
  simp [ImpactExpressionEvaluation.evaluateNode, parsed, ImpactScalarPrimitives.nativeLiteral, context, bound]

private theorem referenceEvaluates (allow : _root_.Bool) (x : Scalar) (spent : _root_.Bool)
    (bound : x.val < 65536) :
    ImpactPlanAgreement.evaluatePlan 3 context (environment allow x spent) referencePlan =
      some (operations allow x spent) := by
  unfold ImpactPlanAgreement.evaluatePlan
  rw [decoded]
  let env := environment allow x spent
  change (schedule.mapM (ImpactScheduledAgreement.evaluateScheduledOperation 3 context env)).map
    List.flatten = _
  have first : ImpactOperationAgreement.evaluateAligned 3 context env "field" (native "allowCall") =
      some (field (bit allow)) := by cases allow <;> with_unfolding_all rfl
  have second : ImpactOperationAgreement.evaluateAligned 3 context env "field" (native "wasSpent") =
      some (field (bit spent)) := by cases spent <;> with_unfolding_all rfl
  have amount : ImpactOperationAgreement.evaluateAligned 3 context env "field" (native "observedAmount") =
      some (field x) := amountCell allow x spent bound
  have oneValue (fuel : Nat) := constantValue env fuel slot "1" 1 (by with_unfolding_all rfl)
    (by rw [← ImpactDecimal.parseCanonical_toString 1]; rfl) (by decide)
  have zeroValue := constantValue env 1 inactive "0" 0 (by with_unfolding_all rfl)
    (by rw [← ImpactDecimal.parseCanonical_toString 0]; rfl) (by decide)
  have selectDec : ImpactExpressionNode.decode writeValue =
      .ok (.select enabled slot inactive) := by with_unfolding_all rfl
  have condVal : ImpactExpressionEvaluation.evaluate 2 context env enabled =
      some (.bool Bool.true) := by with_unfolding_all rfl
  have written : ImpactExpressionEvaluation.evaluate 3 context env writeValue =
      some (.native 1) := by
    rw [ImpactExpressionEvaluation.evaluate_decoded 2 context env selectDec]
    simp only [ImpactExpressionEvaluation.evaluateNode, condVal, oneValue 1, zeroValue]
    rfl
  have atSlot : ImpactOperationAgreement.evaluateAligned 3 context env "field" slot =
      some (field one) := by
    unfold ImpactOperationAgreement.evaluateAligned
    rw [oneValue 2]
    rfl
  have stored : ImpactOperationAgreement.evaluateAligned 3 context env "field" writeValue =
      some (field one) := by
    unfold ImpactOperationAgreement.evaluateAligned
    rw [written]
    rfl
  simp [schedule, List.mapM_cons, List.mapM_nil, ImpactScheduledAgreement.evaluateScheduledOperation,
    ImpactScheduledAgreement.evaluateActivityGuard, Option.getD_none,
    ImpactOperationAgreement.evaluateOperation, first, second, amount, atSlot, stored, operations]
  rfl

theorem evaluate (raw : Json) (matched : Matches raw) (allow : _root_.Bool)
    (x : Scalar) (spent : _root_.Bool) (bound : x.val < 65536) :
    ImpactPlanAgreement.evaluatePlan 3 context (environment allow x spent) raw =
      some (operations allow x spent) := by
  rw [(ImpactScheduleComparison.evaluations_eq_of_matches matched.2 3 context
    (environment allow x spent) (fun _ => none)).1]
  exact referenceEvaluates allow x spent bound

theorem activity (raw : Json) (matched : Matches raw) (env : EvalEnv) :
    ImpactTranscriptSchedule.evaluateSchedule 3 context env (fun _ => none) raw =
      some (List.replicate 11 none) := by
  rw [(ImpactScheduleComparison.evaluations_eq_of_matches matched.2 3 context env
    (fun _ => none)).2]
  unfold ImpactTranscriptSchedule.evaluateSchedule
  rw [decoded]
  rfl

theorem evaluate_return (raw : Json) (matched : Matches raw) (allow : _root_.Bool)
    (x : Scalar) (spent : _root_.Bool) (bound : x.val < 65536) :
    (returnExpression raw).bind (ImpactExpressionEvaluation.evaluate 1 context (environment allow x spent)) =
      some (.uint 65535 x.val) := by
  have h := (Bool.and_eq_true _ _).mp matched.1 |>.2
  cases expr : returnExpression raw with
  | none => simp [expr] at h
  | some value =>
    have ok : ImpactExpressionComparison.«matches» 2 value (reference "observedAmount") = Bool.true := by
      simpa [expr] using h
    change ImpactExpressionEvaluation.evaluate 1 context (environment allow x spent) value = _
    rw [ImpactExpressionComparison.evaluate_eq_of_matches ok]
    exact readAmount allow x spent bound 0

theorem transcript_iff (allow : _root_.Bool) (supplied value : Scalar) (spent : _root_.Bool) :
    NativeState.groups (operations allow supplied spent) = SDKConstructorInspectRelation.groups value ↔
      allow = Bool.true ∧ supplied = value ∧ spent = Bool.false := by
  cases allow <;> cases spent <;>
    simp [NativeState.groups, operations, Op.fields, Cell.fields, field,
      SDKConstructorInspectRelation.groups, bit, show scalar 1 = one by rfl,
      show scalar 0 = zero by rfl, zero_ne_one, Ne.symm zero_ne_one]

/-- Both reads compare the entire aligned cell. A successful insertion
preserves slot zero, updates only slot one and records all three reads. -/
theorem execute_iff (observed prior : Scalar) (spent : _root_.Bool) (after : Machine) :
    run (operations Bool.true observed Bool.false) (initial prior spent) = some after ↔
      observed = prior ∧ spent = Bool.false ∧ after = successor prior := by
  unfold operations initial
  rw [run_push, run_popeq, ite_eq_left rfl, run_dup,
    run_index_vector _ 0 _ (.cell (field prior)) _ _ _ (by rfl)]
  change run (.popeq (field observed) :: _) ⟨.cell (field prior) :: _, _⟩ = some after ↔ _
  rw [run_popeq]
  by_cases eq : prior = observed
  · subst observed
    rw [ite_eq_left rfl, ite_eq_right Bool.false_ne_true, run_dup, run_index_vector _ 1 _ (.cell (field (bit spent))) _ _ _ (by rfl)]
    change run (.popeq _ :: _) ⟨.cell (field (bit spent)) :: _, _⟩ = some after ↔ _
    rw [run_popeq]
    cases spent
    · rw [ite_eq_left rfl, ite_eq_right Bool.false_ne_true, run_push, run_push]
      change some (successor prior) = some after ↔ _
      simp [eq_comm]
    · simp [field, bit, Ne.symm zero_ne_one]
  · simp [field, eq, Ne.symm eq]

def embed (amount : Fin 65536) : Scalar :=
  ⟨amount.val, Nat.lt_trans amount.isLt (by decide)⟩

/-- The public read operands, typed plan inputs, hidden stream and return
are candidates. Their agreement with the two-cell ledger must be proved. -/
structure Observation where
  amountRead : Scalar
  spentRead : Scalar
  planAllow : _root_.Bool
  planAmount : Fin 65536
  planSpent : _root_.Bool
  hidden : List Scalar
  returns : List Scalar

def observed (amount : Fin 65536) : Observation :=
  ⟨embed amount, zero, Bool.true, amount, Bool.false, [], [embed amount]⟩

def Accepted (raw call : Json) (hash : Hash) (allow : _root_.Bool) (amount : Fin 65536)
    (spent : _root_.Bool) (obs : Observation) (after : Machine) : Prop :=
  let env := environment obs.planAllow (embed obs.planAmount) obs.planSpent
  ∃ ops p w,
    ImpactPlanAgreement.evaluatePlan 3 context env raw = some ops ∧
    NativeRelationJson.decode call = .ok p ∧
    CircuitSatisfies hash p ⟨[bit allow, obs.amountRead, obs.spentRead], obs.hidden⟩
      w (NativeState.groups ops) ∧
    ImpactTranscriptSchedule.evaluateSchedule 3 context env (fun _ => none) raw =
      some (p.skips w) ∧
    run ops (initial (embed amount) spent) = some after ∧
    p.returns w = obs.returns ∧
    (returnExpression raw).bind (ImpactExpressionEvaluation.evaluate 1 context env) =
      some (.uint 65535 obs.amountRead.val)

theorem accepted_iff (raw call : Json) (matched : Matches raw)
    (checked : SDKConstructorInspectRelation.checked call = Bool.true)
    (hash : Hash) (allow : _root_.Bool) (amount : Fin 65536) (spent : _root_.Bool)
    (obs : Observation) (after : Machine) :
    Accepted raw call hash allow amount spent obs after ↔
      allow = Bool.true ∧ spent = Bool.false ∧ obs = observed amount ∧
        after = successor (embed amount) := by
  have decodedCall := SDKConstructorInspectRelation.decode_checked checked
  constructor
  · rcases obs with ⟨x, flag, given, supplied, readFlag, hidden, returns⟩
    simp only [Accepted]
    rintro ⟨ops, p, w, evaluated, relation, sat, _, ran, returned, _⟩
    rw [evaluate raw matched _ _ _ supplied.isLt] at evaluated
    cases evaluated
    rw [decodedCall] at relation
    cases relation
    obtain ⟨allowed, _, clear, empty, transcript, retValues, _⟩ := SDKConstructorInspectRelation.sound sat
    have truth : allow = Bool.true := by
      cases allow <;> simp [bit, zero_ne_one] at allowed ⊢
    obtain ⟨rfl, observedValue, rfl⟩ := (transcript_iff given (embed supplied) x readFlag).mp transcript
    obtain ⟨same, unused, final⟩ := (execute_iff _ _ _ _).mp ran
    have inputEq : supplied = amount := Fin.ext (congrArg (fun y : Scalar => y.val) same)
    have retValuesEq := returned.symm.trans retValues
    refine ⟨truth, unused, ?_, final⟩
    rw [clear, empty, retValuesEq, ← observedValue, inputEq]
    rfl
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    have bound : (embed amount).val < 65536 := amount.isLt
    obtain ⟨w, sat⟩ := SDKConstructorInspectRelation.complete hash _ bound
    obtain ⟨_, _, _, _, _, retValues, skips⟩ := SDKConstructorInspectRelation.sound sat
    refine ⟨operations Bool.true (embed amount) Bool.false, _, w,
      evaluate raw matched _ _ _ bound, decodedCall, ?_, ?_, ?_, retValues, evaluate_return raw matched _ _ _ bound⟩
    · rw [(transcript_iff _ _ (embed amount) _).mpr ⟨rfl, rfl, rfl⟩]
      exact sat
    · rw [activity raw matched, skips]
    · exact (execute_iff _ _ _ _).mpr ⟨rfl, rfl, rfl⟩

end Noctium.SDKConstructorInspectImpact
