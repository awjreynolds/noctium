import proofs.SDKPairArgumentsRelation
import proofs.SDKPairWitnessImpact

namespace Noctium.SDKPairArgumentsImpact

open Lean Verification NativeRelation NativeState
open SDKPairWitnessImpact (context environment operations)

abbrev referencePlan := SDKPairWitnessImpact.referencePlan
abbrev initial := SDKPairWitnessImpact.initial
abbrev successor := SDKPairWitnessImpact.successor

private def resultRef : Json := json% {"tag":"reference","name":"result.amount"}
private def amount : Json := json% {"tag":"cast","type":"UIntRange<256>","value":$(resultRef)}

private def returnExpression (raw : Json) : Option Json := do
  let #[arg] ← (raw.getObjValAs? (Array Json) "returns").toOption | none
  guard ((arg.getObjValAs? String "name").toOption == some "amount")
  guard ((arg.getObjValAs? String "visibility").toOption == some "public")
  guard ((arg.getObjValAs? String "type").toOption == some "UIntRange<256>")
  (arg.getObjVal? "expression").toOption

def identified (raw : Json) : _root_.Bool :=
  (raw.getObjValAs? String "contractName").toOption == some "TypedWitness.PairCallArguments" &&
  (raw.getObjValAs? String "entrypoint").toOption == some "claim" &&
  (raw.getObjValAs? String "nativeCircuitFile").toOption == some "TypedWitness.PairCallArguments.claim.zkir" &&
  (raw.getObjValAs? String "target").toOption == some "midnight-ledger-10-zkir-4.0.0-rc.2" &&
  NativeRelationJson.currentPlan raw ["constructor", "callInputs", "callInputViews", "returns"] &&
  NativeRelationJson.sameJson 3 (raw.getObjValD "constructor")
    (json% {"parameters":[],"initializers":[]}) &&
  NativeRelationJson.sameJson 5 (raw.getObjValD "state")
    (json% [{"name":"total","kind":{"cell":"UIntRange<256>"}}]) &&
  (raw.getObjValAs? (List String) "callInputs").toOption == some ["request.amount", "request.okay"] &&
  NativeRelationJson.sameJson 6 (raw.getObjValD "callInputViews")
    (json% [{"name":"request","fields":[{"name":"request.amount","type":"UIntRange<256>"},
      {"name":"request.okay","type":"Bool"}]}]) &&
  (returnExpression raw).any (fun expr => ImpactExpressionComparison.«matches» 3 expr amount)

def Matches (raw : Json) : Prop :=
  identified raw = Bool.true ∧ ImpactScheduleComparison.«matches» 4 raw referencePlan = Bool.true

def matchesPlan (raw : Json) : _root_.Bool :=
  identified raw && ImpactScheduleComparison.«matches» 4 raw referencePlan

/-- The same five operations have already been evaluated for the sibling entry.
Transport only the operation schedule, leaving the new ABI checked separately. -/
private def sibling : Json :=
  json% {"contractName":"TypedWitness.PairWitness","entrypoint":"claim",
    "nativeCircuitFile":"TypedWitness.PairWitness.claim.zkir",
    "target":"midnight-ledger-10-zkir-4.0.0-rc.2","stateLayout":$(NativeRelationJson.checkedLayout),
    "operations":$(referencePlan.getObjValD "operations"),"schemaVersion":2,
    "constructor":{"parameters":[],"initializers":[]},
    "targetProfile":null,"state":[{"name":"total","kind":{"cell":"UIntRange<256>"}}],"circuit":{"sharedBindings":[]},"reads":null,"guards":null}

private theorem siblingMatched : SDKPairWitnessImpact.Matches sibling := by
  constructor <;> with_unfolding_all rfl

theorem evaluate (raw : Json) (matched : Matches raw) (given result : Scalar)
    (givenBound : given.val ≤ 255) (resultBound : result.val ≤ 255) :
    ImpactPlanAgreement.evaluatePlan 3 context (environment given result) raw =
      some (operations given result) := by
  have same := fun {plan : Json}
    (ok : ImpactScheduleComparison.«matches» 4 plan referencePlan = Bool.true) =>
      (ImpactScheduleComparison.evaluations_eq_of_matches ok 3 context
        (environment given result) (fun _ => none)).1
  rw [same matched.2, ← same siblingMatched.2]
  exact SDKPairWitnessImpact.evaluate sibling siblingMatched given result givenBound resultBound

theorem activity (raw : Json) (matched : Matches raw) (env : EvalEnv) :
    ImpactTranscriptSchedule.evaluateSchedule 3 context env (fun _ => none) raw =
      some (List.replicate 5 none) := by
  have same := fun {plan : Json}
    (ok : ImpactScheduleComparison.«matches» 4 plan referencePlan = Bool.true) =>
      (ImpactScheduleComparison.evaluations_eq_of_matches ok 3 context env (fun _ => none)).2
  rw [same matched.2, ← same siblingMatched.2]
  exact SDKPairWitnessImpact.activity sibling siblingMatched env

theorem evaluate_return (raw : Json) (matched : Matches raw) (given result : Scalar)
    (bound : result.val ≤ 255) :
    (returnExpression raw).bind (ImpactExpressionEvaluation.evaluate 2 context
      (environment given result)) = some (.uint 255 result.val) := by
  let env := environment given result
  have h := (Bool.and_eq_true _ _).mp matched.1 |>.2
  cases expr : returnExpression raw with
  | none => simp [expr] at h
  | some value =>
    have ok : ImpactExpressionComparison.«matches» 3 value amount = Bool.true := by
      simpa [expr] using h
    change ImpactExpressionEvaluation.evaluate 2 context env value = _
    rw [ImpactExpressionComparison.evaluate_eq_of_matches ok]
    have refDecoded : ImpactExpressionNode.decode resultRef =
        .ok (.reference "result.amount") := by with_unfolding_all rfl
    have readValue : ImpactExpressionEvaluation.evaluate 1 context env resultRef =
        some (.native result.val) := by
      rw [ImpactExpressionEvaluation.evaluate_decoded 0 context env refDecoded]
      have lookup : env.lookup "result.amount" = some (.native result.val) := rfl
      simp [ImpactExpressionEvaluation.evaluateNode, ImpactExpressionEvaluation.evaluateReference,
        lookup, ImpactScalarPrimitives.canonical, context]
    have inner : ImpactExpressionNode.decode amount =
        .ok (.cast "UIntRange<256>" resultRef) := by with_unfolding_all rfl
    have uint : ImpactScalarType.parseScalarTypeName "UIntRange<256>" = some (.uint 255) :=
      ImpactScalarType.parseScalarTypeName_uint 255 (by decide)
    rw [ImpactExpressionEvaluation.evaluate_decoded 1 context env inner]
    simp only [ImpactExpressionEvaluation.evaluateNode, readValue, uint]
    simp [context, ImpactScalarPrimitives.cast, ImpactScalarPrimitives.scalarNumber?,
      ImpactScalarPrimitives.canonical, ImpactScalarPrimitives.uintLiteral, guard, bound,
      show 255 ≤ ScalarPolicy.maxUint by decide]

/-- One assignment binds the request header, private replies, public groups
and returned amount. The decoded return expression must agree with that amount. -/
def Accepted (raw call : Json) (hash : Hash) (x old supplied proposed : Scalar)
    (arguments inputs returns : List Scalar) (after : Machine) : Prop :=
  ∃ ops p w,
    ImpactPlanAgreement.evaluatePlan 3 context (environment supplied proposed) raw = some ops ∧
    NativeRelationJson.decodeScalarCall call = .ok p ∧
    CircuitSatisfies hash p.body ⟨[x], inputs⟩ w (NativeState.groups ops) ∧
    SDKPairArgumentsRelation.Header p w arguments returns ∧
    ImpactTranscriptSchedule.evaluateSchedule 3 context (environment supplied proposed) (fun _ => none) raw =
      some (p.body.skips w) ∧ run ops (initial old) = some after ∧
    (returnExpression raw).bind (ImpactExpressionEvaluation.evaluate 2 context
      (environment supplied proposed)) = some (.uint 255 proposed.val)

theorem operand_bounds (plan : Json) (matched : Matches plan)
    (supplied proposed : Scalar) (ops : List NativeState.Op)
    (ran : ImpactPlanAgreement.evaluatePlan 3 context (environment supplied proposed) plan = some ops) :
    supplied.val ≤ 255 ∧ proposed.val ≤ 255 := by
  apply SDKPairWitnessImpact.operand_bounds sibling siblingMatched supplied proposed ops
  rw [(ImpactScheduleComparison.evaluations_eq_of_matches siblingMatched.2 3 context
    (environment supplied proposed) (fun _ => none)).1]
  exact (ImpactScheduleComparison.evaluations_eq_of_matches matched.2 3 context
    (environment supplied proposed) (fun _ => none)).1.symm.trans ran

theorem accepted_iff (raw call : Json) (matched : Matches raw)
    (checked : SDKPairArgumentsRelation.checked call = Bool.true)
    (hash : Hash) (x old supplied proposed : Scalar) (arguments inputs returns : List Scalar)
    (after : Machine) :
    Accepted raw call hash x old supplied proposed arguments inputs returns after ↔
      x.val < 256 ∧ (∃ a b : Scalar, a.val < 256 ∧ b.val < 2 ∧ arguments = [a, b]) ∧
      inputs = [x, one] ∧ returns = [x] ∧ supplied = x ∧ proposed = x ∧ after = successor x := by
  have decodedCall := SDKPairArgumentsRelation.decode_checked checked
  have final (y : Scalar) (bound : y.val ≤ 255) :
      run (operations y y) (initial old) = some (successor y) := by
    have result := SDKPairWitnessImpact.execute sibling siblingMatched y y old bound rfl
    rw [SDKPairWitnessImpact.evaluate sibling siblingMatched _ _ bound bound] at result
    exact result
  constructor
  · rintro ⟨ops, p, w, evaluated, relation, sat, header, _, ran, _⟩
    obtain ⟨suppliedBound, proposedBound⟩ := operand_bounds raw matched supplied proposed ops evaluated
    rw [evaluate raw matched _ _ suppliedBound proposedBound] at evaluated
    cases evaluated
    rw [decodedCall] at relation
    cases relation
    obtain ⟨bound, args, replies, returned, transcript, _⟩ := SDKPairArgumentsRelation.sound sat header
    obtain ⟨given, written⟩ := (SDKPairWitnessImpact.transcript_iff x supplied proposed).mp transcript
    subst supplied proposed
    exact ⟨bound, args, replies, returned, rfl, rfl,
      Option.some.inj (ran.symm.trans (final x proposedBound))⟩
  · rintro ⟨bound, ⟨a, b, ha, hb, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
    have proposedBound : proposed.val ≤ 255 := Nat.le_of_lt_succ bound
    obtain ⟨w, sat, header⟩ := SDKPairArgumentsRelation.complete hash proposed a b bound ha hb
    refine ⟨operations proposed proposed, _, w, evaluate raw matched _ _ proposedBound proposedBound,
      decodedCall, ?_, header, ?_, final proposed proposedBound, evaluate_return raw matched _ _ proposedBound⟩
    · rw [(SDKPairWitnessImpact.transcript_iff proposed proposed proposed).mpr ⟨rfl, rfl⟩]
      exact sat
    · rw [activity raw matched]
      rfl

theorem wide_operand_refused (raw call : Json) (matched : Matches raw)
    (hash : Hash) (x old supplied proposed : Scalar) (arguments inputs returns : List Scalar) (after : Machine)
    (wide : 255 < supplied.val ∨ 255 < proposed.val) :
    ¬ Accepted raw call hash x old supplied proposed arguments inputs returns after := by
  rintro ⟨ops, _, _, evaluated, _⟩
  have bounds := operand_bounds raw matched supplied proposed ops evaluated
  omega

end Noctium.SDKPairArgumentsImpact
