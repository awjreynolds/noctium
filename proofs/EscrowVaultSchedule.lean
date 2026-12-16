import Noctium.Verification.ImpactScheduleComparison
import proofs.EscrowVaultPayout

namespace Noctium.EscrowVaultSchedule

open Lean Verification Verification.NativeRelation Verification.NativeState
open ImpactWireDecoder ImpactPlanAgreement ImpactScheduledAgreement
open ImpactOperationAgreement ImpactExpressionEvaluation
open EscrowVaultPayout (operations)

def context : EvalContext :=
  {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}

def environment (funded previous beneficiary : Scalar) : EvalEnv :=
  [("funded", .uint (2 ^ 64 - 1) funded.val),
   ("previousCredit", .uint (2 ^ 64 - 1) previous.val),
   ("beneficiary", .native beneficiary.val)]

private def reference (name : String) : Json :=
  Json.mkObj [("name", .str name), ("tag", .str "reference")]

private def asNative (value : Json) : Json :=
  Json.mkObj [("tag", .str "cast"), ("type", .str "Native"), ("value", value)]

private def uintZero : Json :=
  Json.mkObj [("maximum", .str (toString (2 ^ 64 - 1 : Nat))), ("tag", .str "uint"),
    ("value", .str (toString (0 : Nat)))]

private def constant (value : Nat) : Json :=
  Json.mkObj [("tag", .str "constant"), ("value", .str (toString value))]

private def index (slot : Nat) : Json :=
  Json.mkObj [("op", .str "index"), ("pushPath", .bool Bool.false), ("slot", toJson slot)]

private def popeq (expr : Json) : Json :=
  Json.mkObj [("alignment", .str "field"), ("expression", expr), ("op", .str "popeq")]

private def push (expr : Json) (storage : _root_.Bool) : Json :=
  Json.mkObj [("alignment", .str "field"), ("expression", expr),
    ("op", .str "push"), ("storage", .bool storage)]

private def insertOne : Json :=
  Json.mkObj [("n", toJson (1 : Nat)), ("op", .str "insert")]

/-- Independent wire specification for the fifteen scalar operations after
the registry address read and kernel claim. -/
def referencePlan : Json :=
  Json.mkObj [("operations", .arr #[
    Json.mkObj [("op", .str "dup")], index 1, popeq (asNative (reference "funded")),
    Json.mkObj [("op", .str "dup")], index 2, popeq (asNative (reference "previousCredit")),
    push (constant 1) Bool.false, push (asNative uintZero) Bool.true, insertOne,
    push (constant 2) Bool.false, push (asNative (reference "funded")) Bool.true, insertOne,
    push (constant 3) Bool.false, push (reference "beneficiary") Bool.true, insertOne])]

def Matches (raw : Json) : Prop :=
  ImpactScheduleComparison.«matches» 4 raw referencePlan = Bool.true

private def schedule : List ScheduledOperation :=
  [⟨none, .dup⟩, ⟨none, .index 1 Bool.false none⟩,
   ⟨none, .popeq "field" (asNative (reference "funded"))⟩,
   ⟨none, .dup⟩, ⟨none, .index 2 Bool.false none⟩,
   ⟨none, .popeq "field" (asNative (reference "previousCredit"))⟩,
   ⟨none, .push Bool.false "field" (constant 1)⟩,
   ⟨none, .push Bool.true "field" (asNative uintZero)⟩, ⟨none, .insert 1⟩,
   ⟨none, .push Bool.false "field" (constant 2)⟩,
   ⟨none, .push Bool.true "field" (asNative (reference "funded"))⟩, ⟨none, .insert 1⟩,
   ⟨none, .push Bool.false "field" (constant 3)⟩,
   ⟨none, .push Bool.true "field" (reference "beneficiary")⟩, ⟨none, .insert 1⟩]

private theorem decoded : decodePlanOperations referencePlan = .ok schedule := by
  with_unfolding_all rfl

theorem activity (raw : Json) (matched : Matches raw) (env : EvalEnv) :
    ImpactTranscriptSchedule.evaluateSchedule 2 context env (fun _ => none) raw =
      some (List.replicate 15 none) := by
  rw [(ImpactScheduleComparison.evaluations_eq_of_matches matched 2 context env
    (fun _ => none)).2]
  unfold ImpactTranscriptSchedule.evaluateSchedule
  rw [decoded]
  rfl

private theorem nativeRead (env : EvalEnv) (value : Scalar)
    (lookup : env.lookup "beneficiary" = some (.native value.val)) :
    evaluateAligned 2 context env "field" (reference "beneficiary") = some (field value) := by
  have decodedName : ImpactExpressionNode.decode (reference "beneficiary") =
      .ok (.reference "beneficiary") := by with_unfolding_all rfl
  have found : ImpactExpressionEvaluation.evaluate 2 context env (reference "beneficiary") =
      some (.native value.val) := by
    rw [evaluate_decoded 1 context env decodedName]
    simp [evaluateNode, evaluateReference, lookup, ImpactScalarPrimitives.canonical,
      context, value.isLt]
  have canonical : scalar value.val = value := Fin.ext (scalar_no_wrap _ value.isLt)
  unfold evaluateAligned
  rw [found]
  change some (field (scalar value.val)) = _
  rw [canonical]

private theorem amountRead (name : String) (env : EvalEnv) (value : Scalar)
    (lookup : env.lookup name = some (.uint (2 ^ 64 - 1) value.val))
    (width : value.val < 2 ^ 64) :
    evaluateAligned 2 context env "field" (asNative (reference name)) = some (field value) := by
  have decodedCast : ImpactExpressionNode.decode (asNative (reference name)) =
      .ok (.cast "Native" (reference name)) := by with_unfolding_all rfl
  have decodedName : ImpactExpressionNode.decode (reference name) =
      .ok (.reference name) := by with_unfolding_all rfl
  have limit : 2 ^ 64 - 1 ≤ ScalarPolicy.maxUint := by decide
  have bounded : value.val ≤ 2 ^ 64 - 1 := by omega
  have canonical : ImpactScalarPrimitives.canonical context.modulus
      (.uint (2 ^ 64 - 1) value.val) = Bool.true := by
    simp only [ImpactScalarPrimitives.canonical, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨limit, bounded⟩, value.isLt⟩
  have found : ImpactExpressionEvaluation.evaluate 1 context env (reference name) =
      some (.uint (2 ^ 64 - 1) value.val) := by
    rw [evaluate_decoded 0 context env decodedName]
    simp [evaluateNode, evaluateReference, lookup, canonical]
  have cast : ImpactExpressionEvaluation.evaluate 2 context env (asNative (reference name)) =
      some (.native value.val) := by
    rw [evaluate_decoded 1 context env decodedCast]
    simp only [evaluateNode, found]
    change ImpactScalarPrimitives.cast context.modulus .native (.uint (2 ^ 64 - 1) value.val) = _
    simp [ImpactScalarPrimitives.cast, canonical, ImpactScalarPrimitives.scalarNumber?,
      ImpactScalarPrimitives.nativeLiteral, show value.val < context.modulus from value.isLt]
    rfl
  unfold evaluateAligned
  rw [cast]
  change some (field (scalar value.val)) = _
  rw [show scalar value.val = value from Fin.ext (scalar_no_wrap _ value.isLt)]

private theorem slotOperand (env : EvalEnv) (slot : Nat) (bound : slot < context.modulus) :
    evaluateAligned 2 context env "field" (constant slot) = some (field (scalar slot)) := by
  have decodedLiteral : ImpactExpressionNode.decode (constant slot) =
      .ok (.native (toString slot)) := by with_unfolding_all rfl
  unfold evaluateAligned
  rw [evaluate_decoded 1 context env decodedLiteral]
  simp only [evaluateNode, ImpactDecimal.parseCanonical_toString, Bind.bind, Option.bind_some,
    ImpactScalarPrimitives.nativeLiteral, ite_eq_left bound]
  rfl

private theorem cleared (env : EvalEnv) :
    evaluateAligned 2 context env "field" (asNative uintZero) = some (field zero) := by
  have decodedCast : ImpactExpressionNode.decode (asNative uintZero) =
      .ok (.cast "Native" uintZero) := by with_unfolding_all rfl
  have decodedZero : ImpactExpressionNode.decode uintZero =
      .ok (.uint (toString (2 ^ 64 - 1 : Nat)) (toString (0 : Nat))) := by with_unfolding_all rfl
  unfold evaluateAligned
  rw [evaluate_decoded 1 context env decodedCast]
  simp only [evaluateNode, evaluate_decoded 0 context env decodedZero,
    ImpactDecimal.parseCanonical_toString]
  rfl

theorem evaluate (raw : Json) (matched : Matches raw) (funded previous beneficiary : Scalar)
    (fundedWidth : funded.val < 2 ^ 64) (previousWidth : previous.val < 2 ^ 64) :
    ImpactPlanAgreement.evaluatePlan 2 context (environment funded previous beneficiary) raw =
      some (operations funded previous beneficiary) := by
  let env := environment funded previous beneficiary
  have funding := amountRead "funded" env funded (by rfl) fundedWidth
  have credit := amountRead "previousCredit" env previous (by rfl) previousWidth
  have payee := nativeRead env beneficiary (by rfl)
  rw [(ImpactScheduleComparison.evaluations_eq_of_matches matched 2 context env
    (fun _ => none)).1]
  unfold ImpactPlanAgreement.evaluatePlan
  rw [decoded]
  change (schedule.mapM (evaluateScheduledOperation 2 context env)).map List.flatten = _
  simp only [schedule, List.mapM_cons, List.mapM_nil, evaluateScheduledOperation,
    evaluateActivityGuard, Option.getD_none, ite_true, evaluateOperation,
    funding, credit, payee, slotOperand env 1 (by decide), slotOperand env 2 (by decide),
    slotOperand env 3 (by decide), cleared]
  rfl

end Noctium.EscrowVaultSchedule
