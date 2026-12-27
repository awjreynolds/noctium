import Noctium.Verification.ImpactScheduleComparison
import proofs.EscrowVaultPayout
import proofs.StoredOperands

namespace Noctium.EscrowVaultSchedule

open Lean Verification Verification.NativeRelation Verification.NativeState
open ImpactWireDecoder ImpactPlanAgreement ImpactScheduledAgreement
open ImpactOperationAgreement ImpactExpressionEvaluation
open EscrowVaultPayout (operations amount)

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
  Json.mkObj [("alignment", .str "bytes:8"), ("expression", expr), ("op", .str "popeq")]

private def push (alignment : String) (expr : Json) (storage : _root_.Bool) : Json :=
  Json.mkObj [("alignment", .str alignment), ("expression", expr),
    ("op", .str "push"), ("storage", .bool storage)]

private def insertOne : Json :=
  Json.mkObj [("n", toJson (1 : Nat)), ("op", .str "insert")]

/-- Independent wire specification for the fifteen scalar operations after
the registry address read and kernel claim. -/
def referencePlan : Json :=
  Json.mkObj [("operations", .arr #[
    Json.mkObj [("op", .str "dup")], index 1, popeq (asNative (reference "funded")),
    Json.mkObj [("op", .str "dup")], index 2, popeq (asNative (reference "previousCredit")),
    push "bytes:1" (constant 1) Bool.false, push "bytes:8" (asNative uintZero) Bool.true, insertOne,
    push "bytes:1" (constant 2) Bool.false,
    push "bytes:8" (asNative (reference "funded")) Bool.true, insertOne,
    push "bytes:1" (constant 3) Bool.false,
    push "field" (reference "beneficiary") Bool.true, insertOne])]

def Matches (raw : Json) : Prop :=
  ImpactScheduleComparison.«matches» 4 raw referencePlan = Bool.true

private def schedule : List ScheduledOperation :=
  [⟨none, .dup⟩, ⟨none, .index 1 Bool.false none⟩,
   ⟨none, .popeq "bytes:8" (asNative (reference "funded"))⟩,
   ⟨none, .dup⟩, ⟨none, .index 2 Bool.false none⟩,
   ⟨none, .popeq "bytes:8" (asNative (reference "previousCredit"))⟩,
   ⟨none, .push Bool.false "bytes:1" (constant 1)⟩,
   ⟨none, .push Bool.true "bytes:8" (asNative uintZero)⟩, ⟨none, .insert 1⟩,
   ⟨none, .push Bool.false "bytes:1" (constant 2)⟩,
   ⟨none, .push Bool.true "bytes:8" (asNative (reference "funded"))⟩, ⟨none, .insert 1⟩,
   ⟨none, .push Bool.false "bytes:1" (constant 3)⟩,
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
    evaluateAligned 2 context env "bytes:8" (asNative (reference name)) = some (amount value) := by
  exact StoredOperands.sized_operand (value := value) 8
    (StoredOperands.uint_cast rfl (by with_unfolding_all rfl) (by with_unfolding_all rfl) lookup
      (by decide) (Nat.le_of_lt_succ width)) ⟨by decide, by decide, width⟩

private theorem slotOperand (env : EvalEnv) (slot : Nat) (bound : slot < 256) :
    evaluateAligned 2 context env "bytes:1" (constant slot) = some (slotKey slot) :=
  StoredOperands.slot_operand slot bound rfl (by with_unfolding_all rfl)

private theorem cleared (env : EvalEnv) :
    evaluateAligned 2 context env "bytes:8" (asNative uintZero) = some (amount zero) := by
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
