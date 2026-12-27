import Noctium.Verification.ImpactScheduleComparison
import proofs.ConfidentialTokenMintSupply
import proofs.ConfidentialTokenMintNativeSupply
import proofs.StoredOperands

namespace OpenZeppelinPort.ConfidentialTokenMintNativeImpact

open Lean Noctium Noctium.Verification
open NativeRelation NativeState ImpactWireDecoder ImpactScheduledAgreement
open ImpactOperationAgreement ImpactExpressionEvaluation
open OpenZeppelinPort.ConfidentialTokenMintSupply
open OpenZeppelinPort.ConfidentialTokenMintNativeSupply

/-! The scalar wire decoder handles only the last six mint operations.
The entering stack and read tape are explicit parameters. In particular the
scalar VM does not represent the preceding ciphertext and list operations. -/

private def refJson (name : String) : Json :=
  Json.mkObj [("tag", .str "reference"), ("name", .str name)]

private def castJson (ty : Ty) (value : Json) : Json :=
  Json.mkObj [("tag", .str "cast"), ("type", .str (NativeExpression.typeName ty)),
    ("value", value)]

private def wideMax := uint128Max + uint128Max

private def addition : Json :=
  Json.mkObj [("tag", .str "uadd"), ("maximum", .str (toString wideMax)),
    ("left", refJson "oldSupply"), ("right", refJson "value")]

private def oldOperand := castJson .native (refJson "oldSupply")
private def newOperand := castJson .native (castJson (.uint uint128Max) addition)
private def slotOperand := Json.mkObj [("tag", .str "constant"), ("value", .str "6")]

private def indexJson (slot : Nat) : Json :=
  Json.mkObj [("op", .str "index"), ("slot", toJson slot), ("pushPath", .bool Bool.false)]

private def pushJson (storage : _root_.Bool) (alignment : String) (value : Json) : Json :=
  Json.mkObj [("op", .str "push"), ("storage", .bool storage), ("alignment", .str alignment),
    ("expression", value)]

def expectedPlan : Json :=
  Json.mkObj [("operations", .arr #[
    Json.mkObj [("op", .str "dup")], indexJson 6,
    Json.mkObj [("op", .str "popeq"), ("alignment", .str "bytes:16"), ("expression", oldOperand)],
    pushJson Bool.false "bytes:1" slotOperand, pushJson Bool.true "bytes:16" newOperand,
    Json.mkObj [("op", .str "insert"), ("n", toJson (1 : Nat))]])]

private def schedule : List ScheduledOperation :=
  [⟨none, .dup⟩, ⟨none, .index 6 Bool.false none⟩, ⟨none, .popeq "bytes:16" oldOperand⟩,
   ⟨none, .push Bool.false "bytes:1" slotOperand⟩, ⟨none, .push Bool.true "bytes:16" newOperand⟩,
   ⟨none, .insert 1⟩]

private theorem decoded : decodePlanOperations expectedPlan = .ok schedule := by
  with_unfolding_all rfl

private theorem validUInt (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (maximum n : Nat) (supported : maximum ≤ ScalarPolicy.maxUint) (bounded : n ≤ maximum) :
    ImpactScalarPrimitives.canonical ctx.modulus (.uint maximum n) = Bool.true := by
  have fits := Nat.lt_of_le_of_lt (Nat.le_trans bounded supported) ScalarPolicy.maxUint_lt_native
  simp [ImpactScalarPrimitives.canonical, modulus, supported, bounded, fits]

private theorem readUInt (fuel : Nat) (ctx : EvalContext) (env : EvalEnv)
    (modulus : ctx.modulus = Field.modulus) (name : String) (n : Nat)
    (lookup : env.lookup name = some (.uint uint128Max n)) (bounded : n ≤ uint128Max) :
    evaluate (fuel + 1) ctx env (refJson name) = some (.uint uint128Max n) := by
  have shape : ImpactExpressionNode.decode (refJson name) = .ok (.reference name) := by
    with_unfolding_all rfl
  rw [evaluate_decoded fuel ctx env shape]
  simp [evaluateNode, evaluateReference, lookup,
    validUInt ctx modulus _ _ uint128_model_bounds.1 bounded]

private theorem fieldCast (ctx : EvalContext) (env : EvalEnv)
    (modulus : ctx.modulus = Field.modulus) (n : Nat) (bounded : n ≤ uint128Max)
    (raw : Json) (child : evaluate 3 ctx env raw = some (.uint uint128Max n)) :
    evaluateAligned 4 ctx env "bytes:16" (castJson .native raw) =
      some (sized 16 (scalar n)) := by
  have shape : ImpactExpressionNode.decode (castJson .native raw) =
      .ok (.cast (NativeExpression.typeName .native) raw) := by with_unfolding_all rfl
  have fits : n < ctx.modulus := modulus.symm ▸ Nat.lt_of_le_of_lt bounded uint128_model_bounds.2.2
  have small : (scalar n).val = n :=
    scalar_no_wrap n (Nat.lt_of_le_of_lt bounded uint128_model_bounds.2.2)
  refine StoredOperands.sized_operand 16 ?_ ⟨by decide, by decide, ?_⟩
  · rw [evaluate_decoded 3 ctx env shape, small]
    simp [evaluateNode, child, ImpactScalarType.parseScalarTypeName_native,
      ImpactScalarPrimitives.cast, validUInt ctx modulus _ _ uint128_model_bounds.1 bounded,
      ImpactScalarPrimitives.scalarNumber?, ImpactScalarPrimitives.nativeLiteral, fits]
    rfl
  · change (scalar n).val < 256 ^ 16
    rw [small]
    unfold uint128Max at bounded
    omega

private theorem sumOperand (ctx : EvalContext) (env : EvalEnv)
    (modulus : ctx.modulus = Field.modulus) (old value : Nat)
    (supply : env.lookup "oldSupply" = some (.uint uint128Max old))
    (amount : env.lookup "value" = some (.uint uint128Max value))
    (ho : old ≤ uint128Max) (hv : value ≤ uint128Max) :
    evaluate 3 ctx env (castJson (.uint uint128Max) addition) =
      if old + value ≤ uint128Max then some (.uint uint128Max (old + value)) else none := by
  have wide : wideMax ≤ ScalarPolicy.maxUint := by decide
  have positive : 0 < ctx.modulus := by rw [modulus]; decide
  have bound : old + value ≤ wideMax := Nat.add_le_add ho hv
  have fits : old + value < ctx.modulus := by
    rw [modulus]
    exact Nat.lt_of_le_of_lt (Nat.le_trans bound wide) ScalarPolicy.maxUint_lt_native
  have addShape : ImpactExpressionNode.decode addition =
      .ok (.unsigned .add (toString wideMax) (refJson "oldSupply") (refJson "value")) := by
    with_unfolding_all rfl
  have sum : evaluate 2 ctx env addition = some (.uint wideMax (old + value)) := by
    rw [evaluate_decoded 1 ctx env addShape]
    simp only [evaluateNode, ImpactDecimal.parseCanonical_toString]
    simp [readUInt 0 ctx env modulus _ _ supply ho,
      readUInt 0 ctx env modulus _ _ amount hv,
      ImpactScalarPrimitives.unsignedBinary, positive,
      validUInt ctx modulus _ _ uint128_model_bounds.1 ho,
      validUInt ctx modulus _ _ uint128_model_bounds.1 hv, ← show wideMax = uint128Max + uint128Max from rfl,
      wide, bound, fits, guard]
  have shape : ImpactExpressionNode.decode (castJson (.uint uint128Max) addition) =
      .ok (.cast (NativeExpression.typeName (.uint uint128Max)) addition) := by
    with_unfolding_all rfl
  rw [evaluate_decoded 2 ctx env shape]
  simp [evaluateNode, sum, ImpactScalarType.parseScalarTypeName_uint _ uint128_model_bounds.1,
    ImpactScalarPrimitives.cast, validUInt ctx modulus _ _ wide bound,
    ImpactScalarPrimitives.scalarNumber?, ImpactScalarPrimitives.uintLiteral, uint128_model_bounds.1,
    fits, guard]

private theorem slotField (ctx : EvalContext) (env : EvalEnv)
    (modulus : ctx.modulus = Field.modulus) :
    evaluateAligned 4 ctx env "bytes:1" slotOperand = some (slotKey 6) :=
  StoredOperands.slot_operand 6 (by decide) modulus (by with_unfolding_all rfl)

/-- Extract the six scalar operations at positions 54 through 59. Validate
the physical cell and the final read declaration before evaluating operands. -/
def projectImpact (raw : Json) : Except String Json := do
  unless (← raw.getObjValAs? Nat "schemaVersion") == 2 &&
      (← raw.getObjValAs? String "contractName") == "OpenZeppelinPort.ConfidentialToken" &&
      (← raw.getObjValAs? String "entrypoint") == "mint" &&
      (← raw.getObjValAs? String "nativeCircuitFile") == "OpenZeppelinPort.ConfidentialToken.mint.zkir" &&
      (← raw.getObjValAs? String "target") == TargetProfile.current.name &&
      (← raw.getObjVal? "targetProfile") == toJson TargetProfile.current &&
      NativeRelationJson.currentPlan raw ["callInputs", "constructor"] do
    throw "wrong mint Impact identity or target"
  let states ← (← raw.getObjVal? "state").getArr?
  let reads ← (← raw.getObjVal? "reads").getArr?
  let uintName := Json.str (NativeExpression.typeName (.uint uint128Max))
  unless states[6]? == some (Json.mkObj [("kind", Json.mkObj [("cell", uintName)]),
      ("name", .str "totalSupply")]) && reads.size == 15 &&
      reads.back? == some (Json.mkObj [("name", .str "oldSupply"), ("type", uintName)]) do
    throw "wrong mint supply slot or read declaration"
  let ops ← (← raw.getObjVal? "operations").getArr?
  unless ops.size == 60 do throw "wrong mint Impact operation count"
  return Json.mkObj [("operations", .arr (ops.extract 54 60))]

def checkImpact (bytes : ArtifactBytes.Bytes) : _root_.Bool :=
  match (ArtifactBytes.parse bytes).bind projectImpact with
  | .ok plan => ImpactScheduleComparison.«matches» 4 plan expectedPlan
  | .error _ => Bool.false

theorem check_impact_sound {bytes : ArtifactBytes.Bytes}
    (checked : checkImpact bytes = Bool.true) :
    ∃ plan, (ArtifactBytes.parse bytes).bind projectImpact = .ok plan ∧
      ImpactScheduleComparison.«matches» 4 plan expectedPlan = Bool.true := by
  unfold checkImpact at checked
  split at checked
  · exact ⟨_, by assumption, checked⟩
  · contradiction

/-- Execute the decoded schedule's operands. A failed narrowing cast rejects
the plan before a successor is constructed. -/
theorem evaluate_supply (plan : Json)
    (matched : ImpactScheduleComparison.«matches» 4 plan expectedPlan = Bool.true)
    (ctx : EvalContext) (env : EvalEnv) (modulus : ctx.modulus = Field.modulus)
    (old value : Nat) (supply : env.lookup "oldSupply" = some (.uint uint128Max old))
    (amount : env.lookup "value" = some (.uint uint128Max value))
    (ho : old ≤ uint128Max) (hv : value ≤ uint128Max) :
    ImpactPlanAgreement.evaluatePlan 4 ctx env plan =
      if old + value ≤ uint128Max then some (supplyOps (scalar old) (scalar (old + value)))
      else none := by
  rw [(ImpactScheduleComparison.evaluations_eq_of_matches matched 4 ctx env (fun _ => none)).1]
  unfold ImpactPlanAgreement.evaluatePlan
  rw [decoded]
  change (schedule.mapM (evaluateScheduledOperation 4 ctx env)).map List.flatten = _
  have observed : evaluateAligned 4 ctx env "bytes:16" oldOperand = some (sized 16 (scalar old)) :=
    fieldCast ctx env modulus old ho _ (readUInt 2 ctx env modulus _ _ supply ho)
  have narrowed := sumOperand ctx env modulus old value supply amount ho hv
  simp only [schedule, List.mapM_cons, List.mapM_nil, evaluateScheduledOperation,
    evaluateActivityGuard, Option.getD_none, ite_true, evaluateOperation, observed,
    slotField ctx env modulus]
  by_cases fits : old + value ≤ uint128Max
  · rw [ite_eq_left fits] at narrowed ⊢
    have payload : evaluateAligned 4 ctx env "bytes:16" newOperand =
        some (sized 16 (scalar (old + value))) := fieldCast ctx env modulus _ fits _ narrowed
    rw [payload]
    rfl
  · rw [ite_eq_right fits] at narrowed ⊢
    have payload : evaluateAligned 4 ctx env "bytes:16" newOperand = none := by
      have shape : ImpactExpressionNode.decode newOperand =
          .ok (.cast (NativeExpression.typeName .native) (castJson (.uint uint128Max) addition)) := by
        with_unfolding_all rfl
      unfold evaluateAligned
      rw [evaluate_decoded 3 ctx env shape]
      simp [evaluateNode, narrowed]
    rw [payload]
    rfl

def successor (slots : List Slot) (stack : List NativeState.Node) (reads : List Cell)
    (old next : Scalar) : Machine :=
  ⟨.vector (slots.set 6 (.cell (sized 16 next))) :: stack, reads ++ [sized 16 old]⟩

/-- The equality check consumes the actual aligned slot, then insert replaces
only slot 6. The rest of the stack and the previous read tape are arbitrary. -/
theorem supply_execution (slots : List Slot) (stack : List NativeState.Node) (reads : List Cell)
    (old next : Scalar) (found : slots[6]? = some (.cell (sized 16 old))) :
    NativeState.run (supplyOps old next) ⟨.vector slots :: stack, reads⟩ =
      some (successor slots stack reads old next) := by
  unfold supplyOps
  rw [run_dup, run_index_vector _ _ _ _ _ _ _ found]
  change NativeState.run (.popeq _ :: _) ⟨.cell (sized 16 old) :: .vector slots :: stack, reads⟩ = _
  rw [run_popeq, ite_eq_left rfl, run_push, run_push,
    run_insert_vector_cell _ _ _ _ _ _ _ found (by decide)]
  rfl

theorem stale_read_rejected (slots : List Slot) (stack : List NativeState.Node) (reads : List Cell)
    (actual old next : Scalar) (found : slots[6]? = some (.cell (sized 16 actual)))
    (changed : actual ≠ old) :
    NativeState.run (supplyOps old next) ⟨.vector slots :: stack, reads⟩ = none := by
  unfold supplyOps
  rw [run_dup, run_index_vector _ _ _ _ _ _ _ found]
  change NativeState.run (.popeq _ :: _)
    ⟨.cell (sized 16 actual) :: .vector slots :: stack, reads⟩ = _
  rw [run_popeq, ite_eq_right]
  exact fun h => changed (congrArg Cell.value h)

/-- A satisfying assignment for the supply projection fixes the exact
Impact operations, their public groups, the source suffix result and the VM
successor. Both machines start after their respective mint prefixes. -/
theorem checked_supply_trace {bytes : ArtifactBytes.Bytes} (checked : checkImpact bytes = Bool.true)
    {hash : Hash} {old value : Scalar} {w : Assignment} {publicGroups : List (List Scalar)}
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (modulus : ctx.modulus = Field.modulus)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max old.val))
    (amount : env.lookup "value" = some (.uint uint128Max value.val))
    (bound : w "%input_value" = value)
    (sat : CircuitSatisfies hash supplyProgram ⟨[old], []⟩ w publicGroups)
    (slots : List Slot) (stack : List NativeState.Node) (reads : List Cell)
    (found : slots[6]? = some (.cell (sized 16 old))) :
    let afterRead := ("oldSupply", Value.uint uint128Max old.val) :: env
    let total := old.val + value.val
    ∃ plan ops, (ArtifactBytes.parse bytes).bind projectImpact = .ok plan ∧
      ImpactPlanAgreement.evaluatePlan 4 ctx afterRead plan = some ops ∧
      ops = supplyOps old (scalar total) ∧ publicGroups = NativeState.groups ops ∧
      runEffectsWithEnv ctx mintSupplySuffix env state =
        .ok (afterRead, supplyUpdatedState state total) ∧
      NativeState.Trace ops ⟨.vector slots :: stack, reads⟩
        (successor slots stack reads old (scalar total)) := by
  obtain ⟨plan, parsed, matched⟩ := check_impact_sound checked
  obtain ⟨tape, _, ho, hv, _, fits, transcript⟩ := supply_sound sat
  have input : w "%input_oldSupply" = old := (List.cons.inj tape).1.symm
  rw [input] at ho
  rw [bound] at hv
  rw [bound, input] at fits transcript
  refine ⟨plan, _, parsed, ?_, rfl, transcript, ?_, ?_⟩
  · let afterRead := ("oldSupply", Value.uint uint128Max old.val) :: env
    have observed : afterRead.lookup "oldSupply" = some (.uint uint128Max old.val) := rfl
    have kept : afterRead.lookup "value" = some (.uint uint128Max value.val) := amount
    have same : scalar old.val = old := Fin.ext (scalar_no_wrap _ old.isLt)
    rw [evaluate_supply plan matched ctx afterRead modulus _ _ observed kept ho hv,
      ite_eq_left fits, same]
  · exact mint_supply_suffix_representable ctx env state _ _ modulus supplyCell amount
      ho hv fits
  · exact (trace_iff_run _ _ _).mpr (supply_execution _ _ _ _ _ found)

/-- Exercise the byte parser and the production decoder before checking
rejection. The changed operation must remain syntactically valid. -/
private def rejectChange (raw : Json) (position : Nat) (replacement : Json) : IO Unit := do
  let fields ← IO.ofExcept raw.getObj?
  let ops ← IO.ofExcept (raw.getObjVal? "operations" >>= Json.getArr?)
  let altered := Json.obj (fields.insert "operations" (.arr (ops.setIfInBounds position replacement)))
  let bytes := altered.compress.toUTF8.data.toList
  let plan ← IO.ofExcept ((ArtifactBytes.parse bytes).bind projectImpact)
  discard <| IO.ofExcept (decodePlanOperations plan)
  let decoded ← IO.ofExcept (NativeRelationJson.arrayField plan "operations")
  let expected ← IO.ofExcept (NativeRelationJson.arrayField expectedPlan "operations")
  let single := fun op => Json.mkObj [("operations", .arr #[op])]
  let differences := (decoded.toList.zip expected.toList).zipIdx 54 |>.filterMap fun ((a, b), i) =>
    if ImpactScheduleComparison.«matches» 4 (single a) (single b) then none else some i
  unless decoded.size == expected.size && differences == [position] do
    throw (IO.userError s!"expected only changed mint supply operation {position}")
  if checkImpact bytes then
    throw (IO.userError s!"mint Impact check accepted altered operation {position}")

/-- Verify the mint supply projection and reject a neighboring slot and
a changed amount reference in the checked addition. -/
def run (impactPath : System.FilePath) : IO Unit := do
  let bytes := (← IO.FS.readBinFile impactPath).data.toList
  unless checkImpact bytes do
    throw (IO.userError "mint Impact supply projection mismatch")
  let raw := ArtifactBytes.tree bytes
  IO.ofExcept (NativeRelationJson.refuseLayouts
    (fun plan => checkImpact plan.compress.toUTF8.data.toList) raw)
  rejectChange raw 55 (indexJson 7)
  let changed := Json.obj ((← IO.ofExcept addition.getObj?).insert "right" (refJson "oldSupply"))
  rejectChange raw 58 (pushJson Bool.true "bytes:16"
    (castJson .native (castJson (.uint uint128Max) changed)))

end OpenZeppelinPort.ConfidentialTokenMintNativeImpact
