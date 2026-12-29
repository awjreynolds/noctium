import proofs.StoredOperands
import proofs.ConfidentialTokenBurnFromNativeSupply
import Noctium.Verification.ImpactScheduleComparison

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.NativeSupply

open Noctium Verification NativeRelation NativeState ConfidentialTokenMintSupply
open Lean ImpactWireDecoder ImpactScheduledAgreement ImpactOperationAgreement
open ImpactExpressionEvaluation ImpactScalarPrimitives

private def refJson (name : String) : Json :=
  Json.mkObj [("name", .str name), ("tag", .str "reference")]

private def castJson (child : Json) : Json :=
  Json.mkObj [("tag", .str "cast"), ("type", .str "Native"), ("value", child)]

private def indexSix : Json :=
  Json.mkObj [("tag", .str "constant"), ("value", .str "6")]

private def difference : Json :=
  Json.mkObj [("tag", .str "usub"), ("maximum", .str (toString uint128Max)),
    ("left", refJson "currentSupply"), ("right", refJson "value")]

private def pushJson (alignment : String) (expr : Json) (storage : _root_.Bool) : Json :=
  Json.mkObj [("alignment", .str alignment), ("expression", expr),
    ("op", .str "push"), ("storage", .bool storage)]

def referencePlan : Json :=
  Json.mkObj [("operations", .arr #[
    Json.mkObj [("op", .str "dup")],
    Json.mkObj [("op", .str "index"), ("pushPath", .bool Bool.false), ("slot", toJson (6 : Nat))],
    Json.mkObj [("alignment", .str "bytes:16"), ("expression", castJson (refJson "currentSupply")),
      ("op", .str "popeq")],
    pushJson "bytes:1" indexSix Bool.false,
    pushJson "bytes:16" (castJson difference) Bool.true,
    Json.mkObj [("n", toJson (1 : Nat)), ("op", .str "insert")]])]

private def schedule : List ScheduledOperation :=
  [⟨none, .dup⟩, ⟨none, .index 6 Bool.false none⟩,
   ⟨none, .popeq "bytes:16" (castJson (refJson "currentSupply"))⟩,
   ⟨none, .push Bool.false "bytes:1" indexSix⟩,
   ⟨none, .push Bool.true "bytes:16" (castJson difference)⟩,
   ⟨none, .insert 1⟩]

private theorem decoded : decodePlanOperations referencePlan = .ok schedule := by
  with_unfolding_all rfl

variable {ctx : EvalContext} {env : EvalEnv}

private theorem valid (modulus : ctx.modulus = Field.modulus) {n : Nat}
    (bound : n ≤ uint128Max) : ImpactScalarPrimitives.canonical ctx.modulus (.uint uint128Max n) = Bool.true := by
  have fits := Nat.lt_of_le_of_lt bound (by decide : uint128Max < Field.modulus)
  have maxOk : uint128Max ≤ ScalarPolicy.maxUint := by decide
  simp [ImpactScalarPrimitives.canonical, modulus, maxOk, bound, fits]

private theorem reference_eval (modulus : ctx.modulus = Field.modulus)
    {name : String} {n : Nat} (bound : n ≤ uint128Max)
    (found : env.lookup name = some (.uint uint128Max n)) (fuel : Nat) :
    evaluate (fuel + 1) ctx env (refJson name) = some (.uint uint128Max n) := by
  have shape : ImpactExpressionNode.decode (refJson name) =
      .ok (.reference name) := by with_unfolding_all rfl
  rw [evaluate_decoded fuel ctx env shape]
  simp [evaluateNode, evaluateReference, found, valid modulus bound]

private theorem field_eval (modulus : ctx.modulus = Field.modulus)
    {raw : Json} {n : Nat} (bound : n ≤ uint128Max)
    (child : evaluate 2 ctx env raw = some (.uint uint128Max n)) :
    evaluateAligned 3 ctx env "bytes:16" (castJson raw) = some (sized 16 (scalar n)) := by
  have shape : ImpactExpressionNode.decode (castJson raw) =
      .ok (.cast "Native" raw) := by with_unfolding_all rfl
  have fits : n < ctx.modulus := by
    rw [modulus]
    exact Nat.lt_of_le_of_lt bound (by decide)
  have casted : evaluate 3 ctx env (castJson raw) = some (.native n) := by
    rw [evaluate_decoded 2 ctx env shape]
    have parsed : ImpactScalarType.parseScalarTypeName "Native" = some .native := by rfl
    simp [evaluateNode, child, parsed, ImpactScalarPrimitives.cast, valid modulus bound,
      scalarNumber?, nativeLiteral, fits]
    rfl
  have small : (scalar n).val = n := scalar_no_wrap n (modulus ▸ fits)
  refine StoredOperands.sized_operand 16 (small.symm ▸ casted) ⟨by decide, by decide, ?_⟩
  change (scalar n).val < 256 ^ 16
  rw [small]
  unfold uint128Max at bound
  omega

private theorem difference_eval (modulus : ctx.modulus = Field.modulus)
    {supply cost : Nat} (bound : supply ≤ uint128Max) (enough : cost ≤ supply)
    (old : env.lookup "currentSupply" = some (.uint uint128Max supply))
    (amount : env.lookup "value" = some (.uint uint128Max cost)) :
    evaluate 2 ctx env difference = some (.uint uint128Max (supply - cost)) := by
  have shape : ImpactExpressionNode.decode difference =
      .ok (.unsigned .sub (toString uint128Max) (refJson "currentSupply") (refJson "value")) := by
    with_unfolding_all rfl
  have fits := Nat.le_trans enough bound
  have left := reference_eval modulus bound old 0
  have right := reference_eval modulus fits amount 0
  have positive : 0 < ctx.modulus := by rw [modulus]; decide
  have maxOk : uint128Max ≤ ScalarPolicy.maxUint := by decide
  have remaining := Nat.le_trans (Nat.sub_le supply cost) bound
  have small : supply - cost < ctx.modulus := by
    rw [modulus]
    exact Nat.lt_of_le_of_lt remaining (by decide)
  rw [evaluate_decoded 1 ctx env shape]
  simp only [evaluateNode, ImpactDecimal.parseCanonical_toString]
  simp [left, right, unsignedBinary,
    positive, valid modulus bound, valid modulus fits, maxOk, Nat.not_lt.mpr enough,
    show supply ≤ uint128Max + cost by omega, small, guard]

private theorem slot_eval (modulus : ctx.modulus = Field.modulus) (env : EvalEnv) :
    evaluateAligned 3 ctx env "bytes:1" indexSix = some (slotKey 6) :=
  StoredOperands.slot_operand 6 (by decide) modulus (by with_unfolding_all rfl)

theorem evaluate_suffix (raw : Json)
    (matched : ImpactScheduleComparison.«matches» 5 raw referencePlan = Bool.true)
    (modulus : ctx.modulus = Field.modulus)
    {supply cost : Nat} (bound : supply ≤ uint128Max) (enough : cost ≤ supply)
    (old : env.lookup "currentSupply" = some (.uint uint128Max supply))
    (amount : env.lookup "value" = some (.uint uint128Max cost)) :
    ImpactPlanAgreement.evaluatePlan 3 ctx env raw =
      some (operations (scalar supply) (scalar (supply - cost))) := by
  have before := field_eval modulus bound (reference_eval modulus bound old 1)
  have after := field_eval modulus (Nat.le_trans (Nat.sub_le supply cost) bound)
    (difference_eval modulus bound enough old amount)
  rw [(ImpactScheduleComparison.evaluations_eq_of_matches matched 3 ctx env (fun _ => none)).1]
  unfold ImpactPlanAgreement.evaluatePlan
  rw [decoded]
  change (schedule.mapM (evaluateScheduledOperation 3 ctx env)).map List.flatten = _
  simp only [schedule, List.mapM_cons, List.mapM_nil, evaluateScheduledOperation,
    evaluateActivityGuard, Option.getD_none, ite_true, evaluateOperation,
    before, after, slot_eval modulus]
  rfl

/-- The checked Impact JSON evaluates to the same operation groups as
the projected ZKIR witness and updates the encoded supply for the getter. -/
theorem source_to_decoded_write (raw : Json)
    (matched : ImpactScheduleComparison.«matches» 5 raw referencePlan = Bool.true)
    {state next : LedgerState} {sourceEnv out : EvalEnv} {items : List Slot}
    {supply cost : Nat} (hash : Hash) (reads : List Cell)
    (modulus : ctx.modulus = Field.modulus)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (bound : supply ≤ uint128Max)
    (encoded : ConfidentialTokenApprove.EncodesSupply state items)
    (amount : sourceEnv.lookup "value" = some (.uint uint128Max cost))
    (source : burnFromEntry.run ctx sourceEnv state = .ok (out, next))
    (old : env.lookup "currentSupply" = some (.uint uint128Max supply))
    (operand : env.lookup "value" = some (.uint uint128Max cost)) :
    let updated := items.set 6 (.cell (sized 16 (scalar (supply - cost))))
    ∃ ops, ImpactPlanAgreement.evaluatePlan 3 ctx env raw = some ops ∧
      CircuitSatisfies hash fragment ⟨[scalar supply], [scalar cost]⟩
        (assignment supply cost) (groups ops) ∧
      NativeState.run ops ⟨[.vector items], reads⟩ =
        some ⟨[.vector updated], reads ++ [sized 16 (scalar supply)]⟩ ∧
      ConfidentialTokenApprove.EncodesSupply next updated ∧
      NativeState.run (GenericStateVM.readCellOps 6 (sized 16 (scalar (supply - cost))))
        ⟨[.vector updated], []⟩ = some
          ⟨[.vector updated], [sized 16 (scalar (supply - cost))]⟩ := by
  obtain ⟨enough, sat, executed, written, getter⟩ :=
    source_complete hash reads modulus supplyCell bound encoded amount source
  exact ⟨_, evaluate_suffix raw matched modulus bound enough old operand, sat, executed,
    written, getter⟩

#eval show IO Unit from do
  let some directory ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR"
    | throw (IO.userError "provide fresh token artifacts via the transfer replay")
  let file := directory ++ "/OpenZeppelinPort.ConfidentialToken.burnFrom.impact.json"
  let plan ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let ops ← IO.ofExcept (plan.getObjVal? "operations" >>= Json.getArr?)
  unless ops.size == 93 do throw (IO.userError "unexpected burnFrom operation count")
  let suffix := ops.extract 87 93
  let agrees := fun rows => ImpactScheduleComparison.«matches» 5
    (Json.mkObj [("operations", .arr rows)]) referencePlan
  unless agrees suffix do throw (IO.userError "decoded burnFrom supply schedule differs")
  let reread := pushJson "bytes:16" (castJson (refJson "currentSupply")) Bool.true
  if agrees (suffix.set! 4 reread) then
    throw (IO.userError "accepted unchanged supply in place of subtraction")
  if agrees (suffix.set! 4 (pushJson "bytes:16" (castJson difference) Bool.false)) then
    throw (IO.userError "accepted non-storage supply push")

end OpenZeppelinPort.ConfidentialTokenBurnFrom.NativeSupply
