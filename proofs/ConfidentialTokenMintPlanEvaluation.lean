import proofs.ConfidentialTokenMintMachineTrace
import proofs.ConfidentialTokenMintTranscript

namespace OpenZeppelinPort.ConfidentialTokenMintPlanEvaluation

open Noctium Noctium.Verification NativeRelation
open NativeState (field boolean sized slotKey)
open ConfidentialTokenMintSupply ConfidentialTokenMintNativeMeaning
open ConfidentialTokenMintImpactPlan ConfidentialTokenMintImpactExecution
open ConfidentialTokenMintNativeReads (environment recipient Bounds)
open ConfidentialTokenMintNativeGuards (GuardFacts)
open ConfidentialTokenMintTranscript (results)

def memos (a : Assignment) := decide (a "%input_memoListPresent" = one)
def epochs (a : Assignment) := decide (a "%input_epochPresent" = one)

/-- One list per scheduled operation. A missing memo list activates one reset.
A missing epoch activates all four initialization operations. -/
def scheduledOps (a : Assignment) : List (List Concrete) :=
  [[.scalar (.push (field (a "%input_recipientPk_x")) Bool.false)],
   [.scalar (.popeq (field (a "%input_recipientPk_x")))],
   [.scalar (.push (field (a "%input_recipientPk_y")) Bool.false)],
   [.scalar (.popeq (field (a "%input_recipientPk_y")))],
   [.scalar (.push (field (a "%input_previousC1X")) Bool.false)],
   [.scalar (.popeq (field (a "%input_previousC1X")))],
   [.scalar (.push (field (a "%input_previousC1Y")) Bool.false)],
   [.scalar (.popeq (field (a "%input_previousC1Y")))],
   [.scalar (.push (field (a "%input_previousC2X")) Bool.false)],
   [.scalar (.popeq (field (a "%input_previousC2X")))],
   [.scalar (.push (field (a "%input_previousC2Y")) Bool.false)],
   [.scalar (.popeq (field (a "%input_previousC2Y")))],
   [.scalar (.push (field (a "%input_epoch")) Bool.false)],
   [.scalar (.popeq (field (a "%input_epoch")))],
   [.scalar .dup],
   [.scalar (.index 5 Bool.false)],
   [.scalar (.popeq (boolean Bool.true))],
   [.scalar .dup],
   [.indexPath 0 Bool.false []],
   [.pushBytes Bool.false (recipient a)],
   [.scalar .member],
   [.scalar (.popeq (boolean Bool.true))],
   [.scalar .dup],
   [.indexPath 0 Bool.false [recipient a]],
   [.popeqFields .jubjubKey [a "%input_recipientPk_x", a "%input_recipientPk_y"]],
   [.scalar .dup],
   [.indexPath 2 Bool.false [recipient a]],
   [.popeqFields .pending [a "%input_previousC1X", a "%input_previousC1Y",
      a "%input_previousC2X", a "%input_previousC2Y"]],
   [.scalar .dup],
   [.indexPath 3 Bool.false []],
   [.pushBytes Bool.false (recipient a)],
   [.scalar .member],
   [.scalar (.popeq (boolean (memos a)))],
   if memos a then [] else [.listReset 3 [recipient a]],
   [.scalar .dup],
   [.indexPath 4 Bool.false []],
   [.pushBytes Bool.false (recipient a)],
   [.scalar .member],
   [.scalar (.popeq (boolean (epochs a)))],
   if epochs a then [] else [.indexPath 4 Bool.true []],
   if epochs a then [] else [.pushBytes Bool.false (recipient a)],
   if epochs a then [] else [.pushU64 Bool.true 0],
   if epochs a then [] else [.scalar (.insert 2)],
   [.indexPath 4 Bool.true [recipient a]],
   [.addImmediate 1],
   [.scalar (.insert 2)],
   [.scalar .dup],
   [.indexPath 4 Bool.false [recipient a]],
   [.popeqU64 (a "%input_epoch").val],
   [.listPushFront 3 [recipient a] .memo [a "%v114", a "%v115", a "%v116"]],
   [.indexPath 2 Bool.true []],
   [.pushBytes Bool.false (recipient a)],
   [.pushFields Bool.true .pending [a "%v110", a "%v111", a "%v112", a "%v113"]],
   [.scalar (.insert 2)],
   [.scalar .dup],
   [.scalar (.index 6 Bool.false)],
   [.scalar (.popeq (sized 16 (a "%input_oldSupply")))],
   [.scalar (.push (slotKey 6) Bool.false)],
   [.scalar (.push (sized 16 (a "%v137")) Bool.true)],
   [.scalar (.insert 1)]]

def actualOps (a : Assignment) := (scheduledOps a).flatten

variable {ctx : EvalContext} {hash : Hash} {p : ConfidentialTokenMintRelation.MintProgram}
    {w : Witness} {args : List Scalar} {streams : InputStreams} {groups : List (List Scalar)}
    {zkir impact : ArtifactBytes.Bytes} {plan : Plan}

def trace (a : Assignment) : ConfidentialTokenMintMachineLaws.Trace :=
  ⟨recipient a, a "%input_recipientPk_x", a "%input_recipientPk_y",
   a "%input_previousC1X", a "%input_previousC1Y", a "%input_previousC2X", a "%input_previousC2Y",
   (a "%input_epoch").val, memos a, epochs a,
   a "%v114", a "%v115", a "%v116", a "%v110", a "%v111", a "%v112", a "%v113",
   a "%input_oldSupply", a "%v137"⟩

private theorem scalar_id (x : Scalar) : scalar x.val = x :=
  Fin.ext (scalar_no_wrap _ x.isLt)

set_option maxRecDepth 4096 in
theorem actualOps_trace (a : Assignment) : actualOps a = (trace a).ops := by
  simp only [actualOps, scheduledOps, ConfidentialTokenMintMachineLaws.Trace.ops,
    ConfidentialTokenMintMachineLaws.Trace.echoes,
    ConfidentialTokenMintMachineLaws.Trace.prepareMemos,
    ConfidentialTokenMintMachineLaws.Trace.prepareEpochs, trace, scalar_id]
  by_cases hm : memos a = Bool.true <;> by_cases he : epochs a = Bool.true <;>
    simp only [hm, he, ↓reduceIte] <;> rfl

variable {env : EvalEnv} {a : Assignment}

private theorem native_ref (modulus : ctx.modulus = Field.modulus) (x : Scalar)
    {name : String} (found : env.lookup name = some (.native x.val)) :
    evaluate ctx env (.ref name) = some (.native x.val) := by
  simp [evaluate, found, validated, valid, ImpactScalarPrimitives.canonical, modulus, x.isLt]

private theorem counter_ref (modulus : ctx.modulus = Field.modulus) (x : Nat)
    {name : String} (found : env.lookup name = some (.uint (2 ^ 64 - 1) x))
    (width : x ≤ 2 ^ 64 - 1) :
    evaluate ctx env (.ref name) = some (.uint (2 ^ 64 - 1) x) := by
  simp [evaluate, found, validated, valid, validUInt ctx modulus _ _ (by decide) width]

private theorem point_ref (modulus : ctx.modulus = Field.modulus) (x y : Scalar)
    (found : env.lookup "recipientPk" = some (.jubjubPoint x.val y.val))
    (ok : ValidPoint ctx (x.val,y.val)) :
    evaluate ctx env inputX = some (.native x.val) ∧
    evaluate ctx env inputY = some (.native y.val) := by
  simp [inputX, inputY, evaluate, found, validated, valid, modulus, ok.2.2, x.isLt, y.isLt]
  exact ⟨rfl, rfl⟩

private theorem bytes_ref {bs : List Nat}
    (found : env.lookup "recipient" = some (.bytes 32 bs)) (ok : ValidDigest bs) :
    evaluate ctx env (.ref "recipient") = some (.bytes 32 bs) := by
  have all : bs.all (· < 256) = Bool.true :=
    List.all_eq_true.mpr fun x hx => decide_eq_true (ok.2 x hx)
  simp [evaluate, found, validated, valid, ok.1, all]

private theorem epoch_field (modulus : ctx.modulus = Field.modulus) (x : Scalar)
    (epoch : evaluate ctx env (.ref "epoch") = some (.uint (2 ^ 64 - 1) x.val))
    (width : x.val ≤ 2 ^ 64 - 1) :
    evaluate ctx env (.cast .native (.ref "epoch")) = some (.native x.val) := by
  rw [evaluate, epoch]
  have ok := validUInt ctx modulus _ _ (by decide) width
  have small : x.val < ctx.modulus := modulus.symm ▸ x.isLt
  simp [ImpactScalarPrimitives.cast, ok, ImpactScalarPrimitives.scalarNumber?,
    ImpactScalarPrimitives.nativeLiteral, small, guard]

private theorem missing_eval {name : String} {size : Nat} {present : _root_.Bool}
    (different : (name == guardName size) = Bool.false)
    (found : env.lookup name = some (.bool present)) :
    evaluate ctx env («absent» name size) = some (.bool (!present)) := by
  cases present <;>
    simp [«absent», evaluate, validated, valid, List.lookup, different, found] <;> rfl

private theorem guarded_eval {guardTerm : Term} {size : Nat} {bs : List Nat}
    (different : ("recipient" == guardName size) = Bool.false)
    (active : evaluate ctx env guardTerm = some (.bool Bool.true))
    (found : env.lookup "recipient" = some (.bytes 32 bs)) (ok : ValidDigest bs) :
    evaluate ctx env (guardedRecipient guardTerm size) = some (.bytes 32 bs) := by
  have all : bs.all (· < 256) = Bool.true :=
    List.all_eq_true.mpr fun x hx => decide_eq_true (ok.2 x hx)
  simp [guardedRecipient, evaluate, active, validated, valid, List.lookup, different, found,
    ok.1, all] <;> rfl


private theorem conditional {guardTerm : Term} {present : _root_.Bool} {op : Operation}
    {item : Concrete}
    (guarded : evaluate ctx env guardTerm = some (.bool (!present)))
    (enabled : evaluate ctx env guardTerm = some (.bool Bool.true) →
      instantiate ctx env op = some item) :
    evaluateScheduled ctx env ⟨some guardTerm, op⟩ = some (if present then [] else [item]) := by
  cases present
  · have active := enabled guarded
    simp [evaluateScheduled, guarded, active]
  · simp [evaluateScheduled, guarded]

private theorem reset_memo {bs : List Nat} {present : _root_.Bool}
    (found : env.lookup "recipient" = some (.bytes 32 bs)) (ok : ValidDigest bs)
    (flag : env.lookup "memoListPresent" = some (.bool present)) :
    evaluateScheduled ctx env ⟨some memoMissing, .listReset 3 [guardedRecipient memoMissing 41]⟩ =
      some (if present then [] else [.listReset 3 [bs]]) := by
  refine conditional (missing_eval (size := 16) (by decide) flag) (fun active => ?_)
  have chosen := guarded_eval (size := 41) (by decide) active found ok
  simp [instantiate, key, chosen]

private theorem reset_epoch (modulus : ctx.modulus = Field.modulus)
    {bs : List Nat} {present : _root_.Bool}
    (found : env.lookup "recipient" = some (.bytes 32 bs)) (ok : ValidDigest bs)
    (flag : env.lookup "epochPresent" = some (.bool present)) :
    evaluateScheduled ctx env ⟨some epochMissing, .indexPath 4 Bool.true []⟩ =
      some (if present then [] else [.indexPath 4 Bool.true []]) ∧
    evaluateScheduled ctx env ⟨some epochMissing,
        .push Bool.false .bytes32 (guardedRecipient epochMissing 38)⟩ =
      some (if present then [] else [.pushBytes Bool.false bs]) ∧
    evaluateScheduled ctx env ⟨some epochMissing, .push Bool.true .u64 (.uint (2 ^ 64 - 1) 0)⟩ =
      some (if present then [] else [.pushU64 Bool.true 0]) ∧
    evaluateScheduled ctx env ⟨some epochMissing, .insert 2⟩ =
      some (if present then [] else [.scalar (.insert 2)]) := by
  have guardValue : evaluate ctx env epochMissing = some (.bool (!present)) :=
    missing_eval (size := 13) (by decide) flag
  refine ⟨conditional guardValue (fun _ => rfl), conditional guardValue ?_,
    conditional guardValue ?_, conditional guardValue (fun _ => rfl)⟩
  · intro active
    rw [instantiate, guarded_eval (size := 38) (by decide) active found ok]
    rfl
  · intro _
    rw [instantiate, evaluate, modulus]
    rfl


private structure Terms (ctx : EvalContext) (env : EvalEnv) (a : Assignment) : Prop where
  keyX : evaluate ctx env inputX = some (.native (a "%input_recipientPk_x").val)
  keyY : evaluate ctx env inputY = some (.native (a "%input_recipientPk_y").val)
  prior0 : evaluate ctx env (.ref "previousC1X") = some (.native (a "%input_previousC1X").val)
  prior1 : evaluate ctx env (.ref "previousC1Y") = some (.native (a "%input_previousC1Y").val)
  prior2 : evaluate ctx env (.ref "previousC2X") = some (.native (a "%input_previousC2X").val)
  prior3 : evaluate ctx env (.ref "previousC2Y") = some (.native (a "%input_previousC2Y").val)
  ledger0 : evaluate ctx env (.ref "recipientKey_x") = some (.native (a "%input_recipientPk_x").val)
  ledger1 : evaluate ctx env (.ref "recipientKey_y") = some (.native (a "%input_recipientPk_y").val)
  ledger2 : evaluate ctx env (.ref "previousPending_c1x") = some (.native (a "%input_previousC1X").val)
  ledger3 : evaluate ctx env (.ref "previousPending_c1y") = some (.native (a "%input_previousC1Y").val)
  ledger4 : evaluate ctx env (.ref "previousPending_c2x") = some (.native (a "%input_previousC2X").val)
  ledger5 : evaluate ctx env (.ref "previousPending_c2y") = some (.native (a "%input_previousC2Y").val)
  out0 : evaluate ctx env (.ref "result.nextC1X") = some (.native (a "%v110").val)
  out1 : evaluate ctx env (.ref "result.nextC1Y") = some (.native (a "%v111").val)
  out2 : evaluate ctx env (.ref "result.nextC2X") = some (.native (a "%v112").val)
  out3 : evaluate ctx env (.ref "result.nextC2Y") = some (.native (a "%v113").val)
  out4 : evaluate ctx env (.ref "result.memoX") = some (.native (a "%v114").val)
  out5 : evaluate ctx env (.ref "result.memoY") = some (.native (a "%v115").val)
  out6 : evaluate ctx env (.ref "result.memoAmount") = some (.native (a "%v116").val)
  counterValue : evaluate ctx env (.ref "epoch") = some (.uint (2 ^ 64 - 1) (a "%input_epoch").val)
  counterField : evaluate ctx env (.cast .native (.ref "epoch")) =
    some (.native (a "%input_epoch").val)
  actual : evaluate ctx env (.ref "actualEpoch") = some (.uint (2 ^ 64 - 1) (a "%input_epoch").val)
  init : evaluate ctx env (.ref "isInitialized") = some (.bool Bool.true)
  initField : evaluate ctx env (.cast .native (.ref "isInitialized")) = some (.native 1)
  reg : evaluate ctx env (.ref "registered") = some (.bool Bool.true)
  addr : evaluate ctx env (.ref "recipient") = some (.bytes 32 (recipient a))
  memoFlag : evaluate ctx env (.ref "memoListPresent") = some (.bool (memos a))
  epochFlag : evaluate ctx env (.ref "epochPresent") = some (.bool (epochs a))
  old : evaluate ctx env (.cast .native (.ref "oldSupply")) =
    some (.native (a "%input_oldSupply").val)
  six : evaluate ctx env (.field 6) = some (.native 6)
  total : evaluate ctx env (.cast .native (.cast (.uint uint128Max) addition)) =
    some (.native (a "%v137").val)

set_option maxHeartbeats 1600000 in
private theorem term_values (modulus : ctx.modulus = Field.modulus)
    (bounds : Bounds ctx w.native) (facts : GuardFacts w)
    (bytes : ValidDigest (recipient w.native))
    (sum : (w.native "%v137").val =
      (w.native "%input_oldSupply").val + (w.native "%input_value").val)
    (fits : (w.native "%input_oldSupply").val + (w.native "%input_value").val ≤ uint128Max) :
    Terms ctx (environment w.native (results w)) w.native := by
  let source := environment w.native (results w)
  have counterValue := counter_ref (env := source) (name := "epoch") modulus _ rfl bounds.epoch
  have init : evaluate ctx source (.ref "isInitialized") = some (.bool Bool.true) := by
    change some (Value.bool (decide (w.native "%input_isInitialized" = one))) = _
    rw [facts.initialized]
    rfl
  obtain ⟨x, y⟩ := point_ref (env := source) modulus (w.native "%input_recipientPk_x")
    (w.native "%input_recipientPk_y") rfl bounds.point
  constructor
  · exact x
  · exact y
  · exact native_ref modulus (w.native "%input_previousC1X") rfl
  · exact native_ref modulus (w.native "%input_previousC1Y") rfl
  · exact native_ref modulus (w.native "%input_previousC2X") rfl
  · exact native_ref modulus (w.native "%input_previousC2Y") rfl
  · rw [← facts.keyX]
    exact native_ref modulus (w.native "%input_recipientKey_x") rfl
  · rw [← facts.keyY]
    exact native_ref modulus (w.native "%input_recipientKey_y") rfl
  · rw [← facts.previous1X]
    exact native_ref modulus (w.native "%input_previousPending_c1x") rfl
  · rw [← facts.previous1Y]
    exact native_ref modulus (w.native "%input_previousPending_c1y") rfl
  · rw [← facts.previous2X]
    exact native_ref modulus (w.native "%input_previousPending_c2x") rfl
  · rw [← facts.previous2Y]
    exact native_ref modulus (w.native "%input_previousPending_c2y") rfl
  · exact native_ref modulus (w.native "%v110") rfl
  · exact native_ref modulus (w.native "%v111") rfl
  · exact native_ref modulus (w.native "%v112") rfl
  · exact native_ref modulus (w.native "%v113") rfl
  · exact native_ref modulus (w.native "%v114") rfl
  · exact native_ref modulus (w.native "%v115") rfl
  · exact native_ref modulus (w.native "%v116") rfl
  · exact counterValue
  · exact epoch_field modulus _ counterValue bounds.epoch
  · rw [← facts.epoch]
    exact counter_ref modulus _ rfl bounds.actual
  · exact init
  · rw [evaluate, init]
    change ImpactScalarPrimitives.cast ctx.modulus .native (.bool Bool.true) = _
    rw [modulus]
    rfl
  · change some (Value.bool (decide (w.native "%input_registered" = one))) = _
    rw [facts.registered]
    rfl
  · exact bytes_ref rfl bytes
  · rfl
  · rfl
  · rw [evaluate, readUInt ctx _ modulus _ _ rfl bounds.supply]
    exact asNative ctx modulus _ bounds.supply
  · rw [evaluate, modulus]
    rfl
  · have afterSum := evaluate_addition ctx source modulus _ _ rfl rfl bounds.supply bounds.amount
    rw [ite_eq_left fits] at afterSum
    rw [evaluate, afterSum, sum]
    exact asNative ctx modulus _ fits


private theorem eq_native (modulus : ctx.modulus = Field.modulus) {x y : Term} {v : Scalar}
    (left : evaluate ctx env x = some (.native v.val))
    (right : evaluate ctx env y = some (.native v.val)) :
    evaluate ctx env (.eq x y) = some (.bool Bool.true) := by
  rw [evaluate, left, right]
  simp [ImpactScalarPrimitives.equal, ImpactScalarPrimitives.scalarType?,
    ImpactScalarPrimitives.canonical, modulus, v.isLt, guard]
  rfl

private theorem eq_counter (modulus : ctx.modulus = Field.modulus) {x y : Term} {n : Nat}
    (width : n ≤ 2 ^ 64 - 1)
    (left : evaluate ctx env x = some (.uint (2 ^ 64 - 1) n))
    (right : evaluate ctx env y = some (.uint (2 ^ 64 - 1) n)) :
    evaluate ctx env (.eq x y) = some (.bool Bool.true) := by
  rw [evaluate, left, right]
  simp [ImpactScalarPrimitives.equal, ImpactScalarPrimitives.scalarType?,
    validUInt ctx modulus _ _ (by decide) width, guard]
  rfl

private theorem eq_true {x : Term} (ok : evaluate ctx env x = some (.bool Bool.true)) :
    evaluate ctx env (.eq x (.bool Bool.true)) = some (.bool Bool.true) := by
  rw [evaluate, ok]
  rfl

private theorem pass (modulus : ctx.modulus = Field.modulus)
    (bounds : Bounds ctx a) (t : Terms ctx env a) : guardsPass ctx env expected = Bool.true := by
  apply List.all_eq_true.mpr
  intro term mem
  apply decide_eq_true
  change term ∈ [Term.eq (.ref "isInitialized") (.bool Bool.true),
    .eq (.ref "registered") (.bool Bool.true),
    .eq (.ref "recipientKey_x") inputX,
    .eq (.ref "recipientKey_y") inputY,
    .eq (.ref "previousPending_c1x") (.ref "previousC1X"),
    .eq (.ref "previousPending_c1y") (.ref "previousC1Y"),
    .eq (.ref "previousPending_c2x") (.ref "previousC2X"),
    .eq (.ref "previousPending_c2y") (.ref "previousC2Y"),
    .eq (.ref "actualEpoch") (.ref "epoch")] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact eq_true t.init
  · exact eq_true t.reg
  · exact eq_native modulus t.ledger0 t.keyX
  · exact eq_native modulus t.ledger1 t.keyY
  · exact eq_native modulus t.ledger2 t.prior0
  · exact eq_native modulus t.ledger3 t.prior1
  · exact eq_native modulus t.ledger4 t.prior2
  · exact eq_native modulus t.ledger5 t.prior3
  · exact eq_counter modulus bounds.epoch t.actual t.counterValue

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
private theorem operation_values (modulus : ctx.modulus = Field.modulus)
    (bytes : ValidDigest (recipient w.native))
    (t : Terms ctx (environment w.native (results w)) w.native)
    (oldBound : (w.native "%input_oldSupply").val ≤ uint128Max)
    (totalBound : (w.native "%v137").val ≤ uint128Max) :
    operations.mapM (evaluateScheduled ctx (environment w.native (results w))) =
      some (scheduledOps w.native) := by
  let source := environment w.native (results w)
  have initMemo := reset_memo (ctx := ctx) (env := source) (present := memos w.native) rfl bytes rfl
  obtain ⟨startEpoch, pushRecipient, pushZero, finishEpoch⟩ :=
    reset_epoch (env := source) (present := epochs w.native) modulus rfl bytes rfl
  dsimp only [source] at initMemo startEpoch pushRecipient pushZero finishEpoch
  have pendingEq : pendingNames = ["previousPending_c1x", "previousPending_c1y",
      "previousPending_c2x", "previousPending_c2y"] := by rfl
  have total := t.total
  unfold addition uint128Max at total
  have oldFits := supply_fits _ oldBound
  have totalFits := supply_fits _ totalBound
  have ready : (sized 1 (scalar 1)).Fits := by decide
  have slot : (sized 1 (scalar 6)).Fits := by decide
  simp only [operations, publicBindings, previous, pendingEq, keyNames, membership, loadRecord,
    supplySuffix, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    List.cons_append, List.nil_append, List.mapM_cons, List.mapM_nil, plain, unguarded,
    initMemo, startEpoch, pushRecipient, pushZero, finishEpoch, instantiate, key, fields,
    t.keyX, t.keyY, t.prior0, t.prior1, t.prior2, t.prior3,
    t.ledger0, t.ledger1, t.ledger2, t.ledger3, t.ledger4, t.ledger5,
    t.out0, t.out1, t.out2, t.out3, t.out4, t.out5, t.out6,
    t.counterField, t.actual, t.initField, t.reg, t.addr, t.memoFlag, t.epochFlag, t.old,
    t.six, total, aligned, oldFits, totalFits, ready, slot, ite_true, Option.bind_some,
    Option.map_some, bind_pure_comp]
  simp only [Bind.bind, Option.bind, Pure.pure, Functor.map, Option.map, scalar_id]
  rfl


/-- Every guard and operand is evaluated from the satisfying assignment.
The result preserves the inactive slots for the separate padding proof. -/
theorem evaluated
    (reads : ConfidentialTokenMintNativeReads.check zkir impact = Bool.true)
    (guards : ConfidentialTokenMintNativeGuards.check zkir = Bool.true)
    (decoded : ConfidentialTokenMintRelation.decode (ArtifactBytes.tree zkir) = .ok p)
    (planDecoded : decode (ArtifactBytes.tree impact) = .ok plan)
    (sat : Satisfies ctx hash p w args streams groups) :
    let env := environment w.native (results w)
    guardsPass ctx env plan = Bool.true ∧
      plan.operations.mapM (evaluateScheduled ctx env) = some (scheduledOps w.native) := by
  obtain ⟨_, _, actual, _, program, parsed, _, layout, covers⟩ :=
    ConfidentialTokenMintNativeReads.check_sound reads
  rw [decoded] at parsed
  cases Except.ok.inj parsed
  rw [planDecoded] at actual
  cases Except.ok.inj actual
  have guardRows := (ConfidentialTokenMintNativeGuards.check_sound guards decoded).2.2
  have facts := ConfidentialTokenMintNativeGuards.guard_facts guardRows sat
  have bounds := ConfidentialTokenMintNativeReads.bounded covers sat
  have bytes := ConfidentialTokenMintNativeReads.recipient_valid layout sat
  obtain ⟨_, program, parsed, _, _, selected, _⟩ :=
    ConfidentialTokenMintNativeMeaning.check_sound (Bool.and_eq_true_iff.mp guards).1
  rw [decoded] at parsed
  cases Except.ok.inj parsed
  obtain ⟨_, _, _, _, sum, fits, _⟩ :=
    ConfidentialTokenMintNativeSupply.supply_sound (supply_projection selected sat)
  have terms := term_values sat.modulus bounds facts bytes sum fits
  exact ⟨pass sat.modulus bounds terms, operation_values sat.modulus bytes terms bounds.supply
    (sum ▸ fits)⟩

private theorem evaluated_flatten (ctx : EvalContext) (env : EvalEnv) (items : List Scheduled) :
    evaluateOperations ctx env items =
      (items.mapM (evaluateScheduled ctx env)).map List.flatten := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    rw [evaluateOperations, ih, List.mapM_cons]
    cases evaluateScheduled ctx env item <;>
      cases rest.mapM (evaluateScheduled ctx env) <;> rfl

theorem evaluate_plan
    (reads : ConfidentialTokenMintNativeReads.check zkir impact = Bool.true)
    (guards : ConfidentialTokenMintNativeGuards.check zkir = Bool.true)
    (decoded : ConfidentialTokenMintRelation.decode (ArtifactBytes.tree zkir) = .ok p)
    (planDecoded : decode (ArtifactBytes.tree impact) = .ok plan)
    (sat : Satisfies ctx hash p w args streams groups) :
    evaluatePlan ctx (environment w.native (results w)) plan = some (actualOps w.native) := by
  obtain ⟨ok, evaluatedOps⟩ := evaluated reads guards decoded planDecoded sat
  simp [evaluatePlan, guard, sat.modulus, ok, evaluated_flatten, evaluatedOps, actualOps]

#print axioms evaluated
#print axioms evaluate_plan
#print axioms actualOps_trace

end OpenZeppelinPort.ConfidentialTokenMintPlanEvaluation
