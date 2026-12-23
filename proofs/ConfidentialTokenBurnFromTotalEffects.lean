import proofs.ConfidentialTokenBurnFromTotalCounter
import proofs.ConfidentialTokenBurnFromWrite

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.TotalEffects

open Noctium Verification NativeRelation
open ConfidentialTokenMintSupply MintTrace EpochTrace
open ConfidentialTokenMintNativeMeaning (ValidDigest)
open CompleteWitness (Result)
open Randomizers (Params)
open TotalRecords (Found)
open TotalReads (advance next simple pair_eval entering loaded reads_run)
open TotalCounter (Kept)

variable {ctx : EvalContext} {env : EvalEnv} {state : LedgerState}
  {owner spender : List Nat}

private theorem after_scan {β : Type} {scan : Except String PUnit}
    {rest : PUnit → Except String β} (ok : scan = .ok PUnit.unit) :
    (scan >>= rest) = rest PUnit.unit := by
  rw [ok]
  rfl

private theorem append {xs ys : Items} {start middle finish : Frame}
    (first : forIn xs start (callerStep burnFromEntry (mintEffectContext ctx)) = .ok middle)
    (second : forIn ys middle (callerStep burnFromEntry (mintEffectContext ctx)) = .ok finish) :
    forIn (xs ++ ys) start (callerStep burnFromEntry (mintEffectContext ctx)) = .ok finish := by
  induction xs generalizing start with
  | nil => cases first; exact second
  | cons item rest ih =>
    obtain ⟨_, act, more⟩ := cons first
    exact advance act (ih more)

/-- The guarded loop is the whole effect evaluation. Its preliminary scan
only rejects paged roots, and this entrypoint has none. -/
theorem of_loop {finish : Frame}
    (run : forIn burnFromEntry.effects.zipIdx (env, state)
      (callerStep burnFromEntry (mintEffectContext ctx)) = .ok finish) :
    runEffectsWithGuardsAndEnv (mintEffectContext ctx) burnFromEntry.effects
      burnFromEntry.effectGuards env state = .ok finish := by
  obtain ⟨_, _, _, aligned, guarded, _⟩ := burnFrom_operations
  rw [runEffectsWithGuardsAndEnv, aligned, guarded]
  simp only [ite_true]
  refine (after_scan ?_).trans ?_
  · with_unfolding_all rfl
  change (forIn burnFromEntry.effects.zipIdx (env, state)
    (callerStep burnFromEntry (mintEffectContext ctx)) >>= fun frame : Frame =>
      (pure (frame.1, frame.2) : Except String Frame)) = _
  rw [run]
  rfl

private theorem field_ok {name : String} {x : Scalar} (modulus : ctx.modulus = Field.modulus)
    (found : env.lookup name = some (.native x.val)) :
    (mint_semantics_helper% evalLedgerField) ctx env (.mk .native (.ref name)) =
      .ok (.native x.val) := by
  change (do
    let value ← (Expr.ref name : Expr .native).eval ctx env
    unless (mint_semantics_helper% canonical) ctx .native value do
      throw "noncanonical ledger record field"
    pure (Value.pack .native value)) = (Except.ok _ : Except String _)
  simp [Expr.eval, found, Value.as, canonical_eq, modulus, x.isLt] <;> rfl

private theorem fields_ok (modulus : ctx.modulus = Field.modulus) {xs : List (String × Scalar)}
    (found : ∀ x ∈ xs, env.lookup x.1 = some (.native x.2.val)) :
    (xs.map fun x => LedgerFieldExpr.mk .native (.ref x.1)).mapM
      ((mint_semantics_helper% evalLedgerField) ctx env) =
        .ok (xs.map fun x => .native x.2.val) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [List.map_cons, List.mapM_cons, field_ok modulus (found x List.mem_cons_self),
      ih fun y mem => found y (List.mem_cons_of_mem x mem)]
    rfl

private theorem write_ok (modulus : ctx.modulus = Field.modulus) (vo : ValidDigest owner)
    (vs : ValidDigest spender) {owners spenders : Tree} {values : List Scalar}
    (count : values.length = 11)
    (fromAt : env.lookup "fromAddress" = some (.bytes 32 owner))
    (spenderAt : env.lookup "spenderId" = some (.bytes 32 spender))
    (root : state.trees.lookup "escrow" = some (.map owners))
    (outer : owners.lookup (.bytes 32 owner) = some (.map spenders))
    (found : ∀ x ∈ ImpactOperands.outputNames.zip values,
      env.lookup x.1 = some (.native x.2.val)) :
    ∃ after, runEffectWithEnv ctx burnFromWrite env state = .ok (env, after) ∧
      after.cells = state.cells := by
  have leaves := fields_ok (env := env) modulus found
  have shape : ((ImpactOperands.outputNames.zip values).map
      fun x => LedgerFieldExpr.mk .native (.ref x.1)) =
      ImpactOperands.outputNames.map fun name => LedgerFieldExpr.mk .native (.ref name) := by
    have names := List.map_fst_zip (l₁ := ImpactOperands.outputNames) (l₂ := values)
      (by rw [count]; decide)
    exact (List.map_map (f := Prod.fst)
      (g := fun name => LedgerFieldExpr.mk .native (.ref name))).symm.trans (congrArg _ names)
  rw [shape] at leaves
  have changed (v : LedgerValue) : (mint_semantics_helper% treeSet) (.map owners)
      [.bytes 32 owner, .bytes 32 spender] v = some (.map (updateAssoc (.bytes 32 owner)
        (.map (updateAssoc (.bytes 32 spender) v spenders)) owners)) := by
    change (owners.lookup (.bytes 32 owner)).bind (fun child =>
      ((mint_semantics_helper% treeSet) child [.bytes 32 spender] v).bind
        fun result => some (LedgerValue.map (updateAssoc (.bytes 32 owner) result owners))) = _
    rw [outer]
    rfl
  have named : burnFromWrite = .writeCompositePath "escrow" (escrowPath 1000 18 41)
      (.structure "OpenZeppelinPort.ConfidentialToken.EscrowEntry")
      (ImpactOperands.outputNames.map fun name => .mk .native (.ref name)) := rfl
  rw [named]
  simp only [runEffectWithEnv, pair_eval vo vs fromAt spenderAt, leaves, root, changed,
    Bind.bind, Except.bind]
  exact ⟨_, rfl, rfl⟩

private def readSupply : Effect := .readCell "totalSupply" "currentSupply" (.uint uint128Max)
private def newSupply : Expr (.uint uint128Max) :=
  .disclose ⟨"examples/openzeppelin/ConfidentialToken.lean", 1008, 26⟩
    (.usub (.ref "currentSupply" : Expr (.uint uint128Max))
      (.ref "value" : Expr (.uint uint128Max)))
private def writeSupply : Effect := .writeCell "totalSupply" (.uint uint128Max) newSupply

private theorem supply_ok (modulus : ctx.modulus = Field.modulus)
    (supply amount : Fin (2 ^ 128)) (enough : amount.val ≤ supply.val)
    (cell_ : state.cells.lookup "totalSupply" = some (.uint uint128Max supply.val))
    (value : env.lookup "value" = some (.uint uint128Max amount.val)) :
    let e := ("currentSupply", Value.uint uint128Max supply.val) :: env
    runEffectWithEnv (mintEffectContext ctx) readSupply env state = .ok (e, state) ∧
    ∃ after, runEffectWithEnv (mintEffectContext ctx) writeSupply e state = .ok (e, after) := by
  intro e
  have m : (mintEffectContext ctx).modulus = Field.modulus := modulus
  have bound : supply.val ≤ uint128Max := Nat.le_sub_one_of_lt supply.isLt
  have small := Nat.lt_of_le_of_lt bound uint128_model_bounds.2.2
  constructor
  · simp [runEffectWithEnv, readSupply, mintEffectContext, cell_, Value.as, canonical_eq,
      modulus, bound, uint128_model_bounds.1, small, e]
    rfl
  · have arithmetic : newSupply.eval (mintEffectContext ctx) e = _ :=
      burnFrom_subtract (mintEffectContext ctx) e supply.val amount.val m rfl value bound
        (Nat.le_sub_one_of_lt amount.isLt)
    rw [ite_eq_right (Nat.not_lt.mpr enough)] at arithmetic
    have unpaged : (mintEffectContext ctx).pagedBindings = [] := rfl
    simp [runEffectWithEnv, writeSupply, unpaged, cell_, Value.as, arithmetic]
    exact ⟨_, rfl⟩

set_option maxRecDepth 8192 in
private theorem after_shape : after =
    [(burnFromWrite, 32), (readSupply, 33), (writeSupply, 34)] := by
  with_unfolding_all rfl

/-- The return expression reads the authenticated spender again. -/
theorem returned (valid : ValidDigest spender)
    (found : env.lookup "spenderId" = some (.bytes 32 spender)) :
    Entrypoint.evalReturns ctx burnFromEntry env = .ok [("caller", .bytes 32 spender)] := by
  have shape : burnFromEntry.returns = [{
      name := "caller"
      ty := .bytes 32
      value := .ref "spenderId"
      span := ⟨"examples/openzeppelin/ConfidentialToken.lean", 1009, 5⟩ }] := by
    with_unfolding_all rfl
  have accepted : (mint_semantics_helper% canonical) ctx (.bytes 32) spender = Bool.true := by
    rw [canonical_eq]
    exact ConfidentialTokenMintBalanceConstruction.valid_digest valid
  simp only [Entrypoint.evalReturns, shape, List.mapM_cons, List.mapM_nil,
    ConfidentialTokenMintBalanceConstruction.eval_bytes_ref found valid, accepted,
    Bind.bind, Except.bind, Bool.not_true, Bool.false_eq_true, ite_false]
  rfl

set_option maxHeartbeats 2000000 in
/-- All thirty-five effects succeed on a ledger holding the recovered records,
the prior counter and enough supply. The spender stays bound for the return. -/
theorem run {a : Params} (out : Result) {supply : DebitWitness.Amount} {prior : Option Nat}
    (modulus : ctx.modulus = Field.modulus) (ready : Randomizers.Ready ctx a)
    (found : Found state a.owner a.digests.caller a.record supply)
    (epochs : SourceEncoding.priorAt state a.owner a.digests.caller prior)
    (advanced : a.req.val = prior.getD 0 + 1)
    (enough : a.input.amount.val ≤ supply.val) :
    ∃ finalEnv next, runEffectsWithGuardsAndEnv (mintEffectContext ctx) burnFromEntry.effects
      burnFromEntry.effectGuards (entering a out) state = .ok (finalEnv, next) ∧
      finalEnv.lookup "spenderId" = some (.bytes 32 a.digests.caller) := by
  have vo := ready.valid
  have vs := ready.digests.validCaller
  have m : (mintEffectContext ctx).modulus = Field.modulus := modulus
  obtain ⟨present, s1, update, kept⟩ := TotalCounter.run (ctx := ctx) (state := state)
    (supplied := loaded a out) (request := a.req.val) modulus vo vs ⟨rfl, rfl, rfl⟩ epochs
    advanced (Nat.le_sub_one_of_lt a.req.isLt)
  obtain ⟨owners, spenders, root, outer, _⟩ := found.escrow
  let e1 := ("actualSpendEpoch", Value.uint maximum a.req.val) ::
    ("spendEpochPresent", .bool prior.isSome) ::
    ("spendEpochOwnerPresent", .bool present) :: loaded a out
  have names : ∀ x ∈ ImpactOperands.outputNames.zip (ImpactOperands.result a out),
      e1.lookup x.1 = some (.native x.2.val) := by
    simp only [ImpactOperands.outputNames, ImpactOperands.result, List.zip_cons_cons,
      List.zip_nil_right, List.forall_mem_cons, List.not_mem_nil, false_implies]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => trivial⟩
  obtain ⟨s2, stored, cells⟩ := write_ok (ctx := mintEffectContext ctx) (env := e1) (state := s1)
    m vo vs rfl rfl rfl ((kept.2 "escrow" (by decide)).trans root) outer names
  obtain ⟨readAt, s3, finish⟩ := supply_ok (ctx := ctx) (env := e1) (state := s2) modulus
    supply a.input.amount enough (by rw [cells, kept.1]; exact found.supply) rfl
  refine ⟨("currentSupply", Value.uint uint128Max supply.val) :: e1, s3, of_loop ?_, ?_⟩
  · rw [shape, after_shape]
    refine append (reads_run out modulus ready found) (append update ?_)
    refine next rfl (by with_unfolding_all rfl) stored ?_
    refine next rfl (by with_unfolding_all rfl) readAt ?_
    exact next rfl (by with_unfolding_all rfl) finish rfl
  · rfl

end OpenZeppelinPort.ConfidentialTokenBurnFrom.TotalEffects
