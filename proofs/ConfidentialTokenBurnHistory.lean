import proofs.ConfidentialTokenBurnImpactBytes

namespace OpenZeppelinPort.ConfidentialTokenBurn.History

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine ConfidentialTokenMintImpactExecution
open ConfidentialTokenMintNativeMeaning (Witness)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation (Step)
open Settlement (Frame Accounts)
open ConfidentialTokenBurnFrom.Registration (chain)

private theorem reject_supply (r : Frame) (balances : Accounts)
    {actual claimed : Scalar} (different : actual ≠ claimed)
    (total : Scalar) (account : List Nat) (xs : List Scalar) (reads : List Cell) :
    (Settlement.ops claimed total account xs).foldlM applyOp
      (Settlement.start r balances actual reads) = none := by
  let supplyCell := Cell.scalar (NativeState.sized 16 actual)
  let stack := (Settlement.start r balances actual reads).stack
  have checked : step ⟨⟨Bool.true, .cell supplyCell⟩ :: stack, reads⟩
      (.popeq (.scalar (NativeState.sized 16 claimed))) = none := by
    simp [step, guard, supplyCell, NativeState.sized, different]
  have failed : (Settlement.ops claimed total account xs |>.take 3).foldlM applyOp
      (Settlement.start r balances actual reads) = none := by
    change (applyOp ⟨⟨Bool.true, .cell supplyCell⟩ :: stack, reads⟩
      (.scalar (.popeq (NativeState.sized 16 claimed))) >>= pure) = _
    simp only [applyOp, expand, Option.bind_eq_bind, Option.bind_some, List.foldlM_cons,
      List.foldlM_nil, bind_pure]
    exact checked
  rw [← List.take_append_drop 3 (Settlement.ops claimed total account xs),
    List.foldlM_append, failed]
  rfl

def cost (w : Witness) := (w.native "%input_value").val
def prior (w : Witness) := w.native "%input_oldSupply"
def caller (w : Witness) := w.digest "%v69"

def run (m : Machine) (w : Witness) :=
  (Circuit.operations w.native (caller w)).foldlM applyOp m

variable {r : Frame} {keys balances : Accounts} {old : Scalar} {reads : List Cell}
  {ctx : EvalContext} {hash : Hash} {steps : List Step} {bytes : ArtifactBytes.Bytes}
  {w : Witness} {final : Machine}

theorem accepted (root : r.keys = .map keys)
    (ok : run (Settlement.start r balances old reads) w = some final) :
    old = prior w ∧
    ∃ trace, final = Settlement.start r
      (Settlement.replace balances (caller w) (ReadCircuit.successor w.native))
      (scalar (old.val - cost w)) trace := by
  let v := ReadCircuit.supplied w.native
  change (Reads.ops (caller w) v.keyFields v.balance ++ Settlement.ops (prior w)
    (scalar ((prior w).val - cost w)) (caller w) (ReadCircuit.successor w.native)).foldlM applyOp
    (Settlement.start r balances old reads) = some final at ok
  rw [show Settlement.start r balances old reads =
      ConfidentialTokenBurnFrom.NativeEscrow.start (Reads.vector r balances old) reads from rfl,
    chain (Reads.run_iff (old := old) (balances := balances)
      (account := caller w) (pk := v.keyFields) (before := v.balance) root reads)] at ok
  obtain ⟨_, settled⟩ := ok
  change (Settlement.ops (prior w) (scalar ((prior w).val - cost w)) (caller w)
    (ReadCircuit.successor w.native)).foldlM applyOp
    (Settlement.start r balances old (Reads.trace reads (caller w) v.keyFields v.balance)) =
    some final at settled
  by_cases same : old = prior w
  · subst old
    rw [Settlement.execute] at settled
    exact ⟨rfl, _, (Option.some.inj settled).symm⟩
  · rw [reject_supply r balances same] at settled
    contradiction

def valid (ctx : EvalContext) (hash : Hash) (steps : List Step) (w : Witness) : Prop :=
  ∃ streams, ConfidentialTokenBurnFrom.FullCircuit.Satisfies ctx hash steps w streams

private theorem funded (layout : Circuit.Layout steps)
    (cert : valid ctx hash steps w) : cost w ≤ (prior w).val := by
  obtain ⟨_, sat⟩ := cert
  exact (Settlement.exact_debit (Circuit.projections layout sat).2).1

/-- A positive debit changes the old supply required by the same witness,
even if all other reads were to match again. Zero burns are excluded. -/
theorem stale_rejected (checked : NativeProgram.check bytes = Bool.true)
    (decoded : Circuit.decodeBytes bytes = .ok steps)
    (cert : valid ctx hash steps w) (root : r.keys = .map keys)
    (ok : run (Settlement.start r balances old reads) w = some final) (positive : 0 < cost w) :
    run final w = none := by
  obtain ⟨_, _, _, _, layout, _⟩ := NativeProgram.matched checked decoded
  obtain ⟨rfl, trace, rfl⟩ := accepted root ok
  have bound := funded layout cert
  cases again : run _ w with
  | none => rfl
  | some next =>
    have equal := congrArg Fin.val (accepted root again).1
    have small := Nat.lt_of_le_of_lt (Nat.sub_le (prior w).val (cost w)) (prior w).isLt
    change ((prior w).val - cost w) % Field.modulus = (prior w).val at equal
    rw [Nat.mod_eq_of_lt small] at equal
    omega

/-- Every call consumes the preceding result directly. Neither the old
supply nor the map is reset from a proposed witness between steps. -/
theorem cumulative (checked : NativeProgram.check bytes = Bool.true)
    (decoded : Circuit.decodeBytes bytes = .ok steps)
    (root : r.keys = .map keys) {calls : List Witness}
    (all : ∀ call ∈ calls, valid ctx hash steps call)
    (ok : calls.foldlM run (Settlement.start r balances old reads) = some final) :
    ∃ bs total trace, final = Settlement.start r bs total trace ∧
      old.val = total.val + (calls.map cost).sum := by
  obtain ⟨_, _, _, _, layout, _⟩ := NativeProgram.matched checked decoded
  induction calls generalizing old balances reads with
  | nil =>
    cases ok
    exact ⟨_, _, _, rfl, by simp⟩
  | cons head tail ih =>
    rw [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
    obtain ⟨mid, first, rest⟩ := ok
    obtain ⟨rfl, nextReads, rfl⟩ := accepted root first
    have bound := funded layout (all head List.mem_cons_self)
    obtain ⟨bs, total, trace, done, sum⟩ :=
      ih (fun call mem => all call (List.mem_cons_of_mem _ mem)) rest
    have small := Nat.lt_of_le_of_lt (Nat.sub_le (prior head).val (cost head)) (prior head).isLt
    change ((prior head).val - cost head) % Field.modulus = _ at sum
    rw [Nat.mod_eq_of_lt small] at sum
    refine ⟨bs, total, trace, done, ?_⟩
    rw [List.map_cons, List.sum_cons]
    omega

def applyPlan (plan : ArtifactBytes.Bytes) (ctx : EvalContext) (m : Machine) (w : Witness) :=
  ImpactBytes.execute plan ctx (ReadCircuit.prepare w.native (caller w)) m

variable {plan : ArtifactBytes.Bytes}

theorem concrete (checked : NativeProgram.check bytes = Bool.true)
    (decoded : Circuit.decodeBytes bytes = .ok steps)
    (planOk : ImpactBytes.check plan = Bool.true)
    (cert : valid ctx hash steps w) (m : Machine) :
    applyPlan plan ctx m w = run m w := by
  obtain ⟨_, _, identity, _, full, _⟩ := NativeProgram.matched checked decoded
  obtain ⟨streams, sat⟩ := cert
  obtain ⟨_, ⟨size, bounded⟩, _⟩ := NativeCaller.binds_identity identity sat
  have good : byteKey (caller w) = Bool.true := by
    simpa [caller, byteKey, size, List.all_eq_true] using bounded
  obtain ⟨enough, bound, _⟩ := Settlement.exact_debit (Circuit.projections full sat).2
  have coord (x : Scalar) : scalar x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  let env := ReadCircuit.prepare w.native (caller w)
  let v := ReadCircuit.supplied w.native
  have inputs : Reads.Bound env Bool.true Bool.true v v := by constructor <;> rfl
  have writes : Settlement.Bindings env (prior w).val (cost w) (caller w)
      (w.native "%v239") (w.native "%v240") (w.native "%v241") (w.native "%v242") := by
    refine ⟨rfl, rfl, rfl, good, ?_, ?_, ?_, ?_⟩
    all_goals simp only [env, ReadCircuit.prepare, Reads.inputs, Settlement.operands, coord] <;> rfl
  have resolved := Reads.resolve sat.modulus bound enough inputs writes
  unfold applyPlan ImpactBytes.execute
  rw [ImpactBytes.sound planOk]
  change Reads.run ctx env m = _
  unfold Reads.run
  rw [resolved.1, resolved.2, coord]
  rfl

theorem stale_plan (checked : NativeProgram.check bytes = Bool.true)
    (decoded : Circuit.decodeBytes bytes = .ok steps)
    (planOk : ImpactBytes.check plan = Bool.true)
    (cert : valid ctx hash steps w) (root : r.keys = .map keys)
    (ok : applyPlan plan ctx (Settlement.start r balances old reads) w = some final)
    (positive : 0 < cost w) : applyPlan plan ctx final w = none := by
  rw [concrete checked decoded planOk cert] at ok ⊢
  exact stale_rejected checked decoded cert root ok positive

theorem plan_total (checked : NativeProgram.check bytes = Bool.true)
    (decoded : Circuit.decodeBytes bytes = .ok steps)
    (planOk : ImpactBytes.check plan = Bool.true)
    (root : r.keys = .map keys) {calls : List Witness}
    (all : ∀ call ∈ calls, valid ctx hash steps call)
    (ok : calls.foldlM (applyPlan plan ctx) (Settlement.start r balances old reads) = some final) :
    ∃ bs total trace, final = Settlement.start r bs total trace ∧
      old.val = total.val + (calls.map cost).sum := by
  have same (m : Machine) : calls.foldlM (applyPlan plan ctx) m = calls.foldlM run m := by
    clear ok
    induction calls generalizing m with
    | nil => rfl
    | cons head tail ih =>
      rw [List.foldlM_cons, List.foldlM_cons, concrete checked decoded planOk (all head List.mem_cons_self)]
      exact congrArg (fun f => run m head >>= f)
        (funext (ih (fun call mem => all call (List.mem_cons_of_mem _ mem))))
  rw [same] at ok
  exact cumulative checked decoded root all ok

end OpenZeppelinPort.ConfidentialTokenBurn.History
