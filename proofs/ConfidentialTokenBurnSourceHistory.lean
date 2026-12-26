import proofs.ConfidentialTokenBurnSourceComplete
import proofs.ConfidentialTokenBurnHistory

namespace OpenZeppelinPort.ConfidentialTokenBurn.SourceHistory

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintNativeMeaning (Witness)
open ConfidentialTokenMintSupply (uint128Max)

def step (ctx : EvalContext) (s : LedgerState) (env : EvalEnv) : Option LedgerState :=
  ((burnEntry.run ctx env s).toOption.map Prod.snd)

def arguments (env : EvalEnv) := (env.lookup "accountId", env.lookup "value")

def inputs (w : Witness) : Option Value × Option Value :=
  (some (.bytes 32 (History.caller w)), some (.uint uint128Max (History.cost w)))

variable {plan circuit : ArtifactBytes.Bytes} {ctx : EvalContext}
  {state final : LedgerState} {snap : SourceState.Snapshot}

private theorem linked (i : PrivateTape.Inputs) (s : DebitWitness.Amount)
    (v : Reads.Values) (res : Prepare.Result) (base : Witness) :
    let w := Prepare.build i s v res base
    History.caller w = res.address ∧ History.cost w = i.amount.val := by
  refine ⟨rfl, ?_⟩
  unfold History.cost Prepare.build CompleteWitness.build CallerWitness.build DebitWitness.build
  rw [(PrivateTape.assigned (PrivateTape.installed _ _)).amount]
  exact scalar_no_wrap _ (Nat.lt_trans i.amount.isLt (by decide))

/-- Starting with only the initial encoding, construct ordered witnesses for every
successful source call. Thread both the ledger and the existing read prefix. -/
theorem replay (planOk : ImpactBytes.check plan = Bool.true)
    (checked : CompleteWitness.check circuit = Bool.true)
    (modulus : ctx.modulus = Field.modulus)
    (coordinates : ∀ {x y p}, ctx.jubjub.fromCoordinates x y = .ok p → p = (x,y))
    (base : Witness) (hash : Hash) (envs : List EvalEnv) (reads : List Cell)
    (snapshot : SourceState.prepare state = some snap)
    (success : envs.foldlM (step ctx) state = some final) :
    ∃ (t : SourceState.Snapshot) (ws : List Witness) (trace : List Cell), SourceState.prepare final = some t ∧
      envs.map arguments = ws.map inputs ∧
      (∀ w ∈ ws, History.valid ctx hash NativeProgram.expected w) ∧
      ws.foldlM (History.applyPlan plan ctx) (SourceState.machine snap reads) =
        some (SourceState.machine t trace) ∧
      trace.length = reads.length + 10 * envs.length := by
  induction envs generalizing state snap reads with
  | nil =>
    change some state = some final at success
    cases success
    exact ⟨snap, [], reads, snapshot, rfl, by simp, rfl, by simp⟩
  | cons env rest ih =>
    rw [List.foldlM_cons] at success
    cases run : burnEntry.run ctx env state with
    | error e => simp [step, run, Except.toOption] at success
    | ok pair =>
      obtain ⟨outputs, next⟩ := pair
      have first : step ctx state env = some next := by simp [step, run, Except.toOption]
      rw [first, Option.bind_eq_bind, Option.bind_some] at success
      obtain ⟨i,p,t,_,bound,_,_,accepted,account,_,_,_,_,execute⟩ :=
        SourceComplete.source_to_witness planOk checked modulus coordinates snapshot run
      let w := Prepare.build i snap.roots.supply p.values p.result base
      let more := Reads.trace reads p.result.address p.values.keyFields p.values.balance ++
        [Cell.scalar (NativeState.sized 16 (scalar snap.roots.supply.val))]
      obtain ⟨last,ws,trace,endOk,ordered,valid,ran,len⟩ := ih more accepted success
      obtain ⟨sat,executed⟩ := execute base hash reads
      have eq : History.caller w = p.result.address ∧ History.cost w = i.amount.val :=
        linked _ _ _ _ _
      have one : History.applyPlan plan ctx (SourceState.machine snap reads) w =
          some (SourceState.machine t more) := by
        unfold History.applyPlan
        rw [eq.1]
        exact executed
      refine ⟨last, w :: ws, trace, endOk, ?_, ?_, ?_, ?_⟩
      · rw [List.map_cons, List.map_cons, ordered]
        unfold arguments inputs
        rw [eq.1, eq.2, account, bound.value]
      · intro a mem
        rcases List.mem_cons.mp mem with rfl | h
        · exact ⟨_,sat⟩
        · exact valid a h
      · rw [List.foldlM_cons, one]
        exact ran
      · simp only [more, Reads.trace, Reads.Values.balance, List.length_append,
          List.length_cons, List.length_nil, List.length_map] at len ⊢
        omega

theorem plan_supply {hash : Hash} {ws : List Witness} {t : SourceState.Snapshot}
    {reads trace : List Cell} (planOk : ImpactBytes.check plan = Bool.true)
    (checked : CompleteWitness.check circuit = Bool.true)
    (valid : ∀ w ∈ ws, History.valid ctx hash NativeProgram.expected w)
    (ran : ws.foldlM (History.applyPlan plan ctx) (SourceState.machine snap reads) =
        some (SourceState.machine t trace)) :
    snap.roots.supply.val = t.roots.supply.val + (ws.map History.cost).sum := by
  have prog := CompleteWitness.program checked
  obtain ⟨steps, decoded, layout⟩ := NativeProgram.check_sound prog
  rw [layout.1] at decoded
  have root : (SourceState.frame snap.roots).keys = .map snap.roots.keys := rfl
  obtain ⟨bs,total,more,same,sum⟩ := History.plan_total prog decoded planOk root valid ran
  have equal : scalar t.roots.supply.val = total := by
    simp [SourceState.machine, Settlement.start, NativeState.sized] at same
    grind
  rw [← equal, scalar_no_wrap _ (Nat.lt_trans snap.roots.supply.isLt (by decide)),
    scalar_no_wrap _ (Nat.lt_trans t.roots.supply.isLt (by decide))] at sum
  exact sum


/-- The source value list and the decoded plan account for the same supply
change, including the empty history and zero burns. -/
theorem accounting (planOk : ImpactBytes.check plan = Bool.true)
    (checked : CompleteWitness.check circuit = Bool.true)
    (modulus : ctx.modulus = Field.modulus)
    (coordinates : ∀ {x y p}, ctx.jubjub.fromCoordinates x y = .ok p → p = (x,y))
    (base : Witness) (hash : Hash) (envs : List EvalEnv)
    (snapshot : SourceState.prepare state = some snap)
    (success : envs.foldlM (step ctx) state = some final) :
    ∃ (t : SourceState.Snapshot) (costs : List Nat), SourceState.prepare final = some t ∧
      envs.map (fun env => env.lookup "value") =
        costs.map (fun n => some (Value.uint uint128Max n)) ∧
      snap.roots.supply.val = t.roots.supply.val + costs.sum := by
  obtain ⟨t,ws,trace,ok,ordered,valid,ran,_⟩ :=
    replay planOk checked modulus coordinates base hash envs [] snapshot success
  refine ⟨t,ws.map History.cost,ok,?_,?_⟩
  · rw [List.map_map]
    have projected := congrArg (List.map Prod.snd) ordered
    rw [List.map_map, List.map_map] at projected
    exact projected
  · exact plan_supply planOk checked valid ran

/-- A positive witness fails even after an arbitrary suffix of successful
burns. A mint or any other external write is outside this statement. -/
theorem spent (planOk : ImpactBytes.check plan = Bool.true)
    (checked : CompleteWitness.check circuit = Bool.true)
    (hash : Hash) {w : Witness} {ws : List Witness} {reads : List Cell} {last : Machine}
    (valid : ∀ a ∈ w :: ws, History.valid ctx hash NativeProgram.expected a)
    (ran : (w :: ws).foldlM (History.applyPlan plan ctx) (SourceState.machine snap reads) =
      some last) (positive : 0 < History.cost w) :
    History.applyPlan plan ctx last w = none := by
  have prog := CompleteWitness.program checked
  obtain ⟨steps, decoded, layout⟩ := NativeProgram.check_sound prog
  rw [layout.1] at decoded
  have concrete := History.concrete prog decoded planOk (valid w List.mem_cons_self)
  have root : (SourceState.frame snap.roots).keys = .map snap.roots.keys := rfl
  obtain ⟨bs,total,trace,rfl,sum⟩ := History.plan_total prog decoded planOk root valid ran
  rw [List.foldlM_cons, concrete] at ran
  obtain ⟨_,first,_⟩ := Option.bind_eq_some_iff.mp ran
  have before := congrArg Fin.val (History.accepted root first).1
  rw [concrete]
  cases again : History.run _ w with
  | none => rfl
  | some next =>
    have after := congrArg Fin.val (History.accepted root again).1
    rw [List.map_cons, List.sum_cons] at sum
    omega

end OpenZeppelinPort.ConfidentialTokenBurn.SourceHistory
