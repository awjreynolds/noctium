import proofs.ConfidentialTokenBurnForwardInputs
import proofs.ConfidentialTokenBurnForwardChecks
import proofs.ConfidentialTokenBurnForwardOutputs
import proofs.ConfidentialTokenBurnForwardEffects

namespace OpenZeppelinPort.ConfidentialTokenBurn.Soundness

open Noctium Verification NativeRelation
open ConfidentialTokenMintSupply
open ConfidentialTokenMintImpactMachine
open ConfidentialTokenBurnFrom.Relation (Step)
open ConfidentialTokenBurnFrom.FullCircuit (Satisfies)
open ConfidentialTokenMintNativeMeaning (Witness)
open PrivateTape (Inputs)

variable {ctx : EvalContext} {i : Inputs} {v : Reads.Values} {res : Prepare.Result}
  {state : LedgerState} {s : SourceState.Snapshot} {reads : List Cell} {last : Machine}
  {plan circuit : ArtifactBytes.Bytes} {steps : List Step} {streams : InputStreams}
  {w : Witness} {hash : Hash}

theorem evaluated (modulus : ctx.modulus = Field.modulus)
    (ok : Prepare.prepare ctx i v = some res) (funds : i.amount.val ≤ i.balance.val) :
    burnEntry.circuit.run ctx (Admission.environment res.address v i) =
      .ok (ForwardOutputs.values v res) := by
  obtain ⟨extended,checks⟩ := ForwardChecks.of_suffix modulus ok (ForwardSuffix.run modulus ok funds)
  have outputs := ForwardOutputs.evaluated modulus ok extended rfl rfl rfl
  rw [ForwardInputs.run_of_canonical (ForwardInputs.canonical modulus ok)
    (ForwardInputs.validated modulus),checks]
  exact outputs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem disclosure : Disclosure.entrypoint burnEntry = .ok () := by
  with_unfolding_all rfl

def outputs (v : Reads.Values) (res : Prepare.Result) : EvalEnv :=
  ForwardOutputs.values v res ++ [("caller", .bytes 32 res.address)]

theorem execute (modulus : ctx.modulus = Field.modulus)
    (loaded : LedgerWitness.prepare ctx state i = some ⟨s,v,res⟩)
    (funds : i.amount.val ≤ i.balance.val) (fits : i.amount.val ≤ s.roots.supply.val) :
    ∃ next, burnEntry.run ctx (Admission.environment res.address v i) state =
      .ok (outputs v res,next) := by
  obtain ⟨snap,ready,ok⟩ := LedgerWitness.prepared loaded
  have found := ForwardRecords.recover snap (LedgerWitness.read_iff.mpr ready)
  have total := (ConfidentialTokenBurnFrom.SourceEncoding.sound (SourceState.prepared snap).1).supply
  obtain ⟨finalEnv,next,effects,retained⟩ := ForwardEffects.run modulus ok found s.roots.supply total fits
  have returned := ForwardEffects.returned ctx (Prepare.prepared ok).1.validAddress retained
  refine ⟨next,?_⟩
  unfold Entrypoint.run
  rw [disclosure]
  simp only [Bind.bind, Except.bind, evaluated modulus ok funds]
  unfold installed initial at effects
  unfold installed at returned
  rw [effects]
  dsimp only
  rw [returned]
  rfl

def matched (ctx : EvalContext) (state : LedgerState) (s : SourceState.Snapshot)
    (streams : InputStreams) (reads : List Cell) (last : Machine) : Prop :=
  ∃ (i : Inputs) (v : Reads.Values) (res : Prepare.Result) (next : LedgerState)
      (t : SourceState.Snapshot),
    LedgerWitness.prepare ctx state i = some ⟨s,v,res⟩ ∧
    streams = CompleteWitness.streams i s.roots.supply res.address v ∧
    burnEntry.run ctx (Admission.environment res.address v i) state = .ok (outputs v res,next) ∧
    SourceState.prepare next = some t ∧
    last = SourceState.machine t (Reads.trace reads res.address v.keyFields v.balance ++
      [.scalar (NativeState.field (scalar s.roots.supply.val))])

/-- A satisfying assignment and successful decoded plan suffice. No successful
source run, coordinate-preservation law or group model is assumed. -/
theorem native_to_source (checked : NativeProgram.check circuit = Bool.true)
    (decoded : Circuit.decodeBytes circuit = .ok steps)
    (planOk : ImpactBytes.check plan = Bool.true)
    (snapshot : SourceState.prepare state = some s)
    (sat : Satisfies ctx hash steps w streams)
    (ran : History.applyPlan plan ctx (SourceState.machine s reads) w = some last) :
    matched ctx state s streams reads last := by
  obtain ⟨i,v,res,loaded,funds,fits,tapes,final⟩ :=
    Reconstruct.invert checked decoded planOk snapshot sat ran
  obtain ⟨next,success⟩ := execute sat.modulus loaded funds fits
  have eval := evaluated sat.modulus (LedgerWitness.prepared loaded).2.2 funds
  have written := burn_written_ciphertext ctx _ _ _ _ _ res.address res.curve.first.1
    res.curve.first.2 res.curve.second.1 res.curve.second.2 rfl eval rfl rfl rfl rfl success
  obtain ⟨t,encoded,same⟩ := LedgerWitness.source_match loaded sat.modulus
    (env := Admission.environment res.address v i) rfl rfl fits written success reads
  exact ⟨i,v,res,next,t,loaded,tapes,success,encoded,final.trans same⟩

/-- The source side names only the entering record, typed inputs, source
interpreter and observations. It does not require witness preparation. -/
def source (ctx : EvalContext) (state : LedgerState) (s : SourceState.Snapshot)
    (streams : InputStreams) (reads : List Cell) (last : Machine) : Prop :=
  ∃ (i : Inputs) (v : Reads.Values) (addr : List Nat) (out : EvalEnv)
      (next : LedgerState) (t : SourceState.Snapshot),
    LedgerWitness.readRecord s addr = some v ∧
    streams = CompleteWitness.streams i s.roots.supply addr v ∧
    burnEntry.run ctx (Admission.environment addr v i) state = .ok (out,next) ∧
    SourceState.prepare next = some t ∧
    last = SourceState.machine t (Reads.trace reads addr v.keyFields v.balance ++
      [.scalar (NativeState.field (scalar s.roots.supply.val))])

theorem iff_source (checked : CompleteWitness.check circuit = Bool.true)
    (decoded : Circuit.decodeBytes circuit = .ok steps)
    (planOk : ImpactBytes.check plan = Bool.true)
    (snapshot : SourceState.prepare state = some s)
    (modulus : ctx.modulus = Field.modulus)
    (coordinates : ∀ {x y p}, ctx.jubjub.fromCoordinates x y = .ok p → p = (x,y))
    (hash : Hash) :
    (∃ w, Satisfies ctx hash steps w streams ∧
      History.applyPlan plan ctx (SourceState.machine s reads) w = some last) ↔
    source ctx state s streams reads last := by
  constructor
  · rintro ⟨w,sat,ran⟩
    obtain ⟨i,v,res,next,t,loaded,tapes,success,encoded,final⟩ :=
      native_to_source (CompleteWitness.program checked) decoded planOk snapshot sat ran
    exact ⟨i,v,res.address,_,next,t,LedgerWitness.read_iff.mpr
      (LedgerWitness.prepared loaded).2.1,tapes,success,encoded,final⟩
  · rintro ⟨i,v,addr,out,next,t,record,tapes,success,encoded,final⟩
    obtain ⟨input,p,u,dec,_,loaded,same,accepted,caller,_,_,_,parsed,build⟩ :=
      SourceComplete.source_to_witness planOk checked modulus coordinates snapshot success
    have arg := Option.some.inj (dec.symm.trans (Admission.decode addr v i))
    have who : addr = p.result.address := (Value.bytes.inj (Option.some.inj
      (show some (Value.bytes 32 addr) = some (.bytes 32 p.result.address) from caller))).2
    have found := LedgerWitness.read_iff.mpr (LedgerWitness.prepared loaded).2.1
    rw [same, ← who, record] at found
    have val := Option.some.inj found
    have lastSnap := Option.some.inj (encoded.symm.trans accepted)
    subst input addr v t
    rw [Except.ok.inj (decoded.symm.trans parsed), tapes, final]
    let base : Witness := ⟨fun _ => zero,fun _ => (0,1),fun _ => ⟨0,by decide⟩,fun _ => []⟩
    exact ⟨Prepare.build i s.roots.supply p.values p.result base,build base hash reads⟩

end OpenZeppelinPort.ConfidentialTokenBurn.Soundness
