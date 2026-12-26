import proofs.ConfidentialTokenBurnSoundness

namespace OpenZeppelinPort.ConfidentialTokenBurn.HistorySoundness

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open ConfidentialTokenBurnFrom.Relation (Step)
open ConfidentialTokenBurnFrom.FullCircuit (Satisfies)
open ConfidentialTokenMintNativeMeaning (Witness)

variable {ctx : EvalContext} {plan circuit : ArtifactBytes.Bytes} {steps : List Step}
  {state : LedgerState} {s : SourceState.Snapshot} {reads : List Cell} {last : Machine}

/-- Infer the intermediate machines by executing each plan. No proposed
intermediate source ledgers or read traces are part of a history. -/
def accepted (plan : ArtifactBytes.Bytes) (ctx : EvalContext) (hash : Hash)
    (steps : List Step) (m : Machine) (tapes : List InputStreams) (last : Machine) : Prop :=
  ∃ ws : List Witness, ws.length = tapes.length ∧
    (∀ pair ∈ ws.zip tapes, Satisfies ctx hash steps pair.1 pair.2) ∧
    ws.foldlM (History.applyPlan plan ctx) m = some last

def source (ctx : EvalContext) (state : LedgerState) (s : SourceState.Snapshot)
    (reads : List Cell) : List InputStreams → Machine → Prop
  | [], last => last = SourceState.machine s reads
  | tape :: rest, last =>
    ∃ (i : PrivateTape.Inputs) (v : Reads.Values) (addr : List Nat) (out : EvalEnv)
        (next : LedgerState) (t : SourceState.Snapshot),
      LedgerWitness.readRecord s addr = some v ∧
      tape = CompleteWitness.streams i s.roots.supply addr v ∧
      burnEntry.run ctx (Admission.environment addr v i) state = .ok (out,next) ∧
      SourceState.prepare next = some t ∧
      source ctx next t (Reads.trace reads addr v.keyFields v.balance ++
        [.scalar (NativeState.sized 16 (scalar s.roots.supply.val))]) rest last

private theorem split {hash : Hash} {m : Machine} {tape : InputStreams}
    {rest : List InputStreams} :
    accepted plan ctx hash steps m (tape :: rest) last ↔
      ∃ next, (∃ w, Satisfies ctx hash steps w tape ∧
        History.applyPlan plan ctx m w = some next) ∧
      accepted plan ctx hash steps next rest last := by
  constructor
  · rintro ⟨_ | ⟨w,ws⟩,len,certs,ran⟩
    · simp at len
    simp only [List.zip_cons_cons, List.forall_mem_cons] at certs
    rw [List.foldlM_cons] at ran
    obtain ⟨next,first,tail⟩ := Option.bind_eq_some_iff.mp ran
    exact ⟨next,⟨w,certs.1,first⟩,ws,Nat.succ.inj len,certs.2,tail⟩
  · rintro ⟨next,⟨w,cert,first⟩,ws,len,certs,ran⟩
    refine ⟨w::ws,by simp [len],?_,?_⟩
    · simp only [List.zip_cons_cons, List.forall_mem_cons]
      exact ⟨cert,certs⟩
    · rw [List.foldlM_cons, first]
      exact ran

theorem iff_source (checked : CompleteWitness.check circuit = Bool.true)
    (decoded : Circuit.decodeBytes circuit = .ok steps)
    (planOk : ImpactBytes.check plan = Bool.true)
    (snapshot : SourceState.prepare state = some s)
    (modulus : ctx.modulus = Field.modulus)
    (coordinates : ∀ {x y p}, ctx.jubjub.fromCoordinates x y = .ok p → p = (x,y))
    (hash : Hash) (tapes : List InputStreams) :
    accepted plan ctx hash steps (SourceState.machine s reads) tapes last ↔
      source ctx state s reads tapes last := by
  induction tapes generalizing state s reads with
  | nil =>
    rw [source]
    constructor
    · rintro ⟨ws,len,_,ran⟩
      simp only [List.length_nil, List.length_eq_zero_iff] at len
      subst ws
      exact (Option.some.inj ran).symm
    · intro eq
      exact ⟨[],rfl,by simp,congrArg some eq.symm⟩
  | cons tape rest ih =>
    rw [split, source]
    constructor
    · rintro ⟨mid,head,tail⟩
      obtain ⟨i,v,addr,out,next,t,record,inputs,success,encoded,rfl⟩ :=
        (Soundness.iff_source checked decoded planOk snapshot modulus coordinates hash).mp head
      exact ⟨i,v,addr,out,next,t,record,inputs,success,encoded,(ih encoded).mp tail⟩
    · rintro ⟨i,v,addr,out,next,t,record,inputs,success,encoded,tail⟩
      exact ⟨_,(Soundness.iff_source checked decoded planOk snapshot modulus coordinates hash).mpr
        ⟨i,v,addr,out,next,t,record,inputs,success,encoded,rfl⟩,(ih encoded).mpr tail⟩

end OpenZeppelinPort.ConfidentialTokenBurn.HistorySoundness
