import proofs.ConfidentialTokenBurnFromFullSuccessor

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.ArtifactHistory

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintNativeMeaning (Witness)
open CompleteWitness (params readState prepare build streams)
open SourceEncoding (Roots encodeState)
open ImpactOperands (environment)
open NativeEscrow (start)

structure Call where
  env : EvalEnv
  outputs : EvalEnv
  input : PrivateInputs.Inputs
  owner : List Nat
  requested : EpochWitness.Epoch

/-- Each source call succeeds. Reading the encoded state and preparing
the oracle values must succeed whenever the source state encodes. -/
inductive Calls (ctx : EvalContext) : LedgerState → List Call → LedgerState → Prop
  | nil (state : LedgerState) : Calls ctx state [] state
  | cons {state next last : LedgerState} {c : Call} {cs : List Call}
      (source : burnFromEntry.run ctx c.env state = .ok (c.outputs,next))
      (ready : ∀ r, encodeState state = some r → ∃ s out,
        readState ctx r.ledger c.input c.owner = some s ∧
        prepare ctx (params c.input c.owner c.requested s) = some out ∧
        SourceArguments.check c.env (params c.input c.owner c.requested s) = Bool.true)
      (tail : Calls ctx next cs last) : Calls ctx state (c :: cs) last

/-- Reuse the decoded plan throughout. The next call reads the preceding
machine's ledger directly, without rebuilding it from the source. -/
def applyCall (ctx : EvalContext) (d : ImpactBytes.Decoded) (m : Machine) (c : Call) :
    Option Machine := do
  let [⟨Bool.true,.array xs⟩] := m.stack | none
  let s ← readState ctx xs c.input c.owner
  let a := params c.input c.owner c.requested s
  ImpactArtifact.run ctx (environment a s c.outputs) d xs m.reads

variable {ctx : EvalContext} {state next last : LedgerState} {r : Roots}
  {bytes impact : ArtifactBytes.Bytes} {cs : List Call}

def amount (cs : List Call) := (cs.map fun c => c.input.amount.val).sum

/-- Each certificate uses the actual machine input, and the same witness
determines the circuit streams and the accumulated read trace. -/
inductive Certified (ctx : EvalContext) (hash : Hash) (base : Witness)
    (program : List Relation.Step) (d : ImpactBytes.Decoded) :
    Machine → List Call → Machine → Prop where
  | nil (m : Machine) : Certified ctx hash base program d m [] m
  | cons {xs ys : Ledger} {prior : List Cell} {c : Call} {cs : List Call}
      {s : CompleteWitness.State} {out : CompleteWitness.Result} {finish : Machine}
      (loaded : readState ctx xs c.input c.owner = some s)
      (ok : prepare ctx (params c.input c.owner c.requested s) = some out)
      (call : SourceArguments.check c.env (params c.input c.owner c.requested s) = Bool.true)
      (sat : FullCircuit.Satisfies ctx hash program
        (build (params c.input c.owner c.requested s) out base)
        (streams (params c.input c.owner c.requested s) out base))
      (caller : c.outputs.lookup "caller" = some (.bytes 32 s.d.caller))
      (action : applyCall ctx d (start xs prior) c = some (start ys
        (SourceImpact.trace s c.owner (build (params c.input c.owner c.requested s) out base).native prior)))
      (rest : Certified ctx hash base program d (start ys
        (SourceImpact.trace s c.owner (build (params c.input c.owner c.requested s) out base).native prior))
        cs finish) :
      Certified ctx hash base program d (start xs prior) (c :: cs) finish

private theorem debit {c : Call} {s : CompleteWitness.State} {successor : Roots}
    (modulus : ctx.modulus = Field.modulus)
    (encoded : encodeState state = some r)
    (loaded : readState ctx r.ledger c.input c.owner = some s)
    (call : SourceArguments.check c.env (params c.input c.owner c.requested s) = Bool.true)
    (source : burnFromEntry.run ctx c.env state = .ok (c.outputs,next))
    (after : encodeState next = some successor) :
    r.supply.val = successor.supply.val + c.input.amount.val := by
  obtain ⟨_,fits,supply,_⟩ := SourceRun.source_bounds modulus encoded loaded call source
  have pre := (SourceEncoding.sound encoded).nativeSupply
  have same := Option.some.inj (pre.symm.trans (CompleteWitness.read_sound loaded).supply)
  have post := (SourceEncoding.sound after).supply
  have written := (Value.uint.inj (Option.some.inj (post.symm.trans supply))).2
  rw [same,written,Nat.sub_add_cancel fits]

theorem replay (checked : CurveCircuit.check bytes = Bool.true)
    (plan : ImpactBytes.check impact = Bool.true)
    (modulus : ctx.modulus = Field.modulus)
    (encoded : encodeState state = some r) (calls : Calls ctx state cs last)
    (base : Witness) (hash : Hash) (prior : List Cell) :
    ∃ program raw d successor reads,
      Relation.decodeBytes bytes = .ok program ∧
      ArtifactBytes.parse impact = .ok raw ∧ ImpactBytes.decode raw = .ok d ∧
      encodeState last = some successor ∧
      cs.foldlM (applyCall ctx d) (start r.ledger prior) = some (start successor.ledger reads) ∧
      r.supply.val = successor.supply.val + amount cs ∧
      Certified ctx hash base program d (start r.ledger prior) cs (start successor.ledger reads) := by
  obtain ⟨program,_⟩ := NativeProgram.check_sound (CompleteWitness.program_check checked)
  obtain ⟨raw,d,parsed,decoded,_⟩ := ImpactBytes.sound plan
  refine ⟨NativeProgram.expected,raw,d,?_⟩
  induction calls generalizing r prior with
  | nil =>
    exact ⟨r,prior,program,parsed,decoded,encoded,rfl,by simp [amount],.nil _⟩
  | @cons state next last c cs source ready tail ih =>
    obtain ⟨s,out,loaded,ok,call⟩ := ready r encoded
    obtain ⟨sat,raw',d',mid,after,p,q,_,_,action,_,_,caller⟩ :=
      FullSuccessor.checked_execution checked modulus encoded loaded ok call source plan base hash prior
    cases Except.ok.inj (parsed.symm.trans p)
    cases Except.ok.inj (decoded.symm.trans q)
    let a := params c.input c.owner c.requested s
    let reads := SourceImpact.trace s c.owner (build a out base).native prior
    obtain ⟨finish,trace,_,_,_,final,executed,supply,certified⟩ := ih after reads
    have first : applyCall ctx d (start r.ledger prior) c = some (start mid.ledger reads) := by
      unfold applyCall start
      simp only [loaded,Option.bind_eq_bind,Option.bind_some]
      exact action
    refine ⟨finish,trace,program,parsed,decoded,final,?_,?_,?_⟩
    · rw [List.foldlM_cons,first]
      exact executed
    · rw [debit (c := c) modulus encoded loaded call source after,supply]
      simp only [amount,List.map_cons,List.sum_cons]
      omega
    · exact .cons loaded ok call sat caller first certified

end OpenZeppelinPort.ConfidentialTokenBurnFrom.ArtifactHistory
