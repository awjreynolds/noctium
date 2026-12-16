import proofs.ConfidentialTokenBurnAdmission
import proofs.ConfidentialTokenBurnRecoverGuards
import proofs.ConfidentialTokenBurnRecoverValidation

namespace OpenZeppelinPort.ConfidentialTokenBurn.Reconstruct

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintNativeMeaning (Witness)
open ConfidentialTokenBurnFrom.Relation (Step)
open ConfidentialTokenBurnFrom.FullCircuit (Satisfies)
open PrivateTape (Inputs)
open RecoverCurve (curve)

variable {plan circuit : ArtifactBytes.Bytes} {ctx : EvalContext} {hash : Hash}
  {w : Witness} {steps : List Step} {streams : InputStreams}
  {s : SourceState.Snapshot} {reads : List Cell} {last : Machine}
  {state : LedgerState}

def result (w : Witness) : Prepare.Result :=
  ⟨History.caller w, ⟨w.digest "%v132", w.digest "%v201"⟩, curve w⟩

theorem prepared (checked : NativeProgram.check circuit = Bool.true)
    (decoded : Circuit.decodeBytes circuit = .ok steps)
    (sat : Satisfies ctx hash steps w streams) (i : Inputs)
    (amount : i.amount.val = History.cost w) (old : i.balance.val = (w.native "%input_$helper14").val)
    (owner : ctx.persistentHash32 (i.identity.toList.map UInt8.toNat) = .ok (History.caller w))
    (opening : i.opening.toList.map UInt8.toNat = Circuit.secret.bytes w)
    (seed : i.randomness.toList.map UInt8.toNat = Circuit.seed.bytes w) :
    Prepare.prepare ctx i (ReadCircuit.supplied w.native) = some (result w) := by
  obtain ⟨_,_,caller,_,_,derivation,openings,_⟩ := NativeProgram.matched checked decoded
  have addr := Prepare.digest_iff.mpr ⟨owner,(NativeCaller.binds_identity caller sat).2.1⟩
  obtain ⟨h1,h2,k,r⟩ := Admission.hashes derivation sat i opening seed
  obtain ⟨guard,key,first,second,a,b⟩ := RecoverGuards.ready checked decoded sat
  have remaining := (Admission.funded openings sat i amount old).2
  have compute := RecoverCurve.computed checked decoded sat i amount old remaining key first second
  have validated := RecoverValidation.validated checked decoded sat first second
  have ok := PrepareCurve.prepare_iff.mpr ⟨guard,⟨a,b,guard.validKey,compute,validated⟩⟩
  simp only [Prepare.prepare, bind, Option.bind, addr, h1, h2, ← k, ← r, ok, pure, result]

theorem successor (checked : NativeProgram.check circuit = Bool.true)
    (decoded : Circuit.decodeBytes circuit = .ok steps)
    (planOk : ImpactBytes.check plan = Bool.true)
    (sat : Satisfies ctx hash steps w streams)
    (ran : History.applyPlan plan ctx (SourceState.machine s reads) w = some last)
    (i : Inputs) (amount : i.amount.val = History.cost w) :
    last = LedgerWitness.successor s i (ReadCircuit.supplied w.native) (result w) reads := by
  obtain ⟨_,_,_,_,full,_,_,balance⟩ := NativeProgram.matched checked decoded
  have root : (SourceState.frame s.roots).keys = .map s.roots.keys := rfl
  have prior := (Admission.record checked decoded planOk sat ran).1
  unfold History.applyPlan ImpactBytes.execute SourceState.machine at ran
  rw [ImpactBytes.sound planOk, prior] at ran
  have same := ((NativeProgram.checked_execution checked decoded sat root reads last).mp ran).2
  obtain ⟨input,outRows⟩ := Circuit.projections full sat
  have total : w.native "%v252" = scalar ((History.prior w).val - History.cost w) :=
    (Settlement.exact_debit outRows).2.2
  unfold History.prior at prior total
  rw [(ReadCircuit.required input).2.2, Admission.writes balance sat, total, ← prior,
    scalar_no_wrap _ (Nat.lt_trans s.roots.supply.isLt (by decide)), ← amount] at same
  exact same

/-- The two tapes and the final machine belong to a single preparation
against the entering source ledger. No external witness or opening supplied. -/
def Prepared (ctx : EvalContext) (state : LedgerState) (s : SourceState.Snapshot)
    (streams : InputStreams) (reads : List Cell) (last : Machine) : Prop :=
  ∃ (i : Inputs) (v : Reads.Values) (res : Prepare.Result),
    LedgerWitness.prepare ctx state i = some ⟨s,v,res⟩ ∧
    i.amount.val ≤ i.balance.val ∧ i.amount.val ≤ s.roots.supply.val ∧
    streams = CompleteWitness.streams i s.roots.supply res.address v ∧
    last = LedgerWitness.successor s i v res reads

theorem invert (checked : NativeProgram.check circuit = Bool.true)
    (decoded : Circuit.decodeBytes circuit = .ok steps)
    (planOk : ImpactBytes.check plan = Bool.true)
    (snapshot : SourceState.prepare state = some s)
    (sat : Satisfies ctx hash steps w streams)
    (ran : History.applyPlan plan ctx (SourceState.machine s reads) w = some last) :
    Prepared ctx state s streams reads last := by
  obtain ⟨i,_,_,owner,amount,old,opening,seed,lookup,tape,pub⟩ :=
    Admission.recover checked decoded planOk sat ran
  have ready := prepared checked decoded sat i amount old owner opening seed
  obtain ⟨_,_,caller,_,full,_,openings,_⟩ := NativeProgram.matched checked decoded
  have addr := Prepare.digest_iff.mpr ⟨owner,(NativeCaller.binds_identity caller sat).2.1⟩
  have prior := (Admission.record checked decoded planOk sat ran).1
  have fits : History.cost w ≤ (History.prior w).val :=
    (Settlement.exact_debit (Circuit.projections full sat).2).1
  rw [← prior, scalar_no_wrap _ (Nat.lt_trans s.roots.supply.isLt (by decide)), ← amount] at fits
  refine ⟨i,ReadCircuit.supplied w.native,result w,?_,
    (Admission.funded openings sat i amount old).1, fits, ?_,
    successor checked decoded planOk sat ran i amount⟩
  · simp only [LedgerWitness.prepare, bind, Option.bind, snapshot, addr, lookup, ready, pure]
  · cases streams
    simp only [CompleteWitness.streams, result, InputStreams.mk.injEq]
    exact ⟨pub,tape⟩

/-- Exact relation between checked circuit plus plan and successful ledger
preparation. This is not the converse of source execution. -/
theorem iff_prepared (checked : CompleteWitness.check circuit = Bool.true)
    (decoded : Circuit.decodeBytes circuit = .ok steps)
    (planOk : ImpactBytes.check plan = Bool.true)
    (snapshot : SourceState.prepare state = some s)
    (modulus : ctx.modulus = Field.modulus) (hash : Hash) :
    (∃ w, Satisfies ctx hash steps w streams ∧
      History.applyPlan plan ctx (SourceState.machine s reads) w = some last) ↔
      Prepared ctx state s streams reads last := by
  constructor
  · rintro ⟨w,sat,ran⟩
    exact invert (CompleteWitness.program checked) decoded planOk snapshot sat ran
  · rintro ⟨i,v,res,loaded,enough,fits,rfl,rfl⟩
    let base : Witness := ⟨fun _ => zero,fun _ => (0,1),fun _ => ⟨0,by decide⟩,fun _ => []⟩
    obtain ⟨expected,sat,ran⟩ :=
      LedgerWitness.execute planOk checked loaded modulus enough fits base hash reads
    rw [Except.ok.inj (decoded.symm.trans expected)]
    exact ⟨Prepare.build i s.roots.supply v res base,sat,ran⟩

end OpenZeppelinPort.ConfidentialTokenBurn.Reconstruct
