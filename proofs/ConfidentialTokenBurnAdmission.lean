import proofs.ConfidentialTokenBurnPreflight
import proofs.ConfidentialTokenBurnRecover

namespace OpenZeppelinPort.ConfidentialTokenBurn.Admission

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintNativeMeaning (Witness)
open ConfidentialTokenBurnFrom.Relation (Step)
open ConfidentialTokenBurnFrom.FullCircuit (Satisfies)
open PrivateTape (Inputs)

variable {plan circuit : ArtifactBytes.Bytes} {ctx : EvalContext} {hash : Hash}
  {w : Witness} {steps : List Step} {streams : InputStreams}
  {s : SourceState.Snapshot} {reads : List Cell} {last : Machine}

theorem record (checked : NativeProgram.check circuit = Bool.true)
    (decoded : Circuit.decodeBytes circuit = .ok steps)
    (planOk : ImpactBytes.check plan = Bool.true)
    (sat : Satisfies ctx hash steps w streams)
    (ran : History.applyPlan plan ctx (SourceState.machine s reads) w = some last) :
    scalar s.roots.supply.val = History.prior w ∧
    LedgerWitness.readRecord s (History.caller w) = some (ReadCircuit.supplied w.native) := by
  have root : (SourceState.frame s.roots).keys = .map s.roots.keys := rfl
  have run := ran
  rw [History.concrete checked decoded planOk ⟨streams,sat⟩] at run
  have prior := (History.accepted root run).1
  refine ⟨prior,?_⟩
  unfold History.applyPlan ImpactBytes.execute SourceState.machine at ran
  rw [ImpactBytes.sound planOk, prior] at ran
  have matched := (NativeProgram.checked_execution checked decoded sat root reads last).mp ran
  obtain ⟨_,_,_,_,full,_⟩ := NativeProgram.matched checked decoded
  rw [← (ReadCircuit.required (Circuit.projections full sat).1).2.2]
  exact LedgerWitness.read_iff.mpr matched.1

def environment (addr : List Nat) (v : Reads.Values) (i : Inputs) : EvalEnv :=
  [("accountId", .bytes 32 addr), ("value", .uint ConfidentialTokenMintSupply.uint128Max i.amount.val),
   ("balanceC1X", .native v.a.val), ("balanceC1Y", .native v.b.val),
   ("balanceC2X", .native v.c.val), ("balanceC2Y", .native v.d.val),
   ("$helper6", .bytes 32 (i.identity.toList.map UInt8.toNat)),
   ("$helper8", .bytes 32 (i.opening.toList.map UInt8.toNat)),
   ("$helper10", .bytes 32 (i.randomness.toList.map UInt8.toNat)),
   ("$helper14", .uint (2^248-1) i.balance.val)]

private theorem roundtrip (x : ConfidentialTokenBurnFrom.PrivateInputs.Octets) :
    SourceInputs.octets (x.toList.map UInt8.toNat) = some x := by
  have small : ∀ n ∈ x.toList.map UInt8.toNat, n < 256 := by
    intro n h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact a.toNat_lt
  unfold SourceInputs.octets
  rw [dite_eq_left (by exact ⟨by simp,small⟩)]
  cases x
  simp [List.map_map, Function.comp_def, Vector.toList]

theorem decode (addr : List Nat) (v : Reads.Values) (i : Inputs) :
    SourceInputs.decode (environment addr v i) = some i := by
  simp [SourceInputs.decode, SourceInputs.fetch, environment, List.lookup_cons,
    i.amount.isLt, i.balance.isLt, roundtrip, bind, Option.bind, pure]

open NativeOpening (cost balance negative remainder debitRows)

theorem funded (layout : NativeOpening.Layout steps) (sat : Satisfies ctx hash steps w streams)
    (i : Inputs) (amount : i.amount.val = (w.native cost).val)
    (old : i.balance.val = (w.native balance).val) :
    i.amount.val ≤ i.balance.val ∧
    (w.native remainder).val = i.balance.val - i.amount.val := by
  have rows := ConfidentialTokenBurnFrom.NativeRecord.selected sat layout.1
  simp only [debitRows, List.forall_mem_cons, List.not_mem_nil, false_implies] at rows
  obtain ⟨_, negated, added, width, _⟩ := rows
  change w.native negative = scalar (Field.modulus - (w.native cost).val) at negated
  change w.native remainder = scalar ((w.native balance).val + (w.native negative).val) at added
  change (w.native remainder).val < 2 ^ 248 at width
  rw [amount,old]
  have result := NativeOpening.bounded_balance_debit (spent := w.native cost)
    (initialValue := w.native balance) (amount ▸ i.amount.isLt) (old ▸ i.balance.isLt)
    width negated added
  refine ⟨result.1,?_⟩
  rw [result.2]
  exact scalar_no_wrap _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (w.native balance).isLt)

theorem admitted (checked : NativeProgram.check circuit = Bool.true)
    (decoded : Circuit.decodeBytes circuit = .ok steps)
    (planOk : ImpactBytes.check plan = Bool.true)
    (sat : Satisfies ctx hash steps w streams)
    (ran : History.applyPlan plan ctx (SourceState.machine s reads) w = some last)
    (i : Inputs) (amount : i.amount.val = (w.native cost).val)
    (old : i.balance.val = (w.native balance).val) :
    let v := ReadCircuit.supplied w.native
    Preflight.check s (environment (History.caller w) v i) = Bool.true ∧
    streams.publicValues = ReadCircuit.publicTape (History.caller w) v
      (scalar s.roots.supply.val) := by
  obtain ⟨prior, lookup⟩ := record checked decoded planOk sat ran
  obtain ⟨_,_,caller,_,full,_,opening,_⟩ := NativeProgram.matched checked decoded
  have enough := (funded opening sat i amount old).1
  have fits : i.amount.val ≤ s.roots.supply.val := by
    have fits : (w.native cost).val ≤ (History.prior w).val :=
      (Settlement.exact_debit (Circuit.projections full sat).2).1
    rw [← prior, scalar_no_wrap _ (Nat.lt_trans s.roots.supply.isLt (by decide))] at fits
    exact amount.symm ▸ fits
  constructor
  · unfold Preflight.check
    rw [decode]
    simp [environment, Preflight.coordinate, Nat.not_lt.mpr fits, Nat.not_lt.mpr enough,
      List.lookup_cons, lookup]
  · rw [prior]
    exact (Circuit.transcript full sat (NativeCaller.binds_identity caller sat).2.2).2.2.1

/-- Invert a satisfying assignment and a successful plan against the same
entering snapshot. This recovers all ten source arguments, not circuit
execution or a claim about the implementation of a native oracle. -/
theorem recover (checked : NativeProgram.check circuit = Bool.true)
    (decoded : Circuit.decodeBytes circuit = .ok steps)
    (planOk : ImpactBytes.check plan = Bool.true)
    (sat : Satisfies ctx hash steps w streams)
    (ran : History.applyPlan plan ctx (SourceState.machine s reads) w = some last) :
    let addr := History.caller w
    let v := ReadCircuit.supplied w.native
    ∃ i : Inputs, SourceInputs.decode (environment addr v i) = some i ∧
      Preflight.check s (environment addr v i) = Bool.true ∧
      ctx.persistentHash32 (i.identity.toList.map UInt8.toNat) = .ok addr ∧
      i.amount.val = History.cost w ∧ i.balance.val = (w.native balance).val ∧
      i.opening.toList.map UInt8.toNat = Circuit.secret.bytes w ∧
      i.randomness.toList.map UInt8.toNat = Circuit.seed.bytes w ∧
      LedgerWitness.readRecord s addr = some v ∧
      streams.privateValues = PrivateTape.tape i ∧
      streams.publicValues = ReadCircuit.publicTape addr v (scalar s.roots.supply.val) := by
  obtain ⟨i,amount,old,owner,opening,seed,tape⟩ := Recover.private_inputs checked decoded sat
  obtain ⟨pass,pub⟩ := admitted checked decoded planOk sat ran i amount old
  refine ⟨i, decode _ _ _, pass, ?_, amount,old,opening,seed,
    (record checked decoded planOk sat ran).2,tape,pub⟩
  rw [owner]
  exact (NativeCaller.binds_identity (NativeProgram.matched checked decoded).2.2.1 sat).1

open ConfidentialTokenMintCreditCompleteness (maskScalar)

theorem hashes (layout : Derivation.Layout steps) (sat : Satisfies ctx hash steps w streams)
    (i : Inputs) (opening : i.opening.toList.map UInt8.toNat = Circuit.secret.bytes w)
    (seed : i.randomness.toList.map UInt8.toNat = Circuit.seed.bytes w) :
    Prepare.digest ctx (DigestWitness.secretMessage i) = some (w.digest "%v132") ∧
    Prepare.digest ctx (DigestWitness.seedMessage i) = some (w.digest "%v201") ∧
    w.exponent "%v135" = maskScalar (w.digest "%v132") ∧
    w.exponent "%v204" = maskScalar (w.digest "%v201") := by
  obtain ⟨sk, r⟩ := Derivation.scalars layout sat
  unfold DigestWitness.secretMessage DigestWitness.seedMessage
  rw [opening, seed]
  exact ⟨Prepare.digest_iff.mpr ⟨sk.1,sk.2.1⟩, Prepare.digest_iff.mpr ⟨r.1,r.2.1⟩,
    Fin.ext sk.2.2, Fin.ext r.2.2⟩

theorem writes (layout : Balance.Layout steps) (sat : Satisfies ctx hash steps w streams) :
    ReadCircuit.successor w.native = Settlement.coordinates (w.point "%v207") (w.point "%v211") := by
  have rows := ConfidentialTokenBurnFrom.NativeRecord.selected sat layout.2.1
  simp only [Balance.coordinates, List.forall_mem_cons, List.not_mem_nil, false_implies] at rows
  obtain ⟨_,_,a,b,_⟩ := rows
  have first : ((w.native "%v239").val, (w.native "%v240").val) = w.point "%v207" := a.2
  have second : ((w.native "%v241").val, (w.native "%v242").val) = w.point "%v211" := b.2
  have coord (x : Scalar) : scalar x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  rw [← first, ← second]
  simp only [Settlement.coordinates, ReadCircuit.successor, coord]

end OpenZeppelinPort.ConfidentialTokenBurn.Admission
