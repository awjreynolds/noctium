import proofs.ConfidentialTokenBurnFromLedgerRecord

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.Randomizers

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness ValidDigest littleEndian preimage)
open ConfidentialTokenMintCreditCompleteness (low high maskScalar)
open ConfidentialTokenMintSeedCompleteness (unpack digest_preimage)
open ConfidentialTokenMintNativeSeed (prepend_atom)
open NativeDerivation (domain oh ol sh sl deriveRows spenderTag ownerTag memoTag)
open NativeOpening (wire)

structure Params where
  input : PrivateInputs.Inputs
  supply : DebitWitness.Amount
  digests : CallerWitness.Digests
  req : EpochWitness.Epoch
  seen : EpochWitness.Epoch
  presence : CounterSetup.Presence
  owner : List Nat
  record : RecordInputs.Record

def Params.build (a : Params) (base : Witness) :=
  RecordInputs.build a.input a.supply a.digests a.req a.seen a.presence a.owner a.record base

structure Ready (ctx : EvalContext) (a : Params) : Prop where
  digests : CallerWitness.Ready ctx a.input a.digests
  valid : ValidDigest a.owner
  record : RecordInputs.Ready ctx a.digests a.record

structure Assigned (a : Params) (w : Witness) : Prop where
  privateAt : PrivateTape.Assigned a.input w
  debit : DebitWitness.Bound a.input a.supply w
  caller : CallerWitness.Bound a.digests w
  epoch : EpochWitness.Bound a.req a.seen w
  setup : CounterSetup.Bound a.presence a.owner a.digests w
  record : RecordInputs.Bound a.record w

variable {a : Params} {ctx : EvalContext} {w : Witness} {bytes : ArtifactBytes.Bytes}

theorem assigned (checked : RecordCircuit.check bytes = Bool.true) (a : Params) (base : Witness) :
    Assigned a (a.build base) := by
  obtain ⟨_, setup, record⟩ := RecordCircuit.check_sound checked
  obtain ⟨_, epoch, flags⟩ := CounterSetup.check_sound setup
  obtain ⟨_, caller, counters⟩ := EpochWitness.check_sound epoch
  have separate := (CallerWitness.check_sound caller).2.2.1
  let r := RecordInputs.install a.record base
  let p := CounterSetup.install a.presence a.owner a.digests r
  let e := EpochWitness.install a.req a.seen p
  let c := CallerWitness.install a.digests e
  exact ⟨PrivateTape.assigned (PrivateInputs.installed a.input (DebitWitness.arithmetic a.input a.supply c)),
    DebitWitness.built a.input a.supply c, CallerWitness.built a.input a.supply a.digests e separate,
    EpochWitness.built a.input a.supply a.digests a.req a.seen p counters.1,
    CounterSetup.built a.input a.supply a.digests a.req a.seen a.presence a.owner r flags.1,
    RecordInputs.built a.input a.supply a.digests a.req a.seen a.presence a.owner a.record base record.1⟩

def message (a : Params) (label : String) :=
  a.input.randomness.toList.map UInt8.toNat ++ (domain label ++ (a.owner ++
    (a.digests.caller ++ littleEndian a.req.val 32)))

structure Hashes where
  spender : List Nat
  owner : List Nat
  memo : List Nat

def resolve (ctx : EvalContext) (a : Params) : Except String Hashes := do
  return ⟨← ctx.persistentHash32 (message a "spend_escrow_spender"),
    ← ctx.persistentHash32 (message a "spend_escrow_owner"),
    ← ctx.persistentHash32 (message a "spend_owner_memo")⟩

structure Valid (h : Hashes) : Prop where
  spender : ValidDigest h.spender
  owner : ValidDigest h.owner
  memo : ValidDigest h.memo

def names := ["%v222","%v223","%v226","%v227","%v230","%v231"]

def install (h : Hashes) (base : Witness) : Witness :=
  {base with
   native := fun n => match n with
     | "%v222" => scalar (low h.spender)
     | "%v223" => scalar (high h.spender)
     | "%v226" => scalar (low h.owner)
     | "%v227" => scalar (high h.owner)
     | "%v230" => scalar (low h.memo)
     | "%v231" => scalar (high h.memo)
     | _ => base.native n
   digest := fun n => match n with
     | "%v221" => h.spender
     | "%v225" => h.owner
     | "%v229" => h.memo
     | _ => base.digest n
   exponent := fun n => match n with
     | "%v224" => maskScalar h.spender
     | "%v228" => maskScalar h.owner
     | "%v232" => maskScalar h.memo
     | _ => base.exponent n}

structure Bound (w : Witness) (j : Nat) (bs : List Nat) : Prop where
  digest : w.digest (wire j) = bs
  lo : w.native (wire (j+1)) = scalar (low bs)
  hi : w.native (wire (j+2)) = scalar (high bs)
  scalarAt : w.exponent (wire (j+3)) = maskScalar bs

theorem built (a : Params) (h : Hashes) (base : Witness)
    (separate : ∀ n ∈ names, n ∉ PrivateInputs.nativeNames) :
    let w := a.build (install h base)
    Bound w 221 h.spender ∧ Bound w 225 h.owner ∧ Bound w 229 h.memo := by
  dsimp only
  unfold Params.build RecordInputs.build CounterSetup.build EpochWitness.build
    CallerWitness.build DebitWitness.build
  refine ⟨⟨rfl,?_,?_,rfl⟩,⟨rfl,?_,?_,rfl⟩,⟨rfl,?_,?_,rfl⟩⟩
  all_goals rw [PrivateInputs.frame (separate _ (by decide))]; rfl

variable {h : Hashes}

theorem resolved (ok : resolve ctx a = .ok h) :
    ctx.persistentHash32 (message a "spend_escrow_spender") = .ok h.spender ∧
    ctx.persistentHash32 (message a "spend_escrow_owner") = .ok h.owner ∧
    ctx.persistentHash32 (message a "spend_owner_memo") = .ok h.memo := by
  simp only [resolve, bind, Except.bind, pure, Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases Except.ok.inj ok
  exact ⟨by assumption, by assumption, by assumption⟩

theorem derive {j : Nat} {bs : List Nat} {label : String} {tag : Scalar}
    (ready : Ready ctx a) (b : Assigned a w) (out : Bound w j bs)
    (hashed : ctx.persistentHash32 (message a label) = .ok bs) (valid : ValidDigest bs)
    (padded : preimage [.bytes32] [zero,tag] = some (domain label)) (hash : Hash) :
    ∀ row ∈ deriveRows tag j, Relation.Holds ctx hash w row := by
  have keys := b.setup
  simp only [CounterSetup.Bound, CounterSetup.fields, List.forall_mem_cons] at keys
  obtain ⟨x,y,_⟩ := keys
  have owner : preimage [.bytes32] [w.native oh, w.native ol] = some a.owner := by
    rw [x,y]; exact digest_preimage ready.valid
  have caller : preimage [.bytes32] [w.native sh, w.native sl] = some a.digests.caller := by
    have eq : [w.native sh, w.native sl] = CallerBinding.limbs a.digests.caller :=
      CallerBinding.wires b.caller
    rw [eq]; exact digest_preimage ready.digests.validCaller
  have epoch : preimage [.bytes32] [w.native "%v160", w.native "%v159"] =
      some (littleEndian a.req.val 32) := by
    have packed := (EpochWitness.encoding (ctx := ctx) (hash := hash) b.epoch)
      _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have eq := ConfidentialTokenMintNativeMeaning.digest_roundtrip (ctx := ctx) (hash := hash) packed
    rw [b.epoch.digest] at eq
    exact eq
  have bytesAt := prepend_atom (PrivateTape.packed b.privateAt.randomness ctx hash)
    (prepend_atom padded (prepend_atom owner (prepend_atom caller epoch)))
  simp only [deriveRows, List.forall_mem_cons, List.not_mem_nil, false_implies]
  refine ⟨⟨_, bytesAt, hashed.trans (congrArg Except.ok out.digest.symm), out.digest.symm ▸ valid⟩,
    ?_, ?_, fun _ => trivial⟩
  · simp only [Relation.Holds, ConfidentialTokenMintNativeMeaning.Holds, out.digest, out.lo, out.hi]
    exact ⟨valid, unpack valid⟩
  · change (w.exponent (wire (j+3))).val = (w.native (wire (j+1))).val % Jubjub.scalarOrder
    have small := (ConfidentialTokenMintInputCompleteness.packed valid).1
    rw [out.scalarAt, out.lo, low, scalar_no_wrap _ (Nat.lt_trans small (by decide))]
    rfl

def indices := List.range' 443 9
def covered := RecordCircuit.covered ++ indices

abbrev Layout :=
  (∀ n ∈ names, n ∉ PrivateInputs.nativeNames) ∧
  FullCircuit.pick NativeProgram.expected indices =
    deriveRows spenderTag 221 ++ deriveRows ownerTag 225 ++ deriveRows memoTag 229

def check (bytes : ArtifactBytes.Bytes) : _root_.Bool :=
  RecordCircuit.check bytes && decide Layout

theorem check_sound (checked : check bytes = Bool.true) :
    Relation.decodeBytes bytes = .ok NativeProgram.expected ∧
    RecordCircuit.check bytes = Bool.true ∧ Layout := by
  obtain ⟨part, matchesRows⟩ := Bool.and_eq_true_iff.mp checked
  exact ⟨(RecordCircuit.check_sound part).1, part, of_decide_eq_true matchesRows⟩

def Fits (a : Params) : Prop :=
  a.input.amount.val ≤ a.input.balance.val ∧ a.input.amount.val ≤ a.supply.val ∧ a.seen = a.req

theorem construct_iff (checked : check bytes = Bool.true) (ready : Ready ctx a)
    (ok : resolve ctx a = .ok h) (valid : Valid h) (base : Witness) (hash : Hash) :
    let w := a.build (install h base)
    (∀ row ∈ FullCircuit.pick NativeProgram.expected covered, Relation.Holds ctx hash w row) ↔
    Fits a := by
  obtain ⟨_, previous, separate, matched⟩ := check_sound checked
  have old := (RecordCircuit.construct_iff previous ready.digests ready.record ready.valid
    a.supply a.req a.seen a.presence (install h base) hash).2
  have b := assigned previous a (install h base)
  obtain ⟨sp,ow,me⟩ := built a h base separate
  obtain ⟨s,o,m⟩ := resolved ok
  dsimp only
  rw [covered, FullCircuit.pick, List.filterMap_append, List.forall_mem_append]
  refine ⟨fun holds => old.mp holds.1, fun fits => ⟨old.mpr fits, ?_⟩⟩
  change ∀ row ∈ FullCircuit.pick NativeProgram.expected indices, _
  rw [matched, List.forall_mem_append, List.forall_mem_append]
  exact ⟨⟨derive ready b sp s valid.spender (by rfl) hash,
    derive ready b ow o valid.owner (by rfl) hash⟩, derive ready b me m valid.memo (by rfl) hash⟩

#eval show IO Unit from do
  let some dir ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR" | throw <| IO.userError "missing fixture"
  let file := dir ++ "/OpenZeppelinPort.ConfidentialToken.burnFrom.zkir"
  unless check (← IO.FS.readBinFile file).data.toList do throw <| IO.userError "wrong randomizer slice"
  unless covered.eraseDups.length == 624 do throw <| IO.userError "unexpected randomizer coverage"

end OpenZeppelinPort.ConfidentialTokenBurnFrom.Randomizers
