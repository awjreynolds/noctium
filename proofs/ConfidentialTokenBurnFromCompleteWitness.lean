import proofs.ConfidentialTokenBurnFromCurveCircuit

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.CompleteWitness

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine (Ledger)
open ConfidentialTokenMintNativeMeaning (Witness ValidDigest)
open ConfidentialTokenMintCreditCompleteness (maskScalar)
open RecordInputs (Pair point)
open CurveWitness (Curve Memo validPoint)
open Randomizers (Params Hashes)
open PrivateInputs (Inputs)
open EpochWitness (Epoch)

def digest (bs : List Nat) : _root_.Bool :=
  bs.length == 32 && bs.all (· < 256)

theorem digest_iff : digest bs = Bool.true ↔ ValidDigest bs := by
  simp [digest, ValidDigest]

def returns (r : Except String (Nat × Nat)) (p : Pair) : _root_.Bool :=
  match r with
  | .ok q => q == point p
  | .error _ => Bool.false

theorem returns_iff : returns r p = Bool.true ↔ r = .ok (point p) := by
  cases r <;> simp [returns]

def good (ctx : EvalContext) (p : Pair) : _root_.Bool :=
  returns (ctx.jubjub.fromCoordinates p.1.val p.2.val) p && validPoint ctx (point p)

def keys (ctx : EvalContext) (d : CallerWitness.Digests) (r : RecordInputs.Record) : _root_.Bool :=
  good ctx r.ownerKey && good ctx r.s1 && good ctx r.s2 && good ctx r.o1 && good ctx r.o2 &&
  returns (ctx.jubjub.mulGenerator (maskScalar d.opening).val) r.spenderKey &&
  validPoint ctx (point r.spenderKey)

theorem keys_iff : keys ctx d r = Bool.true ↔ RecordInputs.Ready ctx d r := by
  simp only [keys, good, Bool.and_eq_true, returns_iff, CurveWitness.valid_iff]
  exact ⟨fun ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,e⟩,f⟩,g⟩,h⟩ => ⟨a,b,c,e,f,g,h⟩,
    fun x => ⟨⟨⟨⟨⟨⟨x.ownerKey,x.s1⟩,x.s2⟩,x.o1⟩,x.o2⟩,x.key⟩,x.valid⟩⟩

structure State where
  d : CallerWitness.Digests
  supply : DebitWitness.Amount
  epochData : LedgerCounter.Snapshot
  record : LedgerRecord.Read

def params (i : Inputs) (owner : List Nat) (req : Epoch) (s : State) : Params :=
  ⟨i, s.supply, s.d, req, s.epochData.next, CounterSetup.presence s.epochData.previous s.d.caller,
    owner, s.record.data⟩

def readState (ctx : EvalContext) (xs : Ledger) (i : Inputs) (owner : List Nat) : Option State := do
  let d ← (CallerWitness.resolve ctx i).toOption
  let supply ← LedgerCounter.readSupply xs
  let epochData ← LedgerCounter.resolve xs owner d.caller
  let record ← LedgerRecord.resolve xs owner d.caller
  if digest owner && keys ctx d record.data then some ⟨d, supply, epochData, record⟩ else none

structure Source (ctx : EvalContext) (xs : Ledger) (i : Inputs) (owner : List Nat) (s : State) : Prop where
  identity : CallerWitness.Ready ctx i s.d
  supply : LedgerCounter.readSupply xs = some s.supply
  epochData : LedgerCounter.resolve xs owner s.d.caller = some s.epochData
  record : LedgerRecord.resolve xs owner s.d.caller = some s.record
  valid : ValidDigest owner
  points : RecordInputs.Ready ctx s.d s.record.data

private theorem bindSome {α β : Type} {v : Option α} {f : α → Option β} {b : β}
    (ok : v.bind f = some b) : ∃ x, v = some x ∧ f x = some b := by
  cases v with
  | none => contradiction
  | some x => exact ⟨x,rfl,ok⟩

private theorem fromOption {α : Type} {x : Except String α} {a : α}
    (ok : x.toOption = some a) : x = .ok a := by
  cases x <;> simp_all [Except.toOption]

variable {ctx : EvalContext} {xs : Ledger} {i : Inputs} {owner : List Nat} {s : State}

theorem read_sound (ok : readState ctx xs i owner = some s) : Source ctx xs i owner s := by
  unfold readState at ok
  obtain ⟨_, d, ok⟩ := bindSome ok
  obtain ⟨_, supply, ok⟩ := bindSome ok
  obtain ⟨_, epochData, ok⟩ := bindSome ok
  obtain ⟨_, record, ok⟩ := bindSome ok
  split at ok <;> try contradiction
  rename_i valid
  cases Option.some.inj ok
  obtain ⟨addr, pts⟩ := Bool.and_eq_true_iff.mp valid
  exact ⟨CallerWitness.resolve_iff.mp (fromOption d), supply, epochData, record,
    digest_iff.mp addr, keys_iff.mp pts⟩

structure Result where
  hashes : Hashes
  curve : Curve
  memo : Memo

def prepare (ctx : EvalContext) (a : Params) : Option Result := do
  let h ← (Randomizers.resolve ctx a).toOption
  let c ← (CurveWitness.compute ctx a h).toOption
  let m ← (CurveWitness.memo ctx c).toOption
  if digest h.spender && digest h.owner && digest h.memo &&
      CurveWitness.validate ctx c && digest m.first && digest m.mask then some ⟨h,c,m⟩ else none

variable {a : Params} {r : Result} {bytes : ArtifactBytes.Bytes} {req : Epoch}

theorem prepared (ok : prepare ctx a = some r) :
    Randomizers.resolve ctx a = .ok r.hashes ∧ Randomizers.Valid r.hashes ∧
    CurveWitness.Ready ctx a r.hashes r.curve r.memo := by
  unfold prepare at ok
  obtain ⟨_, hashes, ok⟩ := bindSome ok
  obtain ⟨_, curve, ok⟩ := bindSome ok
  obtain ⟨_, memo, ok⟩ := bindSome ok
  split at ok <;> try contradiction
  rename_i valid
  cases Option.some.inj ok
  simp only [Bool.and_eq_true, digest_iff] at valid
  obtain ⟨⟨⟨⟨⟨sp, ow⟩, me⟩, points⟩, first⟩, mask⟩ := valid
  exact ⟨fromOption hashes, ⟨sp,ow,me⟩, fromOption curve, points, fromOption memo, first, mask⟩

def build (a : Params) (r : Result) (base : Witness) :=
  CurveWitness.build a r.hashes r.curve r.memo base

def streams (a : Params) (r : Result) (base : Witness) :=
  CurveCircuit.streams a r.hashes r.curve r.memo base

theorem ledger_iff (check : CurveCircuit.check bytes = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (loaded : readState ctx xs i owner = some s)
    (ok : prepare ctx (params i owner req s) = some r) (base : Witness) (hash : Hash) :
    let args := params i owner req s
    FullCircuit.Satisfies ctx hash NativeProgram.expected (build args r base) (streams args r base) ↔
      i.amount.val ≤ i.balance.val ∧ i.amount.val ≤ s.supply.val ∧
      req.val = s.epochData.prior.getD 0 + 1 := by
  have src := read_sound loaded
  have next := (LedgerCounter.resolve_iff.mp src.epochData).next
  obtain ⟨hashes,valid,curve⟩ := prepared ok
  have ready : Randomizers.Ready ctx (params i owner req s) :=
    ⟨src.identity, src.valid, src.points⟩
  refine (CurveCircuit.construct_iff check modulus ready hashes valid curve base hash).trans ?_
  change (_ ∧ _ ∧ s.epochData.next = req) ↔ _
  rw [← next, Fin.ext_iff, eq_comm (a := s.epochData.next.val)]
  rfl

theorem program_check (checked : CurveCircuit.check bytes = Bool.true) :
    NativeProgram.check bytes = Bool.true :=
  (Bool.and_eq_true_iff.mp (CurveCircuit.tape_checked checked)).1

open ConfidentialTokenMintImpactMachine (Node bitCell)

-- A small additive test double exercises the constructor and its failure paths.
-- Native group correspondence is a separate obligation.
#eval show IO Unit from do
  let spender := List.replicate 32 0
  let owner := List.range 32
  let oracle : JubjubOracle :=
    { pointValid := fun _ => .ok ()
      fromCoordinates := fun x y => .ok (x,y)
      mulGenerator := fun k => .ok (k % 101,0)
      mul := fun p k => .ok (p.1 * k % 101,0)
      add := fun p q => .ok ((p.1 + q.1) % 101,0)
      neg := fun p => .ok ((101 - p.1) % 101,0) }
  let ctx : EvalContext :=
    { modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused",
      persistentHash32 := fun _ => .ok spender, jubjub := oracle }
  let z : PrivateInputs.Octets := Vector.replicate 32 0
  let i : Inputs := ⟨3,z,z,7,z⟩
  let registered := fun p => Node.map [(owner, LedgerRecord.key (one,zero)), (spender,LedgerRecord.key p)]
  let leaf := Node.cell (.record .escrow ([0,0,7,0,0,0,7,0,0,0,0].map scalar))
  let xs : Ledger := [registered (zero,zero),.null,.null,.null,.null,.cell (bitCell Bool.true),
    .cell (.scalar (NativeState.sized 16 (scalar 9))), .map [(owner,.map [(spender,leaf)])],.map []]
  let some s ← pure (readState ctx xs i owner) | throw <| IO.userError "failed ledger read"
  let a := params i owner 1 s
  let some r ← pure (prepare ctx a) | throw <| IO.userError "failed witness construction"
  unless s.supply.val == 9 && s.epochData.next.val == 1 && r.curve.nextPlain == (4,0) do
    throw <| IO.userError "wrong ledger values or balance"
  for bad in [readState ctx (xs.set 0 (registered (one,zero))) i owner,
      readState ctx xs i owner.tail, readState ctx (xs.set 8 .null) i owner,
      readState {ctx with jubjub := {oracle with fromCoordinates := fun _ _ => .error "bad"}} xs i owner] do
    if bad.isSome then throw <| IO.userError "invalid input accepted"
  let wrong := fun (k : Nat) => if k == 4 then Except.ok (5,0) else oracle.mulGenerator k
  for bad in [prepare ctx {a with input := {i with balance := 8}},
      prepare {ctx with persistentHash32 := fun _ => .ok [256]} a,
      prepare {ctx with jubjub := {oracle with neg := fun _ => .error "bad"}} a,
      prepare {ctx with jubjub := {oracle with pointValid := fun _ => .error "bad"}} a,
      prepare {ctx with jubjub := {oracle with mulGenerator := wrong}} a] do
    if bad.isSome then throw <| IO.userError "invalid curve or digest accepted"

open ConfidentialTokenTransferConservation (TransferJubjubModel)

theorem debit {G : Type} (model : TransferJubjubModel ctx G)
    (checked : CurveCircuit.check bytes = Bool.true) (modulus : ctx.modulus = Field.modulus)
    (loaded : readState ctx xs i owner = some s)
    (ok : prepare ctx (params i owner req s) = some r) (base : Witness) (hash : Hash)
    (funds : i.amount.val ≤ i.balance.val) (supply : i.amount.val ≤ s.supply.val)
    (epoch : req.val = s.epochData.prior.getD 0 + 1) (secret : Nat) :
    let w := build (params i owner req s) r base
    model.base.point ((w.native Registration.ox).val, (w.native Registration.oy).val) =
      model.base.encode secret →
    model.base.decrypt secret (NativeRecord.coords w "%input_oldEscrow_ownerCtC1")
      (NativeRecord.coords w "%input_oldEscrow_ownerCtC2") =
      model.base.decrypt (w.exponent "%v141").val (NativeRecord.coords w "%input_oldEscrow_spenderCtC1")
        (NativeRecord.coords w "%input_oldEscrow_spenderCtC2") →
    model.base.decrypt secret (w.point "%v242") (w.point "%v246") =
      model.base.encode (i.balance.val - i.amount.val) ∧
    model.base.decrypt (w.exponent "%v141").val (w.point "%v235") (w.point "%v239") =
      model.base.encode (i.balance.val - i.amount.val) ∧
    (w.native NativeSupply.result).val = s.supply.val - i.amount.val := by
  intro w key previous
  have sat := (ledger_iff checked modulus loaded ok base hash).mpr ⟨funds,supply,epoch⟩
  have burn := NativeProgram.checked_burn model (program_check checked)
    (CurveCircuit.check_sound checked).1 sat secret key previous
  let a := params i owner req s
  have record := (Randomizers.check_sound (CurveCircuit.check_sound checked).2.1).2.1
  have b : DebitWitness.Bound i s.supply w :=
    (Randomizers.assigned record a
      (Randomizers.install r.hashes (CurveWitness.install a r.curve r.memo base))).debit
  have result := burn.2.2.2.2
  change model.base.decrypt secret (w.point "%v242") (w.point "%v246") =
      model.base.encode ((w.native NativeEscrow.balance).val - (w.native NativeSupply.debit).val) ∧
      _ ∧ _ at result
  simpa only [w, b.balanceAt, b.amountAt, b.supplyAt] using result

end OpenZeppelinPort.ConfidentialTokenBurnFrom.CompleteWitness
