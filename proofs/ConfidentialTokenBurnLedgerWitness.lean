import proofs.ConfidentialTokenBurnPrepare
import proofs.ConfidentialTokenBurnSuccessor

namespace OpenZeppelinPort.ConfidentialTokenBurn.LedgerWitness

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintNativeMeaning (Witness)
open ConfidentialTokenBurnFrom.FullCircuit (Satisfies)
open SourceState (Snapshot frame machine)
open PrivateTape (Inputs)
open Reads (Values)


def readRecord (s : Snapshot) (addr : List Nat) : Option Values := do
  let some (.cell (.record .jubjubKey [kx,ky])) := s.roots.keys.lookup addr | none
  let some (.cell (.record .spendable [a,b,c,d])) := s.balances.lookup addr | none
  return ⟨kx,ky,a,b,c,d⟩

variable {s : Snapshot} {addr : List Nat} {v : Values} {ctx : EvalContext}
  {state : LedgerState} {i : Inputs} {res : Prepare.Result}

theorem read_iff : readRecord s addr = some v ↔
    Reads.Ready (frame s.roots) s.roots.keys s.balances addr v.keyFields v.balance := by
  constructor
  · intro ok
    unfold readRecord at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    exact ⟨rfl, by assumption, by assumption⟩
  · intro h
    cases v
    unfold readRecord
    rw [h.registered, h.stored]
    rfl

structure Prepared where
  snapshot : Snapshot
  values : Values
  result : Prepare.Result

def prepare (ctx : EvalContext) (state : LedgerState) (i : Inputs) : Option Prepared := do
  let snap ← SourceState.prepare state
  let address ← Prepare.digest ctx (i.identity.toList.map UInt8.toNat)
  let values ← readRecord snap address
  let result ← Prepare.prepare ctx i values
  return ⟨snap,values,result⟩

theorem prepared {p : Prepared} (ok : prepare ctx state i = some p) :
    SourceState.prepare state = some p.snapshot ∧
    Reads.Ready (frame p.snapshot.roots) p.snapshot.roots.keys p.snapshot.balances
      p.result.address p.values.keyFields p.values.balance ∧
    Prepare.prepare ctx i p.values = some p.result := by
  simp only [prepare, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
  obtain ⟨snap, encoded, address, digest, values, found, result, answers, rfl⟩ := ok
  have same : address = result.address := Except.ok.inj
    ((Prepare.digest_iff.mp digest).1.symm.trans (Prepare.prepared answers).1.identityHash)
  subst address
  exact ⟨encoded, read_iff.mp found, answers⟩

def successor (s : Snapshot) (i : Inputs) (v : Values) (res : Prepare.Result) (reads : List Cell) :=
  Settlement.start (frame s.roots)
    (Settlement.replace s.balances res.address (Settlement.coordinates res.curve.first res.curve.second))
    (scalar (s.roots.supply.val - i.amount.val))
    (Reads.trace reads res.address v.keyFields v.balance ++
      [.scalar (NativeState.sized 16 (scalar s.roots.supply.val))])

theorem fields {c : CurveWitness.Curve} {w : Witness} (b : CurveWitness.Bound i v c w) :
    ReadCircuit.successor w.native = Settlement.coordinates c.first c.second := by
  have wires : ∀ pair ∈ CurveWitness.values v c, w.native pair.1 = pair.2 :=
    fun pair h => b.wires _ _ h
  simp only [CurveWitness.values, List.forall_mem_cons, List.not_mem_nil, false_implies] at wires
  obtain ⟨_,_,_,_,_,_,_,_,x,y,z,t,_⟩ := wires
  simp only [ReadCircuit.successor, Settlement.coordinates, x, y, z, t]

/-- Read the account from the encoded source state and run the checked plan
using the same constructed assignment as the decoded circuit. -/
theorem execute {plan circuit : ArtifactBytes.Bytes} {p : Prepared}
    (planOk : ImpactBytes.check plan = Bool.true)
    (checked : CompleteWitness.check circuit = Bool.true)
    (ok : prepare ctx state i = some p) (modulus : ctx.modulus = Field.modulus)
    (funds : i.amount.val ≤ i.balance.val) (available : i.amount.val ≤ p.snapshot.roots.supply.val)
    (base : Witness) (hash : Hash) (reads : List Cell) :
    let w := Prepare.build i p.snapshot.roots.supply p.values p.result base
    Circuit.decodeBytes circuit = .ok NativeProgram.expected ∧
    Satisfies ctx hash NativeProgram.expected w
      (CompleteWitness.streams i p.snapshot.roots.supply p.result.address p.values) ∧
    ImpactBytes.execute plan ctx (ReadCircuit.prepare w.native p.result.address)
      (machine p.snapshot reads) = some (successor p.snapshot i p.values p.result reads) := by
  obtain ⟨_, ready, preparedResult⟩ := prepared ok
  let supply := p.snapshot.roots.supply
  let result := p.result
  let w := Prepare.build i supply p.values result base
  obtain ⟨decoded, iffSat⟩ := Prepare.satisfies_iff checked preparedResult supply base hash
  have sat := iffSat.mpr ⟨modulus, funds, available⟩
  have layout : CompleteWitness.Layout := of_decide_eq_true (Bool.and_eq_true_iff.mp checked).2
  have b := CompleteWitness.record layout.1 i supply result.address result.hashes
    p.values result.curve base
  have old : w.native "%input_oldSupply" = scalar supply.val := by
    unfold w Prepare.build CompleteWitness.build CallerWitness.build DebitWitness.build
    rw [PrivateTape.frame (by decide +kernel)]
    rfl
  have total : w.native "%v252" = scalar (supply.val - i.amount.val) := by
    unfold w Prepare.build CompleteWitness.build CallerWitness.build DebitWitness.build
    rw [PrivateTape.frame (by decide +kernel)]
    rfl
  have caller : w.digest "%v69" = result.address := rfl
  have applied := ImpactBytes.run_iff (r := frame p.snapshot.roots)
    (keys := p.snapshot.roots.keys) (balances := p.snapshot.balances)
    planOk (CompleteWitness.program checked) decoded sat rfl reads
    (successor p.snapshot i p.values result reads)
  dsimp only at applied
  have stored : ReadCircuit.stored w.native = p.values := (ReadWitness.records b.reads).2
  have next : ReadCircuit.successor w.native = _ := fields b.curve
  simp only [w] at old total caller stored next
  rw [caller, stored, old, next, total] at applied
  refine ⟨decoded, sat, ?_⟩
  exact applied.mpr ⟨ready, rfl⟩

open ConfidentialTokenTransferLedger (spendableAt spendableCiphertext)
open ConfidentialTokenMintSupply (uint128Max)

/-- Source agreement still requires the successful source run to write the
same two points. Their canonical widths follow from curve preparation. -/
theorem source_match {p : Prepared} {env outputs : EvalEnv} {next : LedgerState}
    (ok : prepare ctx state i = some p) (modulus : ctx.modulus = Field.modulus)
    (account : env.lookup "accountId" = some (.bytes 32 p.result.address))
    (amount : env.lookup "value" = some (.uint uint128Max i.amount.val))
    (available : i.amount.val ≤ p.snapshot.roots.supply.val)
    (written : spendableAt next p.result.address = some (spendableCiphertext
      p.result.curve.first.1 p.result.curve.first.2 p.result.curve.second.1 p.result.curve.second.2))
    (success : burnEntry.run ctx env state = .ok (outputs, next)) (reads : List Cell) :
    ∃ t, SourceState.prepare next = some t ∧
      successor p.snapshot i p.values p.result reads =
        machine t (Reads.trace reads p.result.address p.values.keyFields p.values.balance ++
          [.scalar (NativeState.sized 16 (scalar p.snapshot.roots.supply.val))]) := by
  obtain ⟨snap, _, loaded⟩ := prepared ok
  obtain ⟨caller, _, _, curve⟩ := Prepare.prepared loaded
  have keyOK : byteKey p.result.address = Bool.true := by
    simpa only [byteKey, ConfidentialTokenMintNativeMeaning.ValidDigest, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]
      using caller.validAddress
  have points := (CurveWitness.validated curve.validated).1
  have first := points ("%v207", p.result.curve.first) (by simp [CurveWitness.points])
  have second := points ("%v211", p.result.curve.second) (by simp [CurveWitness.points])
  have good : SourceState.canonical p.result.curve.first p.result.curve.second :=
    ⟨first.1, first.2.1, second.1, second.2.1⟩
  obtain ⟨t, accepted, same, changed, debited⟩ :=
    (SourceState.successor_iff (p := p.result.curve.first) (q := p.result.curve.second)
      snap modulus account keyOK amount available written success).mpr good
  refine ⟨t, accepted, ?_⟩
  unfold machine
  rw [same, changed, debited]
  rfl

#eval show IO Unit from do
  let z := Vector.replicate 32 (0 : UInt8)
  let i : Inputs := ⟨2,z,Vector.replicate 32 7,12,Vector.replicate 32 9⟩
  let v : Values := ⟨scalar 2,zero,scalar 5,zero,scalar 22,zero⟩
  let address := List.range 32
  let ctx := Prepare.exampleContext i address
  let k := Value.bytes 32 address
  let pk := LedgerValue.composite (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
    [.native 2,.native 0]
  let ct := ConfidentialTokenTransferLedger.spendableCiphertext 5 0 22 0
  let ledger := fun keys balances => { ({} : LedgerState) with
    trees := [("encryptionKeys", .map keys), ("balances", .map balances), ("pending", .map []),
      ("memos", .map []), ("creditEpochs", .map []), ("escrow", .map []),
      ("escrowSpendEpochs", .map [])]
    cells := [("initialized", .bool Bool.true), ("totalSupply", .uint ConfidentialTokenMintSupply.uint128Max 17),
      ("name", .opaqueString "test"), ("symbol", .opaqueString "T"), ("decimals", .uint 255 2)] }
  let some p := prepare ctx (ledger [(k,pk)] [(k,ct)]) i
    | throw <| IO.userError "ledger witness preparation failed"
  unless decide (p.values = v) && p.snapshot.roots.supply.val == 17 &&
      p.result.address == address && p.result.curve.nextPlain == (10,0) do
    throw <| IO.userError "direct burn read a different record"
  let some dir ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR" | throw <| IO.userError "missing fixture"
  let bytes := (← IO.FS.readBinFile (dir ++ "/OpenZeppelinPort.ConfidentialToken.burn.impact.json")).data.toList
  let base : Witness := ⟨fun _ => one, fun _ => (1,2), fun _ => ⟨0, by decide⟩, fun _ => []⟩
  let w := Prepare.build i p.snapshot.roots.supply p.values p.result base
  let some actual := ImpactBytes.execute bytes ctx (ReadCircuit.prepare w.native address)
      (machine p.snapshot []) | throw <| IO.userError "constructed burn plan failed"
  let expected := successor p.snapshot i v p.result []
  let [⟨Bool.true, .array xs⟩] := actual.stack | throw <| IO.userError "wrong burn stack"
  let [⟨Bool.true, .array ys⟩] := expected.stack | throw <| IO.userError "wrong expected stack"
  unless xs.length == 12 && xs == ys && actual.reads == expected.reads && actual.reads.length == 10 do
    throw <| IO.userError "constructed burn successor or reads differ"
  let other := Value.bytes 32 address.reverse
  let wrong := ConfidentialTokenTransferLedger.spendableCiphertext 5 0 23 0
  for bad in [ledger [] [(k,ct)], ledger [(k,pk)] [], ledger [(other,pk)] [(k,ct)],
      ledger [(k,pk)] [(other,ct)], ledger [(k,pk)] [(k,wrong)]] do
    if (prepare ctx bad i).isSome then throw <| IO.userError "accepted mismatched ledger"
  IO.println "Direct burn read the source account and rejected five missing or mismatched records"

end OpenZeppelinPort.ConfidentialTokenBurn.LedgerWitness
