import proofs.ConfidentialTokenBurnFromNativeOpening

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.NativeRecord

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation (Step)
open NativeOpening (wire)

def coordinate (field : String) (value test : Nat) : List Step :=
  [.shared (.scalar (.testEq (.reference field) (.reference (wire value)) (wire test))),
   .shared (.scalar (.assert (.reference (wire test))))]

def pair (baseName : String) (i t : Nat) : List Step :=
  [.shared (.intoCoordinates (wire i) (wire (i+1)) (wire (i+2)))] ++
  coordinate (baseName ++ "X") (i+1) t ++ coordinate (baseName ++ "Y") (i+2) (t+1)

def coords (w : Witness) (baseName : String) : Nat × Nat :=
  ((w.native (baseName ++ "X")).val, (w.native (baseName ++ "Y")).val)

def pointRows : List Step :=
  [.shared (.mulGenerator "%v141" "%v142"),
   .shared (.intoCoordinates "%v142" "%v264" "%v265"),
   .shared (.intoCoordinates "%v0" "%v1" "%v2")]

abbrev Layout (steps : List Step) : Prop :=
  FullCircuit.pick steps [361,481,13] = pointRows ∧
  FullCircuit.pick steps (19 :: List.range' 539 4) =
    pair "%input_oldEscrow_spenderCtC1" 3 286 ∧
  FullCircuit.pick steps (25 :: List.range' 543 4) =
    pair "%input_oldEscrow_spenderCtC2" 6 288 ∧
  FullCircuit.pick steps (31 :: List.range' 547 4) =
    pair "%input_oldEscrow_ownerCtC1" 9 290 ∧
  FullCircuit.pick steps (37 :: List.range' 551 4) =
    pair "%input_oldEscrow_ownerCtC2" 12 292

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {G : Type}
  {steps : List Step} {streams : InputStreams}

private theorem selected (sat : FullCircuit.Satisfies ctx hash steps w streams)
    {indices : List Nat} {rows : List Step} (picked : FullCircuit.pick steps indices = rows) :
    ∀ row ∈ rows, Relation.Holds ctx hash w row := by
  intro row mem
  rw [← picked] at mem
  obtain ⟨_, _, atRow⟩ := List.mem_filterMap.mp mem
  exact sat.constraints row (List.mem_of_getElem? atRow)

theorem bind_pair (baseName : String) (i t : Nat)
    (holds : ∀ row ∈ pair baseName i t, Relation.Holds ctx hash w row) :
    coords w baseName = w.point (wire i) := by
  simp only [pair, coordinate, List.cons_append, List.nil_append,
    List.forall_mem_cons, List.not_mem_nil, false_implies] at holds
  obtain ⟨p, x, ax, y, ay, _⟩ := holds
  have hx := test_eq_assert_sound (w.native (baseName ++ "X")) (w.native (wire (i+1)))
    (w.native (wire t)) x ax
  have hy := test_eq_assert_sound (w.native (baseName ++ "Y")) (w.native (wire (i+2)))
    (w.native (wire (t+1))) y ay
  unfold coords
  rw [hx, hy]
  exact p.2

open Registration (sx sy ox oy)
open ConfidentialTokenTransferConservation (TransferJubjubModel)

theorem registered_keys (full : FullCircuit.Layout steps) (layout : Layout steps)
    (sat : FullCircuit.Satisfies ctx hash steps w streams) :
    ctx.jubjub.mulGenerator (w.exponent "%v141").val =
      .ok ((w.native sx).val, (w.native sy).val) ∧
    ((w.native ox).val, (w.native oy).val) = w.point "%v0" := by
  have p := FullCircuit.derive full sat
  obtain ⟨_, _, _, x, y, u, v⟩ := Registration.required
    (Registration.bind_inputs p.bound p.registration)
  have rows := selected sat layout.1
  simp only [pointRows, List.forall_mem_cons, List.not_mem_nil, false_implies] at rows
  obtain ⟨gen, spender, owner, _⟩ := rows
  rw [x, y, u, v, spender.2]
  exact ⟨gen.1, owner.2⟩

theorem record_points (layout : Layout steps)
    (sat : FullCircuit.Satisfies ctx hash steps w streams) :
    ((EscrowRead.oldFields w.native).take 8).map Fin.val =
      [w.point "%v3", w.point "%v6", w.point "%v9", w.point "%v12"].flatMap
        (fun p => [p.1, p.2]) := by
  obtain ⟨_, a, b, c, d⟩ := layout
  have first := bind_pair _ _ _ (selected sat a)
  have second := bind_pair _ _ _ (selected sat b)
  have third := bind_pair _ _ _ (selected sat c)
  have fourth := bind_pair _ _ _ (selected sat d)
  change _ = [w.point (wire 3), w.point (wire 6), w.point (wire 9), w.point (wire 12)].flatMap
    (fun p => [p.1, p.2])
  rw [← first, ← second, ← third, ← fourth]
  rfl

theorem stored_debit (model : TransferJubjubModel ctx G)
    (full : FullCircuit.Layout steps) (openings : NativeOpening.Layout steps)
    (layout : Layout steps) (sat : FullCircuit.Satisfies ctx hash steps w streams) :
    let secret := (w.exponent "%v141").val
    let n := (w.native NativeEscrow.balance).val
    let cost := (w.native NativeSupply.debit).val
    ctx.jubjub.mulGenerator secret = .ok ((w.native sx).val, (w.native sy).val) ∧
    cost ≤ n ∧ cost ≤ (w.native NativeSupply.current).val ∧
    model.base.decrypt secret (coords w "%input_oldEscrow_spenderCtC1")
      (coords w "%input_oldEscrow_spenderCtC2") = model.base.encode n ∧
    model.base.decrypt secret (w.point "%v235") (w.point "%v239") = model.base.encode (n - cost) ∧
    (w.native NativeSupply.result).val = (w.native NativeSupply.current).val - cost := by
  have key := (registered_keys full layout sat).1
  have first := bind_pair _ _ _ (selected sat layout.2.1)
  have second := bind_pair _ _ _ (selected sat layout.2.2.1)
  rw [first, second]
  exact ⟨key, NativeOpening.debit_agreement model full openings sat⟩

def check (bytes : ArtifactBytes.Bytes) : _root_.Bool :=
  match Relation.decodeBytes bytes with
  | .ok rows => decide (FullCircuit.Layout rows ∧ NativeOpening.Layout rows ∧ Layout rows)
  | .error _ => Bool.false

theorem check_sound {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true) :
    ∃ steps, Relation.decodeBytes bytes = .ok steps ∧ FullCircuit.Layout steps ∧
      NativeOpening.Layout steps ∧ Layout steps := by
  unfold check at checked
  split at checked
  · exact ⟨_, by assumption, of_decide_eq_true checked⟩
  · contradiction

#eval show IO Unit from do
  let some dir ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR" | throw <| IO.userError "missing fixture"
  let file := dir ++ "/OpenZeppelinPort.ConfidentialToken.burnFrom.zkir"
  let bytes := (← IO.FS.readBinFile file).data.toList
  unless check bytes do throw <| IO.userError "wrong burnFrom record layout"
  let json ← IO.ofExcept (ArtifactBytes.parseWithLimit (96 * 1024) bytes)
  let root ← IO.ofExcept json.getObj?
  let rows ← IO.ofExcept (NativeRelationJson.arrayField json "instructions")
  for (i, key, v) in [(481, "point", "%v0"), (539, "b", "%v7"), (545, "b", "%v4"),
      (547, "b", "%v13"), (553, "b", "%v11")] do
    let some row := rows[i]? | throw <| IO.userError "missing record target"
    let obj ← IO.ofExcept row.getObj?
    let changed := rows.set! i (.obj (obj.insert key (.str v)))
    let decoded ← IO.ofExcept (Relation.decode (.obj (root.insert "instructions" (.arr changed))))
    unless decide (FullCircuit.Layout decoded ∧ NativeOpening.Layout decoded) do
      throw <| IO.userError "mutation altered opening or ledger layout"
    if decide (Layout decoded) then throw <| IO.userError s!"accepted record drift at {i}"

end OpenZeppelinPort.ConfidentialTokenBurnFrom.NativeRecord
