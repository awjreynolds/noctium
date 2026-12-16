import proofs.ConfidentialTokenBurnFromFullCircuit
import proofs.ConfidentialTokenTransferConservation

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.NativeOpening

open Noctium Verification NativeRelation
open ConfidentialTokenTransferConservation (TransferJubjubModel)
open ConfidentialTokenMintNativeMeaning (Witness)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation (Step)
open NativeEscrow (balance remainder)
open NativeSupply (debit negative)

def wire (i : Nat) := "%v" ++ toString i

def opening (a b amount : String) (i : Nat) : List Step :=
  [.shared (.scalar (.bits (.reference amount) 128)),
   .shared (.pointMul a "%v141" (wire i)),
   .pointNeg (wire i) (wire (i+1)),
   .shared (.pointAdd b (wire (i+1)) (wire (i+2))),
   .shared (.scalarFromNative (.reference amount) (wire (i+3))),
   .shared (.mulGenerator (wire (i+3)) (wire (i+4))),
   .pointTest (wire (i+2)) (wire (i+4)) (wire (i+5)),
   .shared (.scalar (.testEq (.reference (wire (i+5))) (.immediate one) (wire (i+6)))),
   .shared (.scalar (.assert (.reference (wire (i+6)))))]

abbrev Layout (steps : List Step) : Prop :=
  FullCircuit.pick steps (List.range' 367 9) = opening "%v3" "%v6" balance 147 ∧
  FullCircuit.pick steps (378 :: List.range' 473 8) = opening "%v235" "%v239" remainder 257

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {G : Type}
  {steps : List Step} {streams : InputStreams}

theorem decrypt (model : TransferJubjubModel ctx G) (a b amount : String) (i : Nat)
    (holds : ∀ row ∈ opening a b amount i, Relation.Holds ctx hash w row) :
    model.base.decrypt (w.exponent "%v141").val (w.point a) (w.point b) =
      model.base.encode (w.native amount).val := by
  simp only [opening, List.forall_mem_cons, List.not_mem_nil, false_implies] at holds
  obtain ⟨width, mul, neg, add, cast, gen, eq, test, final, _⟩ := holds
  have small : (w.native amount).val < Jubjub.scalarOrder :=
    Nat.lt_trans (show (w.native amount).val < 2 ^ 128 from width) (by decide)
  have same := test_eq_assert_sound (w.native (wire (i+5))) one (w.native (wire (i+6))) test final
  have point : w.point (wire (i+2)) = w.point (wire (i+4)) := by
    apply Classical.byContradiction
    intro h
    have e := eq.2.2
    rw [same] at e
    simp [h, bit, Ne.symm zero_ne_one] at e
  have k : (w.exponent (wire (i+3))).val = (w.native amount).val :=
    Eq.trans cast (Nat.mod_eq_of_lt small)
  have g := gen.1
  rw [k] at g
  unfold ConfidentialTokenMintSupply.MintJubjubModel.decrypt ConfidentialTokenMintSupply.MintJubjubModel.encode
  rw [← model.base.generatorMul small g, ← point, model.base.pointAdd add.2.2.1,
    model.pointNeg neg.2.1, model.base.pointMul (w.exponent "%v141").isLt mul.2.1]

private theorem constraints (sat : FullCircuit.Satisfies ctx hash steps w streams)
    {indices : List Nat} {rows : List Step} (selected : FullCircuit.pick steps indices = rows) :
    ∀ row ∈ rows, Relation.Holds ctx hash w row := by
  intro row mem
  rw [← selected] at mem
  obtain ⟨_, _, atRow⟩ := List.mem_filterMap.mp mem
  exact sat.constraints row (List.mem_of_getElem? atRow)

/-- The same circuit secret opens both spender ciphertexts. The private
balance and public supply decrease by the same bounded amount. -/
theorem debit_agreement (model : TransferJubjubModel ctx G)
    (full : FullCircuit.Layout steps) (layout : Layout steps)
    (sat : FullCircuit.Satisfies ctx hash steps w streams) :
    let n := (w.native balance).val
    let cost := (w.native debit).val
    let secret := (w.exponent "%v141").val
    cost ≤ n ∧ cost ≤ (w.native NativeSupply.current).val ∧
    model.base.decrypt secret (w.point "%v3") (w.point "%v6") = model.base.encode n ∧
    model.base.decrypt secret (w.point "%v235") (w.point "%v239") = model.base.encode (n - cost) ∧
    (w.native NativeSupply.result).val = (w.native NativeSupply.current).val - cost := by
  have p := FullCircuit.derive full sat
  have supply := p.supply.bind (Streams.slices p.bound).2.2.2.2
  obtain ⟨enough, _, result⟩ := NativeSupply.exact_debit supply
  have producers := p.producers
  simp only [NativeEscrow.producers, List.forall_mem_cons] at producers
  obtain ⟨initial, added, final, _⟩ := producers
  have width := supply.instructions (.bits (.reference debit) 128) (by simp [NativeSupply.fragment])
  have neg := supply.instructions (.neg (.reference debit) negative) (by simp [NativeSupply.fragment])
  obtain ⟨fits, _, rest⟩ := NativeSupply.bounded_debit (cost := w.native debit)
    (initialValue := w.native balance) (negValue := w.native negative)
    (after := w.native remainder) width initial final neg added
  have old := decrypt model _ _ _ _ (constraints sat layout.1)
  have next := decrypt model _ _ _ _ (constraints sat layout.2)
  rw [rest, scalar_no_wrap _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (w.native balance).isLt)] at next
  refine ⟨fits, enough, old, next, ?_⟩
  rw [result, scalar_no_wrap _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (w.native NativeSupply.current).isLt)]

def check (bytes : ArtifactBytes.Bytes) : _root_.Bool :=
  match Relation.decodeBytes bytes with
  | .ok rows => decide (FullCircuit.Layout rows ∧ Layout rows)
  | .error _ => Bool.false

theorem check_sound {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true) :
    ∃ steps, Relation.decodeBytes bytes = .ok steps ∧ FullCircuit.Layout steps ∧ Layout steps := by
  unfold check at checked
  split at checked
  · exact ⟨_, by assumption, of_decide_eq_true checked⟩
  · contradiction

#eval show IO Unit from do
  let some dir ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR" | throw <| IO.userError "missing fixture"
  let file := dir ++ "/OpenZeppelinPort.ConfidentialToken.burnFrom.zkir"
  let bytes := (← IO.FS.readBinFile file).data.toList
  unless check bytes do throw <| IO.userError "wrong burnFrom opening layout"
  let json ← IO.ofExcept (ArtifactBytes.parseWithLimit (96 * 1024) bytes)
  let root ← IO.ofExcept json.getObj?
  let rows ← IO.ofExcept (NativeRelationJson.arrayField json "instructions")
  for (i, key, v) in [(368, "a", "%v6"), (373, "b", "%v149"), (473, "scalar", "%v224"),
      (476, "native", balance), (478, "b", "%v259")] do
    let some row := rows[i]? | throw <| IO.userError "missing opening target"
    let obj ← IO.ofExcept row.getObj?
    let changed := rows.set! i (.obj (obj.insert key (.str v)))
    let decoded ← IO.ofExcept (Relation.decode (.obj (root.insert "instructions" (.arr changed))))
    unless decide (FullCircuit.Layout decoded) do throw <| IO.userError "mutation altered ledger layout"
    if decide (Layout decoded) then throw <| IO.userError s!"accepted opening drift at {i}"

end OpenZeppelinPort.ConfidentialTokenBurnFrom.NativeOpening
