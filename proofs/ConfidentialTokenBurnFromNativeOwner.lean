import proofs.ConfidentialTokenBurnFromNativeRecord
import proofs.ConfidentialTokenBurnFromOwnerDebit

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.NativeOwner

open Noctium Verification NativeRelation
open ConfidentialTokenTransferConservation (TransferJubjubModel)
open ConfidentialTokenMintNativeMeaning (Witness)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation (Step)
open NativeSupply (debit)
open NativeRecord (coords selected)

def updates : List Step :=
  [.shared (.scalarFromNative (.reference debit) "%v156"),
   .shared (.mulGenerator "%v156" "%v157"),
   .shared (.mulGenerator "%v228" "%v240"),
   .pointNeg "%v240" "%v241",
   .shared (.pointAdd "%v9" "%v241" "%v242"),
   .shared (.pointMul "%v0" "%v228" "%v243"),
   .shared (.pointAdd "%v157" "%v243" "%v244"),
   .pointNeg "%v244" "%v245",
   .shared (.pointAdd "%v12" "%v245" "%v246")]

abbrev Layout (steps : List Step) : Prop :=
  FullCircuit.pick steps ([379,380] ++ List.range' 459 7) = updates

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {G : Type}
  {steps : List Step} {streams : InputStreams}

theorem owner_delta (model : TransferJubjubModel ctx G)
    (full : FullCircuit.Layout steps) (record : NativeRecord.Layout steps)
    (layout : Layout steps) (sat : FullCircuit.Satisfies ctx hash steps w streams)
    (secret : Nat)
    (key : model.base.point ((w.native Registration.ox).val, (w.native Registration.oy).val) =
      model.base.encode secret) :
    model.base.decrypt secret (w.point "%v242") (w.point "%v246") =
      model.base.group.add (model.base.decrypt secret (coords w "%input_oldEscrow_ownerCtC1")
        (coords w "%input_oldEscrow_ownerCtC2"))
        (model.base.group.neg (model.base.encode (w.native debit).val)) := by
  rw [(NativeRecord.registered_keys full record sat).2] at key
  have old1 := NativeRecord.bind_pair _ _ _ (selected sat record.2.2.2.1)
  have old2 := NativeRecord.bind_pair _ _ _ (selected sat record.2.2.2.2)
  rw [old1, old2]
  have rows := selected sat layout
  simp only [updates, List.forall_mem_cons, List.not_mem_nil, false_implies] at rows
  obtain ⟨cast, amount, mask, neg, first, shared, sum, inverse, second, _⟩ := rows
  have width := (FullCircuit.derive full sat).supply.rows (.bits (.reference debit) 128)
    (by simp [NativeSupply.fragment])
  have small : (w.native debit).val < Jubjub.scalarOrder :=
    Nat.lt_trans (show (w.native debit).val < 2 ^ 128 from width) (by decide)
  have k : (w.exponent "%v156").val = (w.native debit).val := Eq.trans cast (Nat.mod_eq_of_lt small)
  have generated := amount.1
  rw [k] at generated
  have r := (w.exponent "%v228").isLt
  apply owner_algebra model _ secret (w.exponent "%v228").val (w.point "%v9") (w.point "%v12")
  · rw [model.base.pointAdd first.2.2.1, model.pointNeg neg.2.1, model.base.generatorMul r mask.1]
    rfl
  · rw [model.base.pointAdd second.2.2.1, model.pointNeg inverse.2.1,
      model.base.pointAdd sum.2.2.1, model.base.generatorMul small generated,
      model.base.pointMul r shared.2.1, key]
    rw [ConfidentialTokenMintSupply.MintJubjubModel.encode,
      model.base.group.scale_comm (w.exponent "%v228").val secret]
    rfl

open NativeEscrow (balance)
open NativeSupply (current result)

/-- Agreement of the two old ciphertexts is an invariant of the incoming
record. The circuit checks the spender opening, not the owner's secret. -/
theorem copies_agree (model : TransferJubjubModel ctx G)
    (full : FullCircuit.Layout steps) (opening : NativeOpening.Layout steps)
    (record : NativeRecord.Layout steps) (layout : Layout steps)
    (sat : FullCircuit.Satisfies ctx hash steps w streams) (secret : Nat)
    (key : model.base.point ((w.native Registration.ox).val, (w.native Registration.oy).val) =
      model.base.encode secret)
    (previous : model.base.decrypt secret (coords w "%input_oldEscrow_ownerCtC1")
      (coords w "%input_oldEscrow_ownerCtC2") =
      model.base.decrypt (w.exponent "%v141").val (coords w "%input_oldEscrow_spenderCtC1")
        (coords w "%input_oldEscrow_spenderCtC2")) :
    let n := (w.native balance).val
    let cost := (w.native debit).val
    cost ≤ n ∧ cost ≤ (w.native current).val ∧
    model.base.decrypt secret (w.point "%v242") (w.point "%v246") = model.base.encode (n - cost) ∧
    model.base.decrypt (w.exponent "%v141").val (w.point "%v235") (w.point "%v239") =
      model.base.encode (n - cost) ∧
    (w.native result).val = (w.native current).val - cost := by
  obtain ⟨_, enough, fits, old, next, supply⟩ := NativeRecord.stored_debit model full opening record sat
  refine ⟨enough, fits, ?_, next, supply⟩
  rw [owner_delta model full record layout sat secret key, previous, old]
  apply (model.base.group.decrypt_eq _ _ _).mpr
  unfold ConfidentialTokenMintSupply.MintJubjubModel.encode
  rw [← model.base.group.add_scale, Nat.sub_add_cancel enough]

abbrev Checked (steps : List Step) : Prop :=
  FullCircuit.Layout steps ∧ NativeOpening.Layout steps ∧ NativeRecord.Layout steps ∧ Layout steps

def check (bytes : ArtifactBytes.Bytes) : _root_.Bool :=
  match Relation.decodeBytes bytes with
  | .ok rows => decide (Checked rows)
  | .error _ => Bool.false

theorem check_sound {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true) :
    ∃ steps, Relation.decodeBytes bytes = .ok steps ∧ Checked steps := by
  unfold check at checked
  split at checked
  · exact ⟨_, by assumption, of_decide_eq_true checked⟩
  · contradiction

#eval show IO Unit from do
  let some dir ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR" | throw <| IO.userError "missing fixture"
  let file := dir ++ "/OpenZeppelinPort.ConfidentialToken.burnFrom.zkir"
  let bytes := (← IO.FS.readBinFile file).data.toList
  unless check bytes do throw <| IO.userError "wrong burnFrom owner layout"
  let json ← IO.ofExcept (ArtifactBytes.parseWithLimit (96 * 1024) bytes)
  let root ← IO.ofExcept json.getObj?
  let rows ← IO.ofExcept (NativeRelationJson.arrayField json "instructions")
  for (i, key, v) in [(379, "native", balance), (459, "scalar", "%v224"),
      (461, "a", "%v3"), (462, "a", "%v142"), (463, "a", "%v151"), (465, "b", "%v244")] do
    let some row := rows[i]? | throw <| IO.userError "missing owner target"
    let obj ← IO.ofExcept row.getObj?
    let changed := rows.set! i (.obj (obj.insert key (.str v)))
    let decoded ← IO.ofExcept (Relation.decode (.obj (root.insert "instructions" (.arr changed))))
    unless decide (FullCircuit.Layout decoded ∧ NativeOpening.Layout decoded ∧ NativeRecord.Layout decoded) do
      throw <| IO.userError "mutation altered a prior layout"
    if decide (Layout decoded) then throw <| IO.userError s!"accepted owner drift at {i}"

end OpenZeppelinPort.ConfidentialTokenBurnFrom.NativeOwner
