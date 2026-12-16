import proofs.ConfidentialTokenBurnDerivation
import proofs.ConfidentialTokenBurnOpenings

namespace OpenZeppelinPort.ConfidentialTokenBurn.Balance

open Noctium Verification NativeRelation
open ConfidentialTokenTransferConservation (TransferJubjubModel)
open ConfidentialTokenMintNativeMeaning (Witness)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation (Step)
open ConfidentialTokenBurnFrom.FullCircuit (pick)
open ConfidentialTokenBurnFrom.NativeRecord (selected)
open ConfidentialTokenBurnFrom.NativeOpening (wire)

def point (x y : Operand) (i : Nat) : List Step :=
  [.shared (.fromCoordinates x y (wire i)),
   .shared (.intoCoordinates (wire i) (wire (i+1)) (wire (i+2))),
   .shared (.scalar (.equal x (.reference (wire (i+1))))),
   .shared (.scalar (.equal y (.reference (wire (i+2)))))]

def inputs := point (.reference "%input_balanceC1X") (.reference "%input_balanceC1Y") 0 ++
  point (.reference "%input_balanceC2X") (.reference "%input_balanceC2Y") 3

def coordinates : List Step :=
  [.shared (.mulGenerator "%v135" "%v136"),
   .shared (.intoCoordinates "%v136" "%v237" "%v238"),
   .shared (.intoCoordinates "%v207" "%v239" "%v240"),
   .shared (.intoCoordinates "%v211" "%v241" "%v242")]

def update : List Step :=
  [.shared (.scalarFromNative (.reference "%input_value") "%v139"),
   .shared (.mulGenerator "%v139" "%v140"),
   .shared (.mulGenerator "%v204" "%v205"),
   .pointNeg "%v205" "%v206",
   .shared (.pointAdd "%v0" "%v206" "%v207"),
   .shared (.pointMul "%v136" "%v204" "%v208"),
   .shared (.pointAdd "%v140" "%v208" "%v209"),
   .pointNeg "%v209" "%v210",
   .shared (.pointAdd "%v3" "%v210" "%v211")]

abbrev Layout (steps : List Step) : Prop :=
  pick steps (List.range' 204 8) = inputs ∧
  pick steps [341,447,448,449] = coordinates ∧
  pick steps ([345,346] ++ List.range' 410 7) = update

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {G : Type}
  {steps : List Step} {streams : InputStreams}

def next1 (w : Witness) := ((w.native "%v239").val, (w.native "%v240").val)
def next2 (w : Witness) := ((w.native "%v241").val, (w.native "%v242").val)

/-- Both debits use the same private input. The current ciphertext comes
from the registered account record and the new one from the write operands. -/
theorem stored_debit (model : TransferJubjubModel ctx G)
    (full : Circuit.Layout steps) (opening : NativeOpening.Layout steps)
    (layout : Layout steps) (sat : ConfidentialTokenBurnFrom.FullCircuit.Satisfies ctx hash steps w streams) :
    let v := ReadCircuit.stored w.native
    let sk := (w.exponent "%v135").val
    let n := (w.native "%input_$helper14").val
    let cost := (w.native "%input_value").val
    model.base.point (v.kx.val, v.ky.val) = model.base.encode sk ∧
    cost ≤ n ∧ cost ≤ (w.native "%input_oldSupply").val ∧
    model.base.decrypt sk (v.a.val, v.b.val) (v.c.val, v.d.val) = model.base.encode n ∧
    model.base.decrypt sk (next1 w) (next2 w) = model.base.encode (n - cost) ∧
    (w.native "%v252").val = (w.native "%input_oldSupply").val - cost := by
  obtain ⟨reads, writes⟩ := Circuit.projections full sat
  obtain ⟨enough, old, new⟩ := NativeOpening.debit_openings model opening sat
  obtain ⟨fits, bound, total⟩ := Settlement.exact_debit writes
  have hin := selected sat layout.1
  simp only [inputs, point, List.cons_append, List.nil_append, List.forall_mem_cons,
    List.not_mem_nil, false_implies] at hin
  obtain ⟨first, _, _, _, second, _⟩ := hin
  have hout := selected sat layout.2.1
  simp only [coordinates, List.forall_mem_cons, List.not_mem_nil, false_implies] at hout
  obtain ⟨gen, key, c1, c2, _⟩ := hout
  dsimp only
  rw [(ReadCircuit.required reads).2.2]
  refine ⟨?_, enough, fits, ?_, ?_, ?_⟩
  · change model.base.point ((w.native "%v237").val, (w.native "%v238").val) = _
    rw [key.2, model.base.generatorMul (w.exponent "%v135").isLt gen.1]
    rfl
  · change model.base.decrypt _ (w.point (wire 0)) (w.point (wire 3)) = _ at old
    rw [first.1, second.1] at old
    exact old
  · unfold next1 next2
    rw [c1.2, c2.2]
    exact new
  · change w.native "%v252" = scalar ((w.native "%input_oldSupply").val -
      (w.native "%input_value").val) at total
    rw [total]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (w.native "%input_oldSupply").isLt)

/-- Independently of the plaintext opening assertions, the point updates
subtract the encrypted debit under the registered key. -/
theorem ciphertext_delta (model : TransferJubjubModel ctx G)
    (full : Circuit.Layout steps) (layout : Layout steps)
    (sat : ConfidentialTokenBurnFrom.FullCircuit.Satisfies ctx hash steps w streams) :
    let sk := (w.exponent "%v135").val
    model.base.decrypt sk (next1 w) (next2 w) =
      model.base.group.add (model.base.decrypt sk (w.point "%v0") (w.point "%v3"))
        (model.base.group.neg (model.base.encode (w.native "%input_value").val)) := by
  have updates := selected sat layout.2.2
  simp only [update, List.forall_mem_cons, List.not_mem_nil, false_implies] at updates
  obtain ⟨cast, value, mask, neg, first, shared, sum, inv, second, _⟩ := updates
  have coords := selected sat layout.2.1
  simp only [coordinates, List.forall_mem_cons, List.not_mem_nil, false_implies] at coords
  obtain ⟨key, _, c1, c2, _⟩ := coords
  have width := (Circuit.projections full sat).2.instructions
    (.bits (.reference "%input_value") 128) (by decide)
  have small : (w.native "%input_value").val < Jubjub.scalarOrder :=
    Nat.lt_trans (show (w.native "%input_value").val < 2 ^ 128 from width) (by decide)
  have k : (w.exponent "%v139").val = (w.native "%input_value").val :=
    Eq.trans cast (Nat.mod_eq_of_lt small)
  have generated := value.1
  rw [k] at generated
  have r := (w.exponent "%v204").isLt
  unfold next1 next2
  rw [c1.2, c2.2]
  apply ConfidentialTokenBurnFrom.owner_algebra model _ _ (w.exponent "%v204").val
  · rw [model.base.pointAdd first.2.2.1, model.pointNeg neg.2.1, model.base.generatorMul r mask.1]
    rfl
  · rw [model.base.pointAdd second.2.2.1, model.pointNeg inv.2.1, model.base.pointAdd sum.2.2.1,
      model.base.generatorMul small generated, model.base.pointMul r shared.2.1,
      model.base.generatorMul (w.exponent "%v135").isLt key.1,
      model.base.group.scale_comm (w.exponent "%v204").val (w.exponent "%v135").val]
    rfl

end OpenZeppelinPort.ConfidentialTokenBurn.Balance
