import proofs.ConfidentialTokenBurnFromNativeRecord
import proofs.ConfidentialTokenTransferConservation
import Noctium.Verification.ScalarNormalization

namespace OpenZeppelinPort.ConfidentialTokenBurn.NativeOpening

open Noctium Verification NativeRelation
open ConfidentialTokenTransferConservation (TransferJubjubModel)
open ConfidentialTokenMintNativeMeaning (Witness)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation (Step)

def balance := "%input_$helper14"
def cost := "%input_value"
def negative := "%v137"
def remainder := "%v138"

def opening (a b amount p neg summed exponent generated test asserted : String) : List Step :=
  [.shared (.scalar (.bits (.reference amount) 248)),
   .shared (.pointMul a "%v135" p),
   .pointNeg p neg,
   .shared (.pointAdd b neg summed),
   .shared (.scalarFromNative (.reference amount) exponent),
   .shared (.mulGenerator exponent generated),
   .pointTest summed generated test,
   .shared (.scalar (.testEq (.reference test) (.immediate one) asserted)),
   .shared (.scalar (.assert (.reference asserted)))]

def debitRows : List Step :=
  [.shared (.scalar (.bits (.reference cost) 128)),
   .shared (.scalar (.neg (.reference cost) negative)),
   .shared (.scalar (.add (.reference balance) (.reference negative) remainder)),
   .shared (.scalar (.bits (.reference remainder) 248))]

abbrev Layout (steps : List Step) : Prop :=
  OpenZeppelinPort.ConfidentialTokenBurnFrom.FullCircuit.pick steps [5, 342, 343, 344] = debitRows ∧
  OpenZeppelinPort.ConfidentialTokenBurnFrom.FullCircuit.pick steps ([203] ++ List.range' 436 8) =
    opening "%v0" "%v3" balance "%v228" "%v229" "%v230"
      "%v231" "%v232" "%v233" "%v234" ∧
  OpenZeppelinPort.ConfidentialTokenBurnFrom.FullCircuit.pick steps ([344] ++ List.range' 417 5 ++ List.range' 444 3) =
    opening "%v207" "%v211" remainder "%v212" "%v213" "%v214"
      "%v215" "%v216" "%v235" "%v236"

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {G : Type}
  {steps : List Step} {streams : InputStreams}

theorem decrypt (model : TransferJubjubModel ctx G)
    (a b amount p neg summed exponent generated test asserted : String)
    (holds : ∀ row ∈ opening a b amount p neg summed exponent generated test asserted,
      OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation.Holds ctx hash w row) :
    model.base.decrypt (w.exponent "%v135").val (w.point a) (w.point b) =
      model.base.encode (w.native amount).val := by
  simp only [opening, List.forall_mem_cons, List.not_mem_nil, false_implies] at holds
  obtain ⟨width, mul, negRun, add, cast, gen, eq, testRun, final, _⟩ := holds
  have small : (w.native amount).val < Jubjub.scalarOrder :=
    Nat.lt_trans (show (w.native amount).val < 2 ^ 248 from width) (by decide)
  have same := test_eq_assert_sound (w.native test) one (w.native asserted) testRun final
  have point : w.point summed = w.point generated := by
    apply Classical.byContradiction
    intro h
    have e := eq.2.2
    rw [same] at e
    simp [h, bit, Ne.symm zero_ne_one] at e
  have k : (w.exponent exponent).val = (w.native amount).val :=
    Eq.trans cast (Nat.mod_eq_of_lt small)
  have g := gen.1
  rw [k] at g
  unfold ConfidentialTokenMintSupply.MintJubjubModel.decrypt
    ConfidentialTokenMintSupply.MintJubjubModel.encode
  rw [← model.base.generatorMul small g, ← point, model.base.pointAdd add.2.2.1,
    model.pointNeg negRun.2.1, model.base.pointMul (w.exponent "%v135").isLt mul.2.1]

private theorem bounded_balance_debit {spent initialValue negValue after : Scalar}
    (spentSmall : spent.val < 2 ^ 128)
    (initialSmall : initialValue.val < 2 ^ 248)
    (afterSmall : after.val < 2 ^ 248)
    (negated : negValue = scalar (Field.modulus - spent.val))
    (added : after = scalar (initialValue.val + negValue.val)) :
    spent.val ≤ initialValue.val ∧
    after = scalar (initialValue.val - spent.val) := by
  rw [negated, ScalarNormalization.subtraction_mod _ _ spent.isLt] at added
  have margin : 2 ^ 248 + 2 ^ 128 < Field.modulus := by decide
  have enough : spent.val ≤ initialValue.val := by
    apply Nat.le_of_not_gt
    intro h
    have below : Field.modulus + initialValue.val - spent.val < Field.modulus := by omega
    rw [Nat.mod_eq_of_lt below] at added
    rw [added, scalar_no_wrap _ below] at afterSmall
    have wrapped : 2 ^ 248 < Field.modulus + initialValue.val - spent.val := by omega
    omega
  rw [show Field.modulus + initialValue.val - spent.val =
      (initialValue.val - spent.val) + Field.modulus by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at added
  exact ⟨enough, added⟩

/-- Direct burn's private opening and checked debit share the same witness:
    both ciphertexts use `%v135`, and the second opens to the exact bounded
    balance remainder. The result follows from selected circuit constraints. -/
theorem debit_openings (model : TransferJubjubModel ctx G)
    (layout : Layout steps) (sat : OpenZeppelinPort.ConfidentialTokenBurnFrom.FullCircuit.Satisfies ctx hash steps w streams) :
    let n := (w.native balance).val
    let spent := (w.native cost).val
    spent ≤ n ∧
    model.base.decrypt (w.exponent "%v135").val (w.point "%v0") (w.point "%v3") =
      model.base.encode n ∧
    model.base.decrypt (w.exponent "%v135").val (w.point "%v207") (w.point "%v211") =
      model.base.encode (n - spent) := by
  have rows := ConfidentialTokenBurnFrom.NativeRecord.selected sat layout.1
  simp only [debitRows, List.forall_mem_cons, List.not_mem_nil, false_implies] at rows
  obtain ⟨costWidth, negated, added, resultWidth, _⟩ := rows
  change (w.native cost).val < 2 ^ 128 at costWidth
  change w.native negative = scalar (Field.modulus - (w.native cost).val) at negated
  change w.native remainder = scalar ((w.native balance).val + (w.native negative).val) at added
  change (w.native remainder).val < 2 ^ 248 at resultWidth
  have old := decrypt model _ _ _ _ _ _ _ _ _ _ (ConfidentialTokenBurnFrom.NativeRecord.selected sat layout.2.1)
  have next := decrypt model _ _ _ _ _ _ _ _ _ _ (ConfidentialTokenBurnFrom.NativeRecord.selected sat layout.2.2)
  have costSmall : (w.native cost).val < 2 ^ 128 := costWidth
  have balanceSmall : (w.native balance).val < 2 ^ 248 := by
    have oldRows := ConfidentialTokenBurnFrom.NativeRecord.selected sat layout.2.1
    simp only [opening, List.forall_mem_cons, List.not_mem_nil, false_implies] at oldRows
    have width := oldRows.1
    change (w.native balance).val < 2 ^ 248 at width
    exact width
  have debit := bounded_balance_debit costSmall balanceSmall resultWidth negated added
  have nextEq := next
  rw [debit.2, scalar_no_wrap _
    (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_trans balanceSmall (by decide)))] at nextEq
  exact ⟨debit.1, old, nextEq⟩

end OpenZeppelinPort.ConfidentialTokenBurn.NativeOpening
