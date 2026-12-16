import proofs.ConfidentialTokenBurnPrivateTape

namespace OpenZeppelinPort.ConfidentialTokenBurn.DebitWitness

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness)
open PrivateTape (Inputs)
open NativeOpening (balance negative remainder)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation (Step Holds)
open ConfidentialTokenBurnFrom.FullCircuit (pick)

def current := "%input_oldSupply"
def result := "%v252"

abbrev Amount := Fin (2 ^ 128)

/-- Put the public supply and three subtraction wires beneath the private
input assignment. Natural subtraction by itself does not reject overdrafts. -/
def arithmetic (i : Inputs) (s : Amount) (base : Witness) : Witness :=
  {base with native := fun n =>
    if n = current then scalar s.val
    else if n = negative then scalar (Field.modulus - i.amount.val)
    else if n = result then scalar (s.val - i.amount.val)
    else if n = remainder then scalar (i.balance.val - i.amount.val)
    else base.native n}

def build (i : Inputs) (s : Amount) (base : Witness) :=
  PrivateTape.install i (arithmetic i s base)

variable {i : Inputs} {s : Amount} {base w : Witness} {ctx : EvalContext} {hash : Hash}

structure Bound (i : Inputs) (s : Amount) (w : Witness) : Prop where
  amountAt : (w.native NativeOpening.cost).val = i.amount.val
  balanceAt : (w.native balance).val = i.balance.val
  supplyAt : (w.native current).val = s.val
  negated : w.native negative = scalar (Field.modulus - i.amount.val)
  supplyResult : w.native result = scalar (s.val - i.amount.val)
  balanceResult : w.native remainder = scalar (i.balance.val - i.amount.val)

private theorem small (a : Amount) : a.val < Field.modulus := Nat.lt_trans a.isLt (by decide)

theorem built (i : Inputs) (s : Amount) (base : Witness) : Bound i s (build i s base) := by
  have a := PrivateTape.assigned (PrivateTape.installed i (arithmetic i s base))
  unfold build
  refine ⟨by rw [NativeOpening.cost, a.amount, scalar_no_wrap _ (small i.amount)],
    by rw [balance, a.balance, scalar_no_wrap _ (Nat.lt_trans i.balance.isLt (by decide))], ?_, ?_, ?_, ?_⟩
  · rw [PrivateTape.frame (by decide +kernel)]
    exact scalar_no_wrap _ (small s)
  · rw [PrivateTape.frame (by decide +kernel)]
    rfl
  · rw [PrivateTape.frame (by decide +kernel)]
    rfl
  · rw [PrivateTape.frame (by decide +kernel)]
    rfl

private theorem difference {n k : Nat} (small : n < Field.modulus) (fits : k ≤ n) :
    scalar (n - k) = scalar (n + (scalar (Field.modulus - k)).val) := by
  rw [ScalarNormalization.subtraction_mod _ _ (Nat.lt_of_le_of_lt fits small),
    show Field.modulus + n - k = (n - k) + Field.modulus by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) small)]

def indices := [342,343,344,460,461,511,512]

def rows : List Step :=
  NativeOpening.debitRows.tail ++
  [.shared (.scalar (.input .public current)),
   .shared (.scalar (.bits (.reference current) 128)),
   .shared (.scalar (.add (.reference current) (.reference negative) result)),
   .shared (.scalar (.bits (.reference result) 128))]

theorem arithmetic_iff (b : Bound i s w) :
    (∀ r ∈ rows, Holds ctx hash w r) ↔ i.amount.val ≤ i.balance.val ∧ i.amount.val ≤ s.val := by
  simp only [rows, NativeOpening.debitRows, List.tail_cons, List.cons_append, List.nil_append,
    List.forall_mem_cons, List.not_mem_nil, false_implies, Holds, ConfidentialTokenMintNativeMeaning.Holds,
    Instruction.Holds, Operand.read, true_and]
  have amt : (w.native NativeOpening.cost).val < 2^128 := by rw [b.amountAt]; exact i.amount.isLt
  have bal : (w.native balance).val < 2^248 := by rw [b.balanceAt]; exact i.balance.isLt
  constructor
  · rintro ⟨neg, left, width, supply, total, fits, _⟩
    have funds := (NativeOpening.bounded_balance_debit amt bal width neg left).1
    have available := (ConfidentialTokenBurnFrom.NativeSupply.bounded_debit amt supply fits neg total).1
    rw [b.amountAt, b.balanceAt] at funds
    rw [b.amountAt, b.supplyAt] at available
    exact ⟨funds, available⟩
  · rintro ⟨funds, available⟩
    have initial : i.balance.val < Field.modulus := Nat.lt_trans i.balance.isLt (by decide)
    rw [b.amountAt, b.balanceAt, b.supplyAt, b.negated, b.supplyResult, b.balanceResult]
    refine ⟨rfl, difference initial funds, ?_, s.isLt, difference (small s) available, ?_, fun _ => trivial⟩
    · rw [scalar_no_wrap _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) initial)]
      exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.balance.isLt
    · rw [scalar_no_wrap _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (small s))]
      exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.isLt

def check (bytes : ArtifactBytes.Bytes) :=
  PrivateTape.check bytes && decide (pick NativeProgram.expected indices = rows)

theorem construct_iff {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true)
    (i : Inputs) (s : Amount) (base : Witness) (ctx : EvalContext) (hash : Hash) :
    let w := build i s base
    Circuit.decodeBytes bytes = .ok NativeProgram.expected ∧
    Circuit.privateNames.map w.native = PrivateTape.tape i ∧
    ((∀ r ∈ pick NativeProgram.expected (PrivateTape.indices ++ indices), Holds ctx hash w r) ↔
      i.amount.val ≤ i.balance.val ∧ i.amount.val ≤ s.val) := by
  obtain ⟨part, eq⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨parsed, _, order, valid, _⟩ := PrivateTape.construct part i (arithmetic i s base) ctx hash
  refine ⟨parsed, order, ?_⟩
  rw [show pick NativeProgram.expected (PrivateTape.indices ++ indices) =
      pick NativeProgram.expected PrivateTape.indices ++ pick NativeProgram.expected indices
      from List.filterMap_append, of_decide_eq_true eq, List.forall_mem_append]
  exact (and_iff_right valid).trans (arithmetic_iff (built i s base))

#eval show IO Unit from do
  let some dir ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR" | throw <| IO.userError "missing fixture"
  let bytes := (← IO.FS.readBinFile (dir ++ "/OpenZeppelinPort.ConfidentialToken.burn.zkir")).data.toList
  unless check bytes && (PrivateTape.indices ++ indices).eraseDups.length == 383 do
    throw <| IO.userError "wrong direct burn arithmetic"

theorem differences (i : Inputs) (s : Amount) (base : Witness) :
    ((build i s base).native result).val = s.val - i.amount.val ∧
    ((build i s base).native remainder).val = i.balance.val - i.amount.val := by
  have b := built i s base
  rw [b.supplyResult, b.balanceResult,
    scalar_no_wrap _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (small s)),
    scalar_no_wrap _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_trans i.balance.isLt (by decide)))]
  exact ⟨rfl, rfl⟩

/- Exercise the actual constructed add equations. Truncated natural
subtraction would return zero even on an overdraft. -/
#eval show IO Unit from do
  let base : Witness := ⟨fun _ => one, fun _ => (1,2), fun _ => ⟨0, by decide⟩, fun _ => []⟩
  let z := Vector.replicate 32 (0 : UInt8)
  let maximum : Amount := ⟨2^128-1, by decide⟩
  let wide : Fin (2^248) := ⟨2^248-1, by decide⟩
  for (amount, old, supply, ok) in
      [(0, 0, 0, Bool.true), (maximum, wide, maximum, Bool.true),
       (1, 0, maximum, Bool.false), (1, wide, 0, Bool.false), (2, 3, 5, Bool.true)] do
    let w := (build ⟨amount, z, z, old, z⟩ supply base).native
    let add := fun a r => w r == scalar ((w a).val + (w negative).val)
    unless (add balance remainder && add current result) == ok do
      throw <| IO.userError "unexpected debit comparison"
  IO.println "Direct burn checked 383 rows, both overdrafts and maximum input widths"

end OpenZeppelinPort.ConfidentialTokenBurn.DebitWitness
