import proofs.ConfidentialTokenBurnFromPrivateTape

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.DebitWitness

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness)
open PrivateInputs (Inputs)
open NativeSupply (current debit negative result fragment)
open NativeEscrow (balance remainder)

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
  PrivateInputs.install i (arithmetic i s base)

variable {i : Inputs} {s : Amount} {base w : Witness} {ctx : EvalContext} {hash : Hash}

structure Bound (i : Inputs) (s : Amount) (w : Witness) : Prop where
  amountAt : (w.native debit).val = i.amount.val
  balanceAt : (w.native balance).val = i.balance.val
  supplyAt : (w.native current).val = s.val
  negated : w.native negative = scalar (Field.modulus - i.amount.val)
  supplyResult : w.native result = scalar (s.val - i.amount.val)
  balanceResult : w.native remainder = scalar (i.balance.val - i.amount.val)

private theorem small (a : Amount) : a.val < Field.modulus := Nat.lt_trans a.isLt (by decide)

theorem built (i : Inputs) (s : Amount) (base : Witness) : Bound i s (build i s base) := by
  have a := PrivateTape.assigned (PrivateInputs.installed i (arithmetic i s base))
  unfold build
  refine ⟨by rw [a.amount, scalar_no_wrap _ (small i.amount)],
    by rw [a.balance, scalar_no_wrap _ (small i.balance)], ?_, ?_, ?_, ?_⟩
  · rw [PrivateInputs.frame (by decide +kernel)]
    exact scalar_no_wrap _ (small s)
  · rw [PrivateInputs.frame (by decide +kernel)]
    rfl
  · rw [PrivateInputs.frame (by decide +kernel)]
    rfl
  · rw [PrivateInputs.frame (by decide +kernel)]
    rfl

private theorem subtract {a cost : Amount} (fits : cost.val ≤ a.val) :
    scalar (a.val - cost.val) = scalar (a.val + (scalar (Field.modulus - cost.val)).val) := by
  rw [ScalarNormalization.subtraction_mod _ _ (small cost),
    show Field.modulus + a.val - cost.val = (a.val - cost.val) + Field.modulus by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (small a))]

def Checks (hash : Hash) (w : Witness) : Prop :=
  Streams.Checks hash fragment w.native (fragment.groups w.native) ∧
  w.native remainder = scalar ((w.native balance).val + (w.native negative).val) ∧
  (w.native remainder).val < 2 ^ 128

theorem sufficient (b : Bound i s w) (hash : Hash) (funds : i.amount.val ≤ i.balance.val)
    (supply : i.amount.val ≤ s.val) : Checks hash w := by
  refine ⟨⟨?_, rfl⟩, ?_, ?_⟩
  · simp only [fragment, List.forall_mem_cons, List.not_mem_nil, false_implies,
      Instruction.Holds, Operand.read, b.amountAt, b.supplyAt, b.negated, b.supplyResult]
    have width : (scalar (s.val - i.amount.val)).val < 2 ^ 128 := by
      rw [scalar_no_wrap _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (small s))]
      exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.isLt
    exact ⟨trivial, i.amount.isLt, trivial, trivial, s.isLt, Or.inr rfl, Or.inr rfl,
      Or.inr rfl, Or.inr rfl, subtract supply, width, Or.inr rfl, Or.inr rfl, fun _ => trivial⟩
  · rw [b.balanceResult, b.balanceAt, b.negated, subtract funds]
  · rw [b.balanceResult, scalar_no_wrap _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (small i.balance))]
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.balance.isLt

theorem necessary (b : Bound i s w) (h : Checks hash w) :
    i.amount.val ≤ i.balance.val ∧ i.amount.val ≤ s.val := by
  obtain ⟨checks, add, width⟩ := h
  have cost : (w.native debit).val < 2 ^ 128 := b.amountAt.symm ▸ i.amount.isLt
  have initial : (w.native balance).val < 2 ^ 128 := b.balanceAt.symm ▸ i.balance.isLt
  have neg : w.native negative = scalar (Field.modulus - (w.native debit).val) := by
    rw [b.negated, b.amountAt]
  have funds := (NativeSupply.bounded_debit cost initial width neg add).1
  have pub := (NativeSupply.bounded_debit cost
    (show (w.native current).val < 2 ^ 128 by rw [b.supplyAt]; exact s.isLt)
    (after := w.native result)
    (checks.rows (.bits (.reference result) 128) (by simp [fragment])) neg
    (checks.rows (.add (.reference current) (.reference negative) result) (by simp [fragment]))).1
  rw [b.amountAt, b.balanceAt] at funds
  rw [b.amountAt, b.supplyAt] at pub
  exact ⟨funds, pub⟩

open OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation (Step)

def indices := [8,9,376,519,520] ++ List.range' 660 8 ++ [377,378]
def rows : List Step :=
  fragment.instructions.map (fun row => Step.shared (.scalar row)) ++
  [.shared (.scalar (.add (.reference balance) (.reference negative) remainder)),
   .shared (.scalar (.bits (.reference remainder) 128))]

theorem rows_iff :
    (∀ r ∈ rows, Relation.Holds ctx hash w r) ↔ Checks hash w := by
  constructor
  · intro h
    refine ⟨⟨fun r mem => h (.shared (.scalar r))
      (List.mem_append_left _ (List.mem_map_of_mem mem)), rfl⟩, ?_, ?_⟩
    · exact h _ (List.mem_append_right _ (List.mem_cons_self ..))
    · exact h _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  · rintro ⟨checks, add, width⟩ r mem
    rcases List.mem_append.mp mem with h | h
    · obtain ⟨inst, inside, rfl⟩ := List.mem_map.mp h
      exact checks.rows inst inside
    · rcases List.mem_cons.mp h with rfl | h
      · exact add
      · obtain rfl := List.mem_singleton.mp h
        exact width

def check (bytes : ArtifactBytes.Bytes) : _root_.Bool :=
  PrivateTape.check bytes && decide (FullCircuit.pick NativeProgram.expected indices = rows)

def covered := PrivateTape.indices ++ indices

theorem check_sound {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true) :
    Relation.decodeBytes bytes = .ok NativeProgram.expected ∧
    PrivateTape.check bytes = Bool.true ∧ FullCircuit.pick NativeProgram.expected indices = rows := by
  obtain ⟨part, matchesRows⟩ := Bool.and_eq_true_iff.mp checked
  exact ⟨(PrivateTape.check_sound part).1, part, of_decide_eq_true matchesRows⟩

theorem construct_iff {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true)
    (i : Inputs) (s : Amount) (base : Witness) (ctx : EvalContext) (hash : Hash) :
    let w := build i s base
    let streams := PrivateTape.streams i (arithmetic i s base)
    Streams.Bound streams w.native ∧
    ((∀ row ∈ FullCircuit.pick NativeProgram.expected covered, Relation.Holds ctx hash w row) ↔
      i.amount.val ≤ i.balance.val ∧ i.amount.val ≤ s.val) := by
  obtain ⟨_, part, matched⟩ := check_sound checked
  obtain ⟨inputs, privateRows, _⟩ :=
    PrivateTape.construct part i (arithmetic i s base) ctx hash
  refine ⟨inputs, ?_⟩
  have split : FullCircuit.pick NativeProgram.expected covered =
      FullCircuit.pick NativeProgram.expected PrivateTape.indices ++ rows := by
    rw [← matched, covered, FullCircuit.pick, List.filterMap_append]
    rfl
  rw [split]
  constructor
  · intro h
    exact necessary (hash := hash) (built i s base)
      ((rows_iff (ctx := ctx)).mp fun r mem => h r (List.mem_append_right _ mem))
  · rintro ⟨funds, supply⟩ r mem
    exact (List.mem_append.mp mem).elim (privateRows r)
      ((rows_iff (ctx := ctx)).mpr (sufficient (built i s base) hash funds supply) r)

#eval show IO Unit from do
  let some dir ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR" | throw <| IO.userError "missing fixture"
  let file := dir ++ "/OpenZeppelinPort.ConfidentialToken.burnFrom.zkir"
  unless check (← IO.FS.readBinFile file).data.toList do throw <| IO.userError "wrong burnFrom debit slice"
  unless covered.eraseDups.length == 390 do throw <| IO.userError "unexpected debit coverage"

theorem differences (i : Inputs) (s : Amount) (base : Witness) :
    ((build i s base).native result).val = s.val - i.amount.val ∧
    ((build i s base).native remainder).val = i.balance.val - i.amount.val := by
  have b := built i s base
  rw [b.supplyResult, b.balanceResult,
    scalar_no_wrap _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (small s)),
    scalar_no_wrap _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (small i.balance))]
  exact ⟨rfl, rfl⟩

/- Exercise the actual constructed add equations. Truncated natural
subtraction would return zero even on an overdraft. -/
#eval show IO Unit from do
  let base : Witness := ⟨fun _ => one, fun _ => (1,2), fun _ => ⟨0, by decide⟩, fun _ => []⟩
  let z := Vector.replicate 32 (0 : UInt8)
  let maximum : Amount := ⟨2^128-1, by decide⟩
  for (amount, old, supply, ok) in
      [(0, 0, 0, Bool.true), (maximum, maximum, maximum, Bool.true),
       (1, 0, maximum, Bool.false), (1, maximum, 0, Bool.false), (2, 3, 5, Bool.true)] do
    let w := (build ⟨amount, z, z, old, z⟩ supply base).native
    let add := fun a r => w r == scalar ((w a).val + (w negative).val)
    unless (add balance remainder && add current result) == ok do
      throw <| IO.userError "unexpected debit comparison"

end OpenZeppelinPort.ConfidentialTokenBurnFrom.DebitWitness
