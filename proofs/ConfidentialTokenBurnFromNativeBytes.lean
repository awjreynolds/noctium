import proofs.ConfidentialTokenBurnFromNativeMemo

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.NativeBytes

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness littleEndian preimage)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation (Step)
open NativeOpening (wire)

structure Block where
  helper : Nat
  first : Nat
  inputOffset : Nat
  roundsOffset : Nat

namespace Block

def byteName (b : Block) (i : Nat) := s!"%input_$helper{b.helper}_byte_{i}"

def accumulated (b : Block) : Nat → String
  | 0 => b.byteName 30
  | i + 1 => wire (b.first + 2 * i + 1)

def shifted (b : Block) (i : Nat) := wire (b.first + 2 * i)

def roundRows (b : Block) (i : Nat) : List Step :=
  [.shared (.scalar (.mul (.immediate (scalar 256)) (.reference (b.accumulated i)) (b.shifted i))),
   .shared (.scalar (.add (.reference (b.byteName (29 - i))) (.reference (b.shifted i))
     (b.accumulated (i + 1))))]

def widths (b : Block) : List Step :=
  (List.range 32).map fun i => .shared (.scalar (.bits (.reference (b.byteName i)) 8))

abbrev Layout (b : Block) (steps : List Step) : Prop :=
  FullCircuit.pick steps (List.range' (b.inputOffset + 1) 32 2) = b.widths ∧
  FullCircuit.pick steps (List.range' b.roundsOffset 60) = (List.range 30).flatMap b.roundRows

def partialBytes (b : Block) (w : Witness) : Nat → List Nat
  | 0 => [(w.native (b.byteName 30)).val]
  | i + 1 => (w.native (b.byteName (29 - i))).val :: b.partialBytes w i

variable {ctx : EvalContext} {hash : Hash} {w : Witness}
  {steps : List Step} {streams : InputStreams} {b : Block}

/-- These rows alone establish the packing equation. The constructive
direction supplies them without assuming a complete circuit witness. -/
structure Packing (b : Block) (ctx : EvalContext) (hash : Hash) (w : Witness) : Prop where
  widths : ∀ r ∈ b.widths, Relation.Holds ctx hash w r
  rounds : ∀ r ∈ (List.range 30).flatMap b.roundRows, Relation.Holds ctx hash w r

theorem Packing.byte_bound (h : b.Packing ctx hash w)
    (i : Nat) (hi : i < 32) : (w.native (b.byteName i)).val < 256 := by
  exact h.widths _ (List.mem_map_of_mem (List.mem_range.mpr hi))

private theorem round_bound (packing : b.Packing ctx hash w)
    (n : Nat) (hn : n ≤ 30) :
    (w.native (b.accumulated n)).val < 256 ^ (n + 1) ∧
    littleEndian (w.native (b.accumulated n)).val (n + 1) = b.partialBytes w n := by
  induction n with
  | zero =>
    have h := packing.byte_bound 30 (by decide)
    exact ⟨h, by simp [accumulated, littleEndian, partialBytes, Nat.mod_eq_of_lt h]⟩
  | succ i ih =>
    obtain ⟨small, previous⟩ := ih (by omega)
    have holds : ∀ r ∈ b.roundRows i, Relation.Holds ctx hash w r := by
      intro r hr
      exact packing.rounds r
        (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), hr⟩)
    have mul := holds _ (List.mem_cons_self ..)
    have add := holds _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have bound := packing.byte_bound (29 - i) (by omega)
    have wide : 256 ^ (i + 1 + 1) < Field.modulus :=
      Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (show i + 1 + 1 ≤ 31 by omega))
        (by decide)
    rw [Nat.pow_succ] at wide
    simp only [Relation.Holds, ConfidentialTokenMintNativeMeaning.Holds, Instruction.Holds, Operand.read, show (scalar 256).val = 256 by decide] at mul add
    rw [mul, scalar_no_wrap _ (by omega)] at add
    have result := congrArg Fin.val add
    rw [scalar_no_wrap _ (by omega)] at result
    rw [result, Nat.pow_succ]
    refine ⟨by omega, ?_⟩
    rw [littleEndian, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bound,
      Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt bound, Nat.zero_add, previous]
    rfl

def bytes (b : Block) (w : Witness) : List Nat :=
  (List.range 32).map fun i => (w.native (b.byteName i)).val

theorem Packing.packed (packing : b.Packing ctx hash w) :
    preimage [.bytes32] [w.native (b.byteName 31), w.native (b.accumulated 30)] =
      some (b.bytes w) := by
  obtain ⟨lo, h⟩ := round_bound packing 30 (by decide)
  have hi := packing.byte_bound 31 (by decide)
  change (w.native (b.accumulated 30)).val < 2 ^ 248 at lo
  change littleEndian (w.native (b.accumulated 30)).val 31 = b.partialBytes w 30 at h
  simp only [preimage, ite_eq_left (And.intro hi lo), h]
  rfl

theorem packed (layout : b.Layout steps) (sat : FullCircuit.Satisfies ctx hash steps w streams) :
    preimage [.bytes32] [w.native (b.byteName 31), w.native (b.accumulated 30)] =
      some (b.bytes w) :=
  Packing.packed (ctx := ctx) (hash := hash)
    ⟨NativeRecord.selected sat layout.1, NativeRecord.selected sat layout.2⟩

end Block

def identity : Block := ⟨9, 15, 42, 236⟩
def secret : Block := ⟨11, 78, 106, 298⟩
def seed : Block := ⟨21, 161, 172, 383⟩

abbrev Layout (steps : List Step) : Prop :=
  identity.Layout steps ∧ secret.Layout steps ∧ seed.Layout steps

theorem ordered {w : Witness} {streams : InputStreams} (bound : Streams.Bound streams w.native) :
    streams.privateValues.map Fin.val =
      [(w.native NativeSupply.debit).val] ++ identity.bytes w ++ secret.bytes w ++
        [(w.native NativeEscrow.balance).val] ++ seed.bytes w := by
  rw [bound.privateInputs]
  with_unfolding_all rfl

abbrev Checked (steps : List Step) : Prop :=
  NativeOwner.Checked steps ∧ NativeMemo.Layout steps ∧ Layout steps

def check (bytes : ArtifactBytes.Bytes) : _root_.Bool :=
  match Relation.decodeBytes bytes with
  | .ok steps => decide (Checked steps)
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
  unless check bytes do throw <| IO.userError "wrong burnFrom byte layout"
  let json ← IO.ofExcept (ArtifactBytes.parseWithLimit (96 * 1024) bytes)
  let root ← IO.ofExcept json.getObj?
  let body ← IO.ofExcept (NativeRelationJson.arrayField json "instructions")
  for b in [identity, secret, seed] do
    for (i, key, v) in [(b.inputOffset+63, "bits", Lean.toJson 9),
        (b.roundsOffset, "a", Lean.Json.str "0x01"),
        (b.roundsOffset+59, "a", Lean.Json.str (b.byteName 1))] do
      let some row := body[i]? | throw <| IO.userError "missing byte target"
      let obj ← IO.ofExcept row.getObj?
      let changed := body.set! i (.obj (obj.insert key v))
      let decoded ← IO.ofExcept (Relation.decode (.obj (root.insert "instructions" (.arr changed))))
      unless decide (NativeOwner.Checked decoded ∧ NativeMemo.Layout decoded) do
        throw <| IO.userError "mutation altered a prior layout"
      if decide (Layout decoded) then throw <| IO.userError s!"accepted byte drift at {i}"

end OpenZeppelinPort.ConfidentialTokenBurnFrom.NativeBytes
