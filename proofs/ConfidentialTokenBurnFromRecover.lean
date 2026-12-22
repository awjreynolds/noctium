import proofs.ConfidentialTokenBurnFromCompleteWitness

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.Recover

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness ValidDigest littleEndian)
open ConfidentialTokenMintNativeMemo (pack_le)
open ConfidentialTokenMintCreditCompleteness (low high maskScalar)
open ConfidentialTokenMintInputCompleteness (packed)
open NativeBytes (Block)
open NativeDerivation (oh ol sh sl address)
open NativeEscrow (balance remainder)
open NativeSupply (debit current)
open NativeRecord (selected)
open ConfidentialTokenBurnFrom.Relation (Step Holds)
open PrivateInputs (Octets HasBlock Inputs word shift byte)

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {steps : List Step}
  {streams : InputStreams}

theorem canon (x : Scalar) : scalar x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)

/-- An asserted equality test fixes both operands and its own output wire. -/
theorem tested {a b t : Scalar} (test : t = bit (decide (a = b))) (pass : t ≠ zero) :
    a = b ∧ t = one := by
  have same := test_eq_assert_sound a b t test pass
  exact ⟨same, by rw [test, same]; simp [bit]⟩

/-- The two limb wires hold the values used when a digest is constructed. -/
theorem limbs {src lo hi : String}
    (h : ConfidentialTokenMintNativeMeaning.Holds ctx hash w (.bytesIntoNatives src lo hi)) :
    w.native lo = scalar (low (w.digest src)) ∧ w.native hi = scalar (high (w.digest src)) := by
  obtain ⟨_, small, _, bytes⟩ := h
  obtain ⟨value, len⟩ := pack_le (w.native lo).val 31 small
  constructor
  · rw [low, bytes, List.take_left' len, value, canon]
  · rw [high, bytes, List.getElem?_append_right (by rw [len]; exact Nat.le_refl _), len]
    exact (canon _).symm

theorem address_limbs {hi lo : String} (top : (w.native hi).val < 256)
    (rest : (w.native lo).val < 2 ^ 248) :
    ValidDigest (address w hi lo) ∧ w.native hi = scalar (high (address w hi lo)) ∧
      w.native lo = scalar (low (address w hi lo)) := by
  obtain ⟨value, len⟩ := pack_le (w.native lo).val 31 rest
  refine ⟨⟨by simp [address, len], ?_⟩, ?_, ?_⟩
  · intro b mem
    rcases List.mem_append.mp mem with h | h
    · exact (small_bytes _ _ b h)
    · obtain rfl := List.mem_singleton.mp h
      exact top
  · rw [high, address, List.getElem?_append_right (by rw [len]; exact Nat.le_refl _), len]
    exact (canon _).symm
  · rw [low, address, List.take_left' len, value, canon]
where
  small_bytes : ∀ (n k b : Nat), b ∈ littleEndian n k → b < 256 := by
    intro n k
    induction k generalizing n with
    | zero => intro b h; cases h
    | succ k ih =>
      intro b h
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.mod_lt _ (by decide)
      · exact ih _ b h

private theorem recover_block {b : Block} (packing : b.Packing ctx hash w) :
    ∃ x : Octets, x.toList.map UInt8.toNat = b.bytes w := by
  refine ⟨⟨((b.bytes w).map UInt8.ofNat).toArray, by simp [Block.bytes]⟩, ?_⟩
  simp [Block.bytes, List.map_map, Function.comp_def]
  exact packing.byte_bound

/-- The rounds determine every shifted and accumulated wire, not only the bytes. -/
private theorem block {b : Block} (layout : b.Layout steps)
    (sat : FullCircuit.Satisfies ctx hash steps w streams) :
    ∃ x : Octets, x.toList.map UInt8.toNat = b.bytes w ∧ HasBlock b x w := by
  have packing : b.Packing ctx hash w := ⟨selected sat layout.1, selected sat layout.2⟩
  obtain ⟨x, bytes⟩ := recover_block packing
  have readByte (j : Nat) (hj : j < 32) : w.native (b.byteName j) = byte x j := by
    have h := congrArg (fun l => l[j]?) bytes
    simp only [Block.bytes, List.getElem?_map, List.getElem?_range hj, Option.map_some] at h
    have pos : j < x.toList.length := by simpa using hj
    rw [List.getElem?_eq_getElem pos, Option.map_some, Option.some.injEq] at h
    simp only [Vector.getElem_toList] at h
    rw [byte, Vector.getElem?_eq_getElem hj, Option.getD_some, h, canon]
  have round (j : Nat) (hj : j < 30) (previous : w.native (b.accumulated j) = word x j) :
      w.native (b.shifted j) = shift (word x j) ∧
      w.native (b.accumulated (j+1)) = word x (j+1) := by
    have rows : ∀ r ∈ b.roundRows j, Holds ctx hash w r := fun r mem =>
      packing.rounds r (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, mem⟩)
    have mul : w.native (b.shifted j) =
        scalar ((scalar 256).val * (w.native (b.accumulated j)).val) :=
      rows _ (List.mem_cons_self ..)
    have add : w.native (b.accumulated (j+1)) =
        scalar ((w.native (b.byteName (29-j))).val + (w.native (b.shifted j)).val) :=
      rows _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rw [previous] at mul
    refine ⟨mul, ?_⟩
    rw [add, mul, readByte _ (by omega)]
    rfl
  have words (j : Nat) (hj : j ≤ 30) : w.native (b.accumulated j) = word x j := by
    induction j with
    | zero => exact readByte 30 (by decide)
    | succ j ih => exact (round j (by omega) (ih (by omega))).2
  refine ⟨x, bytes, ?_⟩
  intro n v mem
  rcases List.mem_append.mp mem with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨j, hj, eq⟩ := List.mem_map.mp h
      cases eq
      exact readByte j (List.mem_range.mp hj)
    · obtain ⟨j, hj, eq⟩ := List.mem_map.mp h
      cases eq
      have lt := List.mem_range.mp hj
      exact (round j lt (words j (by omega))).1
  · obtain ⟨j, hj, eq⟩ := List.mem_map.mp h
    cases eq
    have lt := List.mem_range.mp hj
    exact (round j lt (words j (by omega))).2

variable {bytes : ArtifactBytes.Bytes}

/-- The checked widths recover all five typed private inputs without truncation. -/
theorem private_inputs (checked : PrivateTape.check bytes = Bool.true)
    (sat : FullCircuit.Satisfies ctx hash NativeProgram.expected w streams) :
    ∃ i : Inputs, PrivateInputs.Bound i w ∧
      i.identity.toList.map UInt8.toNat = NativeBytes.identity.bytes w ∧
      i.opening.toList.map UInt8.toNat = NativeBytes.secret.bytes w ∧
      i.randomness.toList.map UInt8.toNat = NativeBytes.seed.bytes w := by
  obtain ⟨_, full, layout⟩ := PrivateTape.check_sound checked
  obtain ⟨identity, secret, seed⟩ := full.2.2.1.2.2
  have rows := selected sat layout.1
  have amount : (w.native debit).val < 2 ^ 128 :=
    rows (.shared (.scalar (.bits (.reference debit) 128)))
      (List.mem_append_left _ (List.mem_append_right _ (by simp)))
  have funds : (w.native balance).val < 2 ^ 128 :=
    rows (.shared (.scalar (.bits (.reference balance) 128)))
      (List.mem_append_left _ (List.mem_append_right _ (by simp)))
  obtain ⟨a, ha, blockA⟩ := block identity sat
  obtain ⟨b, hb, blockB⟩ := block secret sat
  obtain ⟨c, hc, blockC⟩ := block seed sat
  refine ⟨⟨⟨_, amount⟩, a, b, ⟨_, funds⟩, c⟩, ?_, ha, hb, hc⟩
  intro n v mem
  simp only [PrivateInputs.entries, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at mem
  rcases mem with (((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h) | h) | h
  · exact (canon _).symm
  · exact (canon _).symm
  · exact blockA n v h
  · exact blockB n v h
  · exact blockC n v h

theorem debit_rows (checked : DebitWitness.check bytes = Bool.true)
    (sat : FullCircuit.Satisfies ctx hash NativeProgram.expected w streams) {i : Inputs}
    (bound : PrivateInputs.Bound i w) :
    ∃ s : DebitWitness.Amount, DebitWitness.Bound i s w ∧
      i.amount.val ≤ i.balance.val ∧ i.amount.val ≤ s.val := by
  obtain ⟨_, _, matched⟩ := DebitWitness.check_sound checked
  have checks := (DebitWitness.rows_iff (ctx := ctx) (hash := hash) (w := w)).mp
    (selected sat matched)
  obtain ⟨supply, add, width⟩ := checks
  have given := PrivateTape.assigned bound
  have amount : (w.native debit).val = i.amount.val := by
    rw [given.amount, scalar_no_wrap _ (Nat.lt_trans i.amount.isLt (by decide))]
  have funds : (w.native balance).val = i.balance.val := by
    rw [given.balance, scalar_no_wrap _ (Nat.lt_trans i.balance.isLt (by decide))]
  have row (r : Instruction) (mem : r ∈ NativeSupply.fragment.instructions) := supply.rows r mem
  have total : (w.native current).val < 2 ^ 128 :=
    row (.bits (.reference current) 128) (by simp [NativeSupply.fragment])
  have neg : w.native NativeSupply.negative = scalar (Field.modulus - (w.native debit).val) :=
    row (.neg (.reference debit) NativeSupply.negative) (by simp [NativeSupply.fragment])
  have cost : (w.native debit).val < 2 ^ 128 := by rw [amount]; exact i.amount.isLt
  have initial : (w.native balance).val < 2 ^ 128 := by rw [funds]; exact i.balance.isLt
  obtain ⟨enough, _, rest⟩ := NativeSupply.bounded_debit cost initial width neg add
  obtain ⟨fits, _, left⟩ := NativeSupply.bounded_debit cost total
    (after := w.native NativeSupply.result)
    (row (.bits (.reference NativeSupply.result) 128) (by simp [NativeSupply.fragment])) neg
    (row (.add (.reference current) (.reference NativeSupply.negative) NativeSupply.result)
      (by simp [NativeSupply.fragment]))
  rw [amount] at neg enough fits rest left
  rw [funds] at enough rest
  exact ⟨⟨_, total⟩, ⟨amount, funds, rfl, neg, left, rest⟩, enough, fits⟩

def digests (w : Witness) : CallerWitness.Digests := ⟨w.digest "%v75", w.digest "%v138"⟩

theorem caller_rows (checked : CallerWitness.check bytes = Bool.true)
    (sat : FullCircuit.Satisfies ctx hash NativeProgram.expected w streams) {i : Inputs}
    (identity : i.identity.toList.map UInt8.toNat = NativeBytes.identity.bytes w)
    (opening : i.opening.toList.map UInt8.toNat = NativeBytes.secret.bytes w) :
    CallerWitness.Bound (digests w) w ∧ CallerWitness.Ready ctx i (digests w) := by
  obtain ⟨_, previous, _, matched⟩ := CallerWitness.check_sound checked
  have layout := (PrivateTape.check_sound (DebitWitness.check_sound previous).2.1).2.1.2.2
  have rows := selected sat matched
  have account := NativeDerivation.caller layout.1.2.2 layout.2 sat
  have secret := NativeDerivation.opening_secret layout.1.2.2 layout.2 sat
  simp only [NativeDerivation.identityRows, NativeDerivation.secretRows, List.cons_append,
    List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies] at rows
  obtain ⟨⟨idBytes, pre, hashed, valid⟩, idLimbs, highTest, lowTest, ⟨_, pick⟩, final, assertion,
    _, openLimbs, cast, _⟩ := rows
  have callerBytes := Option.some.inj (pre.symm.trans (NativeBytes.Block.packed layout.1.2.2.1 sat))
  subst idBytes
  obtain ⟨both, v146⟩ := tested final assertion
  change w.native "%v145" = one at both
  change w.native "%v143" = bit (decide (w.native sh = w.native "%v77")) at highTest
  change w.native "%v144" = bit (decide (w.native sl = w.native "%v76")) at lowTest
  change w.native "%v145" = if w.native "%v143" = one then w.native "%v144" else zero at pick
  rw [both] at pick
  have first : w.native "%v143" = one := by
    apply Classical.byContradiction
    intro bad
    rw [ite_eq_right bad] at pick
    exact zero_ne_one pick.symm
  rw [ite_eq_left first] at pick
  have second := pick.symm
  have eqHigh := (tested highTest (by rw [first]; exact Ne.symm zero_ne_one)).1
  have eqLow := (tested lowTest (by rw [second]; exact Ne.symm zero_ne_one)).1
  obtain ⟨idLow, idHigh⟩ := limbs (ctx := ctx) (hash := hash) idLimbs
  obtain ⟨openLow, openHigh⟩ := limbs (ctx := ctx) (hash := hash) openLimbs
  have scalarAt : w.exponent "%v141" = maskScalar (w.digest "%v138") := by
    apply Fin.ext
    exact secret.2.2
  refine ⟨⟨?_, rfl, rfl, scalarAt⟩, ⟨?_, valid, ?_, secret.2.1⟩⟩
  · intro n v mem
    simp only [CallerWitness.values, digests, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact eqHigh.trans idHigh
    · exact eqLow.trans idLow
    · exact idLow
    · exact idHigh
    · exact openLow
    · exact openHigh
    · exact first
    · exact second
    · exact both
    · exact v146
  · rw [identity]
    exact hashed
  · rw [opening]
    exact secret.1

theorem epoch_rows (checked : EpochWitness.check bytes = Bool.true)
    (sat : FullCircuit.Satisfies ctx hash NativeProgram.expected w streams) :
    ∃ req : EpochWitness.Epoch, EpochWitness.Bound req req w := by
  obtain ⟨_, _, _, matched⟩ := EpochWitness.check_sound checked
  have rows := selected sat matched
  rw [EpochWitness.rows, List.forall_mem_append] at rows
  have row (r : Instruction) (mem : r ∈ SpendEpoch.fragment.instructions) :
      r.Holds hash w.native := rows.1 (.shared (.scalar r)) (List.mem_map_of_mem mem)
  have width : (w.native SpendEpoch.requested).val < 2 ^ 64 :=
    row (.bits (.reference SpendEpoch.requested) 64) (by simp [SpendEpoch.fragment])
  obtain ⟨same, flag⟩ := tested
    (row (.testEq (.reference SpendEpoch.actual) (.reference SpendEpoch.requested) "%v294")
      (by simp [SpendEpoch.fragment]))
    (row (.assert (.reference "%v294")) (by simp [SpendEpoch.fragment]))
  change w.native SpendEpoch.actual = w.native SpendEpoch.requested at same
  have digest : w.digest "%v158" = littleEndian (w.native SpendEpoch.requested).val 32 :=
    rows.2 _ (List.mem_cons_self ..)
  have packedEpoch := rows.2 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨lo, hi⟩ := limbs (ctx := ctx) (hash := hash) packedEpoch
  have bound : (w.native SpendEpoch.requested).val < 256 ^ 31 := Nat.lt_trans width (by decide)
  obtain ⟨pad, _⟩ := EpochWitness.padded _ 31 bound
  obtain ⟨value, len⟩ := pack_le _ 31 bound
  rw [digest, pad] at lo hi
  rw [low, List.take_left' len, value] at lo
  rw [high, List.getElem?_append_right (by rw [len]; exact Nat.le_refl _), len] at hi
  refine ⟨⟨_, width⟩, (canon _).symm, same.trans (canon _).symm, ?_, lo, hi, digest⟩
  rw [flag]
  simp [bit]

end OpenZeppelinPort.ConfidentialTokenBurnFrom.Recover
