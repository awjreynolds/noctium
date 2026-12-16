import Noctium.Verification.NativeRelation

/-! The first sixteen native EscrowVault.release instructions read both
ordered tapes and enforce the target widths and the one-use funding guard.
The suffix computes the commitment and emits all public Impact groups. -/

namespace Noctium.EscrowVaultGuards

open Verification NativeRelation

def rows : List Instruction := [
  .input .private "%input_opening",
  .input .private "%input_beneficiary",
  .input .private "%input_tag",
  .input .public "%input__noctium_bytes_target_0",
  .bits (.reference "%input__noctium_bytes_target_0") 8,
  .input .public "%input__noctium_bytes_target_1",
  .bits (.reference "%input__noctium_bytes_target_1") 248,
  .input .public "%input_funded",
  .bits (.reference "%input_funded") 64,
  .input .public "%input_previousCredit",
  .bits (.reference "%input_previousCredit") 64,
  .testEq (.reference "%input_funded") (.immediate zero) "%v0",
  .testEq (.reference "%v0") (.immediate zero) "%v1",
  .assert (.reference "%v1"),
  .testEq (.reference "%input_previousCredit") (.immediate zero) "%v2",
  .assert (.reference "%v2")]

def program : Program := ⟨rows, 0, Bool.true⟩

def streams (opening beneficiary tag hi lo funded previous : Scalar) : InputStreams :=
  ⟨[hi, lo, funded, previous], [opening, beneficiary, tag]⟩

structure Inputs (w : Assignment) (opening beneficiary tag hi lo funded previous : Scalar) : Prop where
  opening : w "%input_opening" = opening
  beneficiary : w "%input_beneficiary" = beneficiary
  tag : w "%input_tag" = tag
  hi : w "%input__noctium_bytes_target_0" = hi
  lo : w "%input__noctium_bytes_target_1" = lo
  funded : w "%input_funded" = funded
  previous : w "%input_previousCredit" = previous

structure Valid (hi lo funded previous : Scalar) : Prop where
  hiWidth : hi.val < 2 ^ 8
  loWidth : lo.val < 2 ^ 248
  fundedWidth : funded.val < 2 ^ 64
  previousWidth : previous.val < 2 ^ 64
  positive : 0 < funded.val
  empty : previous = zero

/-- Both directions keep the assignment fixed, including the three guard
outputs. No other wire in the release circuit is constrained here. -/
theorem satisfies_iff (hash : Hash) (w : Assignment)
    (opening beneficiary tag hi lo funded previous : Scalar) :
    CircuitSatisfies hash program (streams opening beneficiary tag hi lo funded previous) w [] ↔
    Inputs w opening beneficiary tag hi lo funded previous ∧ Valid hi lo funded previous ∧
      w "%v0" = zero ∧ w "%v1" = one ∧ w "%v2" = one := by
  constructor
  · intro sat
    have priv : [w "%input_opening", w "%input_beneficiary", w "%input_tag"] =
        [opening, beneficiary, tag] := sat.privateInputs
    have pub : [w "%input__noctium_bytes_target_0", w "%input__noctium_bytes_target_1",
        w "%input_funded", w "%input_previousCredit"] = [hi, lo, funded, previous] :=
      sat.publicInputs
    simp only [List.cons.injEq, and_true] at priv pub
    obtain ⟨openingAt, beneficiaryAt, tagAt⟩ := priv
    obtain ⟨hiAt, loAt, fundedAt, previousAt⟩ := pub
    have constraints := sat.instructions
    simp [program, rows, Instruction.Holds, Operand.read, hiAt, loAt, fundedAt, previousAt]
      at constraints
    obtain ⟨hiWidth, loWidth, fundedWidth, previousWidth, first, second, fundedPass,
      last, previousPass⟩ := constraints
    have v0 := test_eq_assert_sound _ _ _ second fundedPass
    have empty := test_eq_assert_sound _ _ _ last previousPass
    have nonzero : funded ≠ zero := by
      intro same
      rw [v0, same] at first
      simp [bit, zero_ne_one] at first
    have positive : 0 < funded.val :=
      Nat.pos_of_ne_zero (fun h => nonzero (Fin.ext h))
    refine ⟨⟨openingAt, beneficiaryAt, tagAt, hiAt, loAt, fundedAt, previousAt⟩,
      ⟨hiWidth, loWidth, fundedWidth, previousWidth, positive, empty⟩, v0, ?_, ?_⟩
    · simpa [v0, bit] using second
    · simpa [empty, bit] using last
  · rintro ⟨inputs, valid, v0, v1, v2⟩
    have nonzero : funded ≠ zero := fun h => Nat.ne_of_gt valid.positive (congrArg Fin.val h)
    refine ⟨?_, ?_, ?_, rfl⟩
    · simp [program, rows, Instruction.Holds, Operand.read, inputs.hi, inputs.lo,
        inputs.funded, inputs.previous, valid.hiWidth, valid.loWidth, valid.fundedWidth,
        valid.empty, nonzero, v0, v1, v2, bit, zero_ne_one.symm, show zero.val < 2 ^ 64 by decide]
    · change [w "%input__noctium_bytes_target_0", w "%input__noctium_bytes_target_1",
        w "%input_funded", w "%input_previousCredit"] = [hi, lo, funded, previous]
      rw [inputs.hi, inputs.lo, inputs.funded, inputs.previous]
    · change [w "%input_opening", w "%input_beneficiary", w "%input_tag"] =
        [opening, beneficiary, tag]
      rw [inputs.opening, inputs.beneficiary, inputs.tag]

/-- Install the seven inputs and the successful guard outputs. -/
def install (base : Assignment) (opening beneficiary tag hi lo funded previous : Scalar) :
    Assignment
  | "%input_opening" => opening
  | "%input_beneficiary" => beneficiary
  | "%input_tag" => tag
  | "%input__noctium_bytes_target_0" => hi
  | "%input__noctium_bytes_target_1" => lo
  | "%input_funded" => funded
  | "%input_previousCredit" => previous
  | "%v0" => zero
  | "%v1" | "%v2" => one
  | other => base other

theorem install_satisfies (hash : Hash) (base : Assignment)
    (opening beneficiary tag hi lo funded previous : Scalar) (valid : Valid hi lo funded previous) :
    CircuitSatisfies hash program (streams opening beneficiary tag hi lo funded previous)
      (install base opening beneficiary tag hi lo funded previous) [] :=
  (satisfies_iff hash _ opening beneficiary tag hi lo funded previous).mpr
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, valid, rfl, rfl, rfl⟩

theorem exists_iff (hash : Hash) (opening beneficiary tag hi lo funded previous : Scalar) :
    (∃ w, CircuitSatisfies hash program (streams opening beneficiary tag hi lo funded previous) w []) ↔
      Valid hi lo funded previous := by
  constructor
  · rintro ⟨w, sat⟩
    exact ((satisfies_iff hash w opening beneficiary tag hi lo funded previous).mp sat).2.1
  · intro valid
    exact ⟨_, install_satisfies hash (fun _ => zero) opening beneficiary tag hi lo funded previous valid⟩

end Noctium.EscrowVaultGuards
