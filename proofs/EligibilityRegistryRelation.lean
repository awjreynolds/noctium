import Noctium.Verification.NativeRelation

/-! The native scalar relation for EligibilityRegistry.authorize. Header
arguments, the private credential, and the three public ledger reads occupy
distinct inputs. The output observation is the ordered Impact transcript. -/

namespace Noctium.EligibilityRegistryRelation

open Verification NativeRelation

def program : Program := {
  instructions := [
    .input .private "%input_credential",
    .hash [.immediate (scalar 17), .reference "%input_credential",
      .reference "%input_beneficiary"] "%v0",
    .testEq (.reference "%v0") (.reference "%input_tag") "%v1",
    .assert (.reference "%v1"),
    .input .public "%input_registeredBeneficiary",
    .input .public "%input_registeredTag",
    .input .public "%input_spent",
    .boolean (.reference "%input_spent"),
    .testEq (.reference "%input_registeredBeneficiary") (.reference "%input_beneficiary") "%v2",
    .assert (.reference "%v2"),
    .testEq (.reference "%input_registeredTag") (.reference "%input_tag") "%v3",
    .assert (.reference "%v3"),
    .testEq (.reference "%input_spent") (.immediate zero) "%v4",
    .assert (.reference "%v4"),
    .impact (.immediate one) [.immediate (scalar 48)],
    .impact (.immediate one) [.immediate (scalar 80), .immediate one,
      .immediate (scalar (Field.modulus - 2)), .immediate zero],
    .impact (.immediate one) [.immediate (scalar 12), .immediate one,
      .immediate (scalar (Field.modulus - 2)), .reference "%input_registeredBeneficiary"],
    .impact (.immediate one) [.immediate (scalar 48)],
    .impact (.immediate one) [.immediate (scalar 80), .immediate one,
      .immediate (scalar (Field.modulus - 2)), .immediate one],
    .impact (.immediate one) [.immediate (scalar 12), .immediate one,
      .immediate (scalar (Field.modulus - 2)), .reference "%input_registeredTag"],
    .impact (.immediate one) [.immediate (scalar 48)],
    .impact (.immediate one) [.immediate (scalar 80), .immediate one,
      .immediate (scalar (Field.modulus - 2)), .immediate (scalar 2)],
    .impact (.immediate one) [.immediate (scalar 12), .immediate one,
      .immediate (scalar (Field.modulus - 2)), .reference "%input_spent"],
    .impact (.immediate one) [.immediate (scalar 16), .immediate one, .immediate one,
      .immediate (scalar (Field.modulus - 2)), .immediate (scalar 2)],
    .select (.immediate one) (.immediate one) (.immediate zero) "%v5",
    .impact (.immediate one) [.immediate (scalar 17), .immediate one, .immediate one,
      .immediate (scalar (Field.modulus - 2)), .reference "%v5"],
    .impact (.immediate one) [.immediate (scalar 145)],
    .output []],
  outputArity := 0
  communicationsCommitment := Bool.true
}

def streams (credential registered registeredTag : Scalar) (used : _root_.Bool) : InputStreams :=
  ⟨[registered, registeredTag, bit used], [credential]⟩

/-- Three public reads, the write of true to slot two, then the insert. -/
def groups (registered registeredTag : Scalar) (used : _root_.Bool) : List (List Scalar) :=
  let field := scalar (Field.modulus - 2)
  [[scalar 48], [scalar 80, one, field, zero], [scalar 12, one, field, registered],
   [scalar 48], [scalar 80, one, field, one], [scalar 12, one, field, registeredTag],
   [scalar 48], [scalar 80, one, field, scalar 2], [scalar 12, one, field, bit used],
   [scalar 16, one, one, field, scalar 2], [scalar 17, one, one, field, one], [scalar 145]]

theorem program_skips (w : Assignment) : program.skips w = List.replicate 12 none := by rfl

theorem program_returns (w : Assignment) : program.returns w = [] := by rfl

private def witness (credential beneficiary tag : Scalar) : Assignment
  | "%input_credential" => credential
  | "%input_beneficiary" | "%input_registeredBeneficiary" => beneficiary
  | "%input_tag" | "%input_registeredTag" | "%v0" => tag
  | "%input_spent" => zero
  | _ => one

/-- Soundness quantifies over arbitrary assignments. In the reverse direction
the credential equation supplies the hash result and all four checks pass. -/
theorem satisfies_iff (hash : Hash) (credential beneficiary tag registered registeredTag : Scalar)
    (used : _root_.Bool) (publicGroups : List (List Scalar)) :
    (∃ w : Assignment,
      CircuitSatisfies hash program (streams credential registered registeredTag used) w publicGroups ∧
      w "%input_beneficiary" = beneficiary ∧ w "%input_tag" = tag) ↔
    hash [scalar 17, credential, beneficiary] = tag ∧ registered = beneficiary ∧
      registeredTag = tag ∧ used = false ∧ publicGroups = groups registered registeredTag used := by
  constructor
  · rintro ⟨w, sat, beneficiaryAt, tagAt⟩
    have privateAt : [w "%input_credential"] = [credential] := sat.privateInputs
    have publicAt : [w "%input_registeredBeneficiary", w "%input_registeredTag", w "%input_spent"] =
        [registered, registeredTag, bit used] := sat.publicInputs
    simp only [List.cons.injEq, and_true] at privateAt publicAt
    obtain ⟨registeredAt, registeredTagAt, spentAt⟩ := publicAt
    have constraints := sat.instructions
    simp [program, Instruction.Holds, Operand.read, zero_ne_one.symm, privateAt,
      beneficiaryAt, tagAt, registeredAt, registeredTagAt, spentAt] at constraints
    obtain ⟨hashed, hashTest, hashPass, _, beneficiaryTest, beneficiaryPass,
      tagTest, tagPass, usedTest, usedPass, write⟩ := constraints
    have verified := test_eq_assert_sound _ _ _ hashTest hashPass
    rw [hashed] at verified
    have spent := test_eq_assert_sound _ _ _ usedTest usedPass
    have unused : used = false := by
      cases used with
      | false => rfl
      | true => exact absurd spent zero_ne_one.symm
    refine ⟨verified, test_eq_assert_sound _ _ _ beneficiaryTest beneficiaryPass,
      test_eq_assert_sound _ _ _ tagTest tagPass, unused, ?_⟩
    rw [← sat.groups]
    simp [program, Program.groups, Operand.read, registeredAt, registeredTagAt, spentAt, write, groups]
  · rintro ⟨hashed, rfl, rfl, rfl, rfl⟩
    refine ⟨witness credential registered registeredTag, ⟨?_, rfl, rfl, rfl⟩, rfl, rfl⟩
    simp [program, Instruction.Holds, Operand.read, witness, hashed, bit, zero_ne_one.symm]

end Noctium.EligibilityRegistryRelation
