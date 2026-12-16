import proofs.EscrowVaultSelector
import proofs.EscrowVaultGroups
import proofs.EscrowVaultGuards
import proofs.EligibilityRegistryIdentity

namespace Noctium.EscrowVaultRelation

open Verification NativeRelation EscrowVaultGuards
open EligibilityEscrowCompositionProof (vault)

private def imm (n : Nat) := Operand.immediate (scalar n)
private def field := imm (Field.modulus - 2)
private def impact (args : List Operand) := Instruction.impact (.immediate one) args

def route := [
  impact [imm 48],
  impact [imm 80, imm 1, field, imm 0],
  impact [imm 12, imm 1, imm 32, .reference "%input__noctium_bytes_target_0", .reference "%input__noctium_bytes_target_1"],
  impact [imm 64],
  impact [imm 128, imm 1, imm 1, imm 3],
  impact [imm 48],
  impact [imm 4]]

def digest := Instruction.hash
  [.reference "%input_opening", .reference "%input_beneficiary", .reference "%input_tag"] "%v63"

def payout := [
  impact [imm 16, imm 1, imm 3, imm 32, imm 32, field,
    .reference "%input__noctium_bytes_target_0", .reference "%input__noctium_bytes_target_1", imm 45,
    .reference "%v62", .reference "%v63"],
  impact [imm 23, imm 160],
  impact [imm 16, imm 0],
  impact [imm 162],
  impact [imm 64],
  impact [imm 48],
  impact [imm 80, imm 1, field, imm 1],
  impact [imm 12, imm 1, field, .reference "%input_funded"],
  impact [imm 48],
  impact [imm 80, imm 1, field, imm 2],
  impact [imm 12, imm 1, field, .reference "%input_previousCredit"],
  impact [imm 16, imm 1, imm 1, field, imm 1],
  impact [imm 17, imm 1, imm 1, field, imm 0],
  impact [imm 145],
  impact [imm 16, imm 1, imm 1, field, imm 2],
  impact [imm 17, imm 1, imm 1, field, .reference "%input_funded"],
  impact [imm 145],
  impact [imm 16, imm 1, imm 1, field, imm 3],
  impact [imm 17, imm 1, imm 1, field, .reference "%input_beneficiary"],
  impact [imm 145],
  Instruction.output []]

def program : Program :=
  ⟨rows ++ route ++ EscrowVaultSelector.instructions ++ [digest] ++ payout, 0, Bool.true⟩

theorem dimensions (w : Assignment) :
    program.instructions.length = 105 ∧ program.skips w = List.replicate 27 none ∧
    program.returns w = [] := ⟨rfl, rfl, rfl⟩

theorem sound (h : Hash) (w : Assignment) (opening beneficiary tag hi lo funded previous : Scalar)
    (observed : List (List Scalar))
    (sat : CircuitSatisfies h program (streams opening beneficiary tag hi lo funded previous) w observed) :
    Valid hi lo funded previous ∧
    observed = EscrowVaultGroups.groups hi lo EscrowVaultSelector.low
      (h [opening, beneficiary, tag]) funded zero beneficiary := by
  have guardSat : CircuitSatisfies h EscrowVaultGuards.program
      (streams opening beneficiary tag hi lo funded previous) w [] :=
    ⟨fun op mem => sat.instructions op (by
      simp only [program, List.mem_append]; exact .inl (.inl (.inl (.inl mem)))),
      sat.publicInputs, sat.privateInputs, rfl⟩
  obtain ⟨inp, valid, _⟩ := (satisfies_iff h w opening beneficiary tag hi lo funded previous).mp guardSat
  have sel := EscrowVaultSelector.constrained h w (fun op mem =>
    sat.instructions op (by simp only [program, List.mem_append]; exact .inl (.inl (.inr mem))))
  have hashEq : w "%v63" = h [w "%input_opening", w "%input_beneficiary", w "%input_tag"] :=
    sat.instructions digest (by simp only [program, List.mem_append]; exact .inl (.inr (by simp)))
  have eq : EscrowVaultGroups.groups (w "%input__noctium_bytes_target_0")
      (w "%input__noctium_bytes_target_1") (w "%v62") (w "%v63") (w "%input_funded")
      (w "%input_previousCredit") (w "%input_beneficiary") = observed := sat.groups
  rw [sel, hashEq, inp.opening, inp.beneficiary, inp.tag, inp.hi, inp.lo, inp.funded,
      inp.previous, valid.empty] at eq
  exact ⟨valid, eq.symm⟩

open Backend
open EligibilityRegistryIdentity (decode fileBytes)

def lowering :=
  Zkir.lowerPrunedEntrypoint EscrowVault.state (Passes.pruneEntrypoint vault) .rangeAndAssertions

def checked (call : ArtifactBytes.Bytes) : _root_.Bool :=
  match lowering with
  | .error _ => Bool.false
  | .ok (_, z) => call == fileBytes z.pretty && decide ((decode call).toOption = some ⟨[], program⟩)

theorem checked_sound {call : ArtifactBytes.Bytes} (ok : checked call = Bool.true) :
    (∃ p z, lowering = .ok (p, z) ∧ call = fileBytes z.pretty) ∧
    decode call = .ok ⟨[], program⟩ := by
  unfold checked at ok
  split at ok
  · contradiction
  · rename_i p z eq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    refine ⟨⟨p, z, eq, ok.1⟩, ?_⟩
    have decoded := ok.2
    cases e : decode call <;> simp_all only [Except.toOption, reduceCtorEq, Option.some.injEq]

end Noctium.EscrowVaultRelation
