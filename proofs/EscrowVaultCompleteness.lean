import proofs.EscrowVaultRelation

namespace Noctium.EscrowVaultRelation

open Verification.NativeRelation EscrowVaultGuards EscrowVaultSelector
open EligibilityEscrowCompositionProof (selector)

private def values (v : Scalar) : List Nat → List Scalar
  | [] => []
  | b :: bs =>
    let product := scalar (256 * v.val)
    let sum := scalar ((scalar b).val + product.val)
    product :: sum :: values sum bs

private def selectorWires (name : String) : Scalar :=
  let i := (List.range 64).findIdx (fun i => wire i == name)
  (values (scalar 186) ((selector.take 30).reverse))[i - 3]?.getD zero

def assignment (h : Hash) (opening beneficiary tag hi lo funded previous : Scalar) : Assignment :=
  install (fun name => if name = "%v63" then h [opening, beneficiary, tag] else selectorWires name)
    opening beneficiary tag hi lo funded previous

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1500000 in
private theorem selector_ok (h : Hash) (opening beneficiary tag hi lo funded previous : Scalar) :
    ∀ op ∈ instructions, op.Holds h (assignment h opening beneficiary tag hi lo funded previous) := by
  change ∀ op ∈ steps (.immediate (scalar 186)) 3
    [158,26,164,92,79,105,48,159,109,221,47,144,255,54,34,112,49,253,117,29,224,209,169,109,227,216,26,40,38,243],
    op.Holds h (assignment h opening beneficiary tag hi lo funded previous)
  simp only [steps, Nat.reduceAdd, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals simp only [Instruction.Holds, Operand.read]
  all_goals apply Fin.ext
  all_goals rfl

theorem satisfies_iff (h : Hash) (opening beneficiary tag hi lo funded previous : Scalar)
    (observed : List (List Scalar)) :
    (∃ w, CircuitSatisfies h program (streams opening beneficiary tag hi lo funded previous) w observed) ↔
    Valid hi lo funded previous ∧
    observed = EscrowVaultGroups.groups hi lo low (h [opening, beneficiary, tag]) funded zero beneficiary := by
  constructor
  · rintro ⟨w, sat⟩
    exact sound h w _ _ _ _ _ _ _ _ sat
  rintro ⟨valid, eq⟩
  let w := assignment h opening beneficiary tag hi lo funded previous
  have guards : CircuitSatisfies h EscrowVaultGuards.program
      (streams opening beneficiary tag hi lo funded previous) w [] :=
    install_satisfies h (fun name => if name = "%v63" then h [opening, beneficiary, tag]
      else selectorWires name) _ _ _ _ _ _ _ valid
  have sat : CircuitSatisfies h program (streams opening beneficiary tag hi lo funded previous)
      w (program.groups w) := by
    refine ⟨?_, guards.publicInputs, guards.privateInputs, rfl⟩
    simp only [program, List.forall_mem_append]
    refine ⟨⟨⟨⟨guards.instructions, ?_⟩, selector_ok h opening beneficiary tag hi lo funded previous⟩, ?_⟩, ?_⟩
    · simp only [route, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      repeat' apply And.intro
      all_goals exact Or.inr rfl
    · simpa only [List.forall_mem_singleton] using (show digest.Holds h w from rfl)
    · simp only [payout, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      repeat' apply And.intro
      all_goals first | exact Or.inr rfl | trivial
  rw [eq, ← (sound h w _ _ _ _ _ _ _ _ sat).2]
  exact ⟨w, sat⟩

end Noctium.EscrowVaultRelation
