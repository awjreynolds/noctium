import proofs.EscrowVaultCompleteness
import proofs.EscrowVaultPayout

namespace Noctium.EscrowVaultExecution

open Verification NativeRelation NativeState EscrowVaultPayout
open EscrowVaultGuards (Valid streams)

/-- The Bytes32 route is outside the scalar machine. Its two limbs come
from the entering registry cell. The claim supplies its own digest. -/
def prefixGroups (hi lo selector commitment : Scalar) : List (List Scalar) :=
  [[scalar 48], [scalar 80, one, scalar (Field.modulus - 2), zero],
   [scalar 12, one, scalar 32, hi, lo], [scalar 64], [scalar 128, one, one, scalar 3],
   [scalar 48], [scalar 4],
   [scalar 16, one, scalar 3, scalar 32, scalar 32, scalar (Field.modulus - 2),
    hi, lo, scalar 45, selector, commitment],
   [scalar 23, scalar 160], [scalar 16, zero], [scalar 162], [scalar 64]]

def transcript (hi lo selector commitment funded previous recipient : Scalar) :=
  prefixGroups hi lo selector commitment ++ NativeState.groups (operations funded previous recipient)

theorem transcript_eq (hi lo selector commitment funded previous recipient : Scalar) :
    transcript hi lo selector commitment funded previous recipient =
      EscrowVaultGroups.groups hi lo selector commitment funded previous recipient := rfl

/-- The assignment and its read tapes are existential. Independently supplied
ledger reads, claim fields and recipient must match the same public transcript. -/
def Executes (h : Hash) (opening beneficiary tag : Scalar) (frame : Slot)
    (hi lo locked credited payee selector commitment funded previous recipient : Scalar)
    (after : Machine) : Prop :=
  (∃ a b f p w, CircuitSatisfies h EscrowVaultRelation.program
    (streams opening beneficiary tag a b f p) w
    (transcript hi lo selector commitment funded previous recipient)) ∧
  run (operations funded previous recipient) (initial frame locked credited payee) = some after

theorem execution_iff (h : Hash) (opening beneficiary tag : Scalar) (frame : Slot)
    (hi lo locked credited payee selector commitment funded previous recipient : Scalar)
    (after : Machine) :
    Executes h opening beneficiary tag frame hi lo locked credited payee selector commitment
      funded previous recipient after ↔
    Valid hi lo locked credited ∧ selector = EscrowVaultSelector.low ∧
    commitment = h [opening, beneficiary, tag] ∧ funded = locked ∧ previous = credited ∧
    recipient = beneficiary ∧ after = successor frame locked credited beneficiary := by
  constructor
  · rintro ⟨⟨a, b, f, p, w, sat⟩, ran⟩
    obtain ⟨rf, rp, result⟩ := reads_exact ran
    obtain ⟨valid, fields⟩ := EscrowVaultRelation.sound h w _ _ _ _ _ _ _ _ sat
    rw [transcript_eq] at fields
    obtain ⟨rfl, rfl, sel, digest, amount, empty, paid⟩ := EscrowVaultGroups.groups_injective fields
    have prior := empty.trans valid.empty.symm
    rw [← amount, ← prior, rf, rp] at valid
    rw [paid] at result
    exact ⟨valid, sel, digest, rf, rp, paid, result⟩
  · rintro ⟨valid, sel, digest, amount, prior, paid, result⟩
    subst selector commitment funded previous recipient after
    refine ⟨⟨hi, lo, locked, credited, ?_⟩, execution frame locked credited payee beneficiary⟩
    apply (EscrowVaultRelation.satisfies_iff h _ _ _ _ _ _ _ _).mpr
    exact ⟨valid, by rw [transcript_eq, valid.empty]⟩

end Noctium.EscrowVaultExecution
