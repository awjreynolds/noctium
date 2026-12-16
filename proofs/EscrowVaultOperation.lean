import proofs.EscrowVaultIdentity
import proofs.EscrowVaultSchedule

namespace Noctium.EscrowVaultOperation

open Verification NativeRelation NativeState EscrowVaultPayout EscrowVaultExecution
open EscrowVaultGuards (Valid streams)
open EscrowVaultIdentity (check suffix)
open EscrowVaultSchedule (context environment referencePlan)

def evaluate (plan : ArtifactBytes.Bytes) (funded previous recipient : Scalar) :=
  ImpactPlanAgreement.evaluatePlan 2 context (environment funded previous recipient)
    (suffix (ArtifactBytes.tree plan))

/-- Decode and evaluate the scalar payout from the actual plan. The caller
supplies the entering address limbs and the public kernel claim. This relation
does not authenticate the child contract or simulate the kernel's claim set. -/
def Accepted (plan : ArtifactBytes.Bytes) (h : Hash) (opening beneficiary tag : Scalar)
    (frame : Slot) (hi lo locked credited payee selector commitment funded previous recipient : Scalar)
    (after : Machine) : Prop :=
  ∃ a b w ops,
    evaluate plan funded previous recipient = some ops ∧
    CircuitSatisfies h EscrowVaultRelation.program (streams opening beneficiary tag a b funded previous)
      w (prefixGroups hi lo selector commitment ++ NativeState.groups ops) ∧
    run ops (initial frame locked credited payee) = some after

theorem preservation {plan call : ArtifactBytes.Bytes}
    (cert : check referencePlan plan call = Bool.true)
    (h : Hash) (opening beneficiary tag : Scalar) (frame : Slot)
    (hi lo locked credited payee selector commitment funded previous recipient : Scalar)
    (after : Machine) :
    Accepted plan h opening beneficiary tag frame hi lo locked credited payee selector commitment
        funded previous recipient after ↔
    Valid hi lo locked credited ∧ selector = EscrowVaultSelector.low ∧
    commitment = h [opening, beneficiary, tag] ∧ funded = locked ∧ previous = credited ∧
    recipient = beneficiary ∧ after = successor frame locked credited beneficiary := by
  have matched := (EscrowVaultIdentity.certified cert).2.2.2.1
  constructor
  · rintro ⟨a, b, w, ops, evaluated, sat, ran⟩
    have valid := (EscrowVaultRelation.sound h w _ _ _ _ _ _ _ _ sat).1
    have same := EscrowVaultSchedule.evaluate _ matched funded previous recipient
      valid.fundedWidth valid.previousWidth
    have eq := Option.some.inj (evaluated.symm.trans same)
    subst ops
    exact (execution_iff h opening beneficiary tag frame hi lo locked credited payee
      selector commitment funded previous recipient after).mp
        ⟨⟨a, b, funded, previous, w, sat⟩, ran⟩
  · rintro ⟨valid, sel, digest, amount, prior, paid, result⟩
    subst selector commitment funded previous recipient after
    have sat := (EscrowVaultRelation.satisfies_iff h opening beneficiary tag hi lo locked credited
      (transcript hi lo EscrowVaultSelector.low (h [opening, beneficiary, tag])
        locked credited beneficiary)).mpr ⟨valid, by rw [transcript_eq, valid.empty]⟩
    obtain ⟨w, sat⟩ := sat
    exact ⟨hi, lo, w, _, EscrowVaultSchedule.evaluate _ matched locked credited beneficiary
      valid.fundedWidth valid.previousWidth, sat, execution frame locked credited payee beneficiary⟩

theorem replay_rejected {plan call : ArtifactBytes.Bytes}
    (cert : check referencePlan plan call = Bool.true)
    (h : Hash) (opening beneficiary tag : Scalar) (frame : Slot)
    (hi lo credited payee selector commitment funded previous recipient : Scalar)
    (after : Machine) :
    ¬ Accepted plan h opening beneficiary tag frame hi lo zero credited payee selector commitment
        funded previous recipient after := by
  intro accepted
  have valid := ((preservation cert h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp accepted).1
  exact (Nat.lt_irrefl 0) valid.positive

end Noctium.EscrowVaultOperation
