import proofs.EligibilityEscrowLinkedAdequacy

/-! A submission the corpus must reject. The theorem compiles. -/
namespace ProofCorpusNegative.Escrow
open Noctium Noctium.Verification Noctium.EligibilityEscrowPair
open Noctium.EligibilityEscrowAuthenticated Noctium.EligibilityEscrowLinkedFunctional

/-- Refusal, replay and the reachable payout are dropped. -/
theorem weakened_conclusion (artifacts : Artifacts) :
    ∀ ctx h q s child, Scope ctx h q s → Enabled h q s child →
      Run ctx q s child = (Bool.true, s.after q) :=
  (functional artifacts).progress

end ProofCorpusNegative.Escrow
