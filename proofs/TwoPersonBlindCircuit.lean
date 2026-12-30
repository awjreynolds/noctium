import proofs.TwoPersonBlindSource
import proofs.TwoPersonCells
import proofs.CircuitBytes

namespace TwoPersonBlind
open TwoPersonRules TwoPersonCells

theorem ledger_start (s : State) : Noctium.EffectCall.encodeState TwoCodeRelease.state (ledger names s) =
    some (nodes s) := encoded (names := names) (by rfl) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

prove_cell_call TwoCodeRelease approve against CircuitBytes.circuit on State using nodes
  starting ledger_start

theorem same : EitherKeyRules.Same TwoCodeRelease CircuitBytes.circuit := by
  intro call inside _ hash _ _ _ encoded
  cases only inside
  exact Noctium.EffectCall.iff_source checked rfl (CellTrace.context_law _) hash encoded

theorem circuitRules : Exact (TwoPersonRules.Runs CircuitBytes.circuit) := by
  exact rules_for_cells (approve := approve) (publicView := publicView) sourceRules
    (List.getElem_mem _) (by rfl) rfl rfl checked layout (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)

end TwoPersonBlind
