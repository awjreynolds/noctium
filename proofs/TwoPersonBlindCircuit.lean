import proofs.TwoPersonBlindSource
import proofs.TwoPersonCells
import proofs.CircuitBytes

namespace TwoPersonBlind
open TwoPersonRules TwoPersonCells

prove_cell_call TwoCodeRelease approve against CircuitBytes.circuit on State using nodes

theorem circuitRules : Exact (TwoPersonRules.Runs CircuitBytes.circuit) := by
  exact rules_for_cells (approve := approve) (publicView := publicView) sourceRules
    (List.getElem_mem _) (by rfl) rfl rfl checked layout (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)

end TwoPersonBlind
