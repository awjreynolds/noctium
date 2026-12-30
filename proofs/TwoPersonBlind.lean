import proofs.TwoPersonBlindCircuit
import proofs.TwoPersonBlindHistory

namespace TwoPersonBlind

theorem rules : TwoPersonRules.Rules TwoCodeRelease CircuitBytes.circuit :=
  ⟨⟨names, sourceRules⟩, same, circuitRules, historyRule⟩

run_cmd CellTrace.checkAxioms [``rules]

end TwoPersonBlind
