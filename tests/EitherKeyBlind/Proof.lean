import tests.EitherKeyBlind.Source
import tests.EitherKeyBlind.View

namespace BlindProof

open EitherKeyRules EitherKeyCircuit BlindKernel BlindView

theorem rules : Rules EmergencyStop BlindBytes.circuit := by
  have joined : Joined EmergencyStop.state stop BlindBytes.circuit :=
    ⟨checked, state_encoded rfl, secret_taped rfl,
      BlindSource.source_rules.accepts _ (List.getElem_mem _)⟩
  exact ⟨BlindSource.source_rules, accepts_the_same rfl checked,
    joined.run_has_code c, joined.code_has_run, c, d⟩

theorem rules_with_the_earlier_form : Rules EmergencyStop BlindBytes.circuit ∧
    ViewDependsOnStateAlone BlindBytes.circuit :=
  ⟨rules, earlier_form⟩

run_cmd do
  for root in [``checked, ``decoded, ``rules, ``rules_with_the_earlier_form] do
    let used ← Lean.collectAxioms root
    Lean.logInfo m!"{root}: {used}"
    for assumed in used do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains assumed do
        throwError "unapproved axiom {assumed} in {root}"

end BlindProof
