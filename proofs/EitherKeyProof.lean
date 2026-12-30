import proofs.EitherKeyCircuit
import proofs.EitherKeyReader
import proofs.EitherKeySource

namespace EitherKeyProof

open EitherKeyRules

theorem rules : Rules EitherKey EitherKeyBytes.circuit :=
  ⟨EitherKeySource.source_rules, EitherKeyCircuit.accepts_the_same rfl EitherKeyKernel.checked,
    EitherKeyCircuit.circuit_rules (EitherKeySource.source_rules.accepts _ (List.getElem_mem _))⟩

theorem rules_with_the_earlier_form : Rules EitherKey EitherKeyBytes.circuit ∧
    ViewDependsOnStateAlone EitherKeyBytes.circuit :=
  ⟨rules, EitherKeyView.earlier_form⟩

theorem one_outcome_per_code : ∃ view : Switch → View, ∀ H hash s run,
    Runs EitherKeyBytes.circuit H hash s run ↔ ∃ code, Opens H s code ∧
      run = ⟨secretTape code, machine s.stop, [Noctium.Verification.NativeRelation.one], view s⟩ :=
  let ⟨view, fixed⟩ := EitherKeyView.earlier_form
  ⟨view, fun H => exact_with rules.circuit (fixed H)⟩

run_cmd do
  for root in [``EitherKeyKernel.checked, ``rules, ``rules_with_the_earlier_form, ``one_outcome_per_code,
      ``EitherKeyReader.final_from_fields, ``EitherKeyReader.stop_operations,
      ``EitherKeyReader.stop_run_operations] do
    let used ← Lean.collectAxioms root
    Lean.logInfo m!"{root}: {used}"
    for assumed in used do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains assumed do
        throwError "unapproved axiom {assumed} in {root}"

end EitherKeyProof
