import tests.EitherKeyBlind.Source
import tests.EitherKeyBlind.View

namespace BlindProof

open EitherKeyRules EitherKeyCircuit BlindKernel BlindView

theorem rules : Rules EmergencyStop BlindBytes.circuit := by
  refine ⟨BlindSource.source_rules, accepts_the_same rfl checked, ?_⟩
  join_stop_rules EmergencyStop against BlindBytes.circuit from BlindKernel, BlindView
    using BlindSource.source_rules.accepts _ (List.getElem_mem _)

theorem rules_with_the_earlier_form : Rules EmergencyStop BlindBytes.circuit ∧
    ViewDependsOnStateAlone BlindBytes.circuit :=
  ⟨rules, earlier_form⟩

run_cmd SlotTrace.checkAxioms [``checked, ``decoded, ``rules, ``rules_with_the_earlier_form]

end BlindProof
