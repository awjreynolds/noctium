import tests.EitherKeyBlind.Contract
import proofs.EitherKeySource

namespace BlindSource

open EitherKeyRules EitherKeySource Noctium.Verification.Entry

def stop := EmergencyStop.entrypoints[0]'(by decide)

theorem stop_facts : StopsByCode stop "success" where
  facts H around s before args outputs after stores ran := by open_stop_run
  runs H around s before code stores opens := by accept_stop_run

theorem interface : Interface EmergencyStop := by stop_interface

theorem first_state : FirstState EmergencyStop := by stop_first_state

theorem source_rules : SourceRules EmergencyStop :=
  source_rules_of interface first_state rfl stop_facts

end BlindSource
