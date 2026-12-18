import tests.modules.ConcreteLedger
import Noctium.Frontend

-- Compile the concrete model in its own Lean process under the same artifact
-- names. The production compiler checks the circuits, contract and disclosure.
open Noctium ModuleLedgerFixture

def ModuleLedger : Contract := concrete
def nlm_6651428669748636745_circuit_0 := reader.circuit
def nlm_10050450035032114194_circuit_1 := (update "againUpdate").circuit
def nlm_725578888040161805_circuit_1 := different.circuit

run_cmd do
  for (declName, ty) in [(`nlm_6651428669748636745_circuit_0, Ty.native),
      (`nlm_10050450035032114194_circuit_1, Ty.native),
      (`nlm_725578888040161805_circuit_1, Ty.uint 255)] do
    Lean.modifyEnv fun env => circuitRegistry.addEntry env {
      declName, inputs := [("value", ty)], publicInputs := [("value", ty)], outputs := [("result", ty)]}
  Lean.modifyEnv fun env => contractRegistry.addEntry env `ModuleLedger
