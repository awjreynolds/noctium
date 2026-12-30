import tests.CellSwitch.State
import tests.CellSwitch.SwitchOnBytes

namespace SwitchProof

def switchOn := Switch.entrypoints[0]'(by decide)

prove_cell_call Switch switchOn against SwitchOnBytes.circuit on State using nodes
  starting start

end SwitchProof
