import tests.CellGate.State
import tests.CellGate.EnterBytes

namespace GateProof

def enter := Gate.entrypoints[0]'(by decide)

prove_cell_call Gate enter against EnterBytes.circuit on State using nodes starting start

end GateProof
