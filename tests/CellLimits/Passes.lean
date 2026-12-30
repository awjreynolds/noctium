import tests.CellLimits.Contract
import tests.CellLimits.AddOneBytes
import proofs.CellCall

namespace TallyProof
open CellTrace

def addOne := Tally.entrypoints[0]'(by decide)

def nodes (values : Nat × Nat) :=
  Fields.nodes [("visits", .uint 4294967295 values.1), ("last", .uint 255 values.2)]

prove_cell_call Tally addOne against AddOneBytes.circuit on Nat × Nat using nodes

run_cmd CellTrace.checkAxioms [``exactCall]

end TallyProof
