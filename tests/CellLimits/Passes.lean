import tests.CellLimits.Contract
import tests.CellLimits.AddOneBytes
import proofs.CellCall

namespace TallyProof
open CellTrace

def addOne := Tally.entrypoints[0]'(by decide)

def nodes (values : Nat × Nat) :=
  Fields.nodes [("visits", .uint 4294967295 values.1), ("last", .uint 255 values.2)]

def ledger (values : Nat × Nat) : Noctium.LedgerState where
  cells := [("visits", .uint 4294967295 values.1), ("last", .uint 255 values.2)]

theorem start (values : Nat × Nat) (visits : values.1 ≤ 4294967295) (last : values.2 ≤ 255) :
    Noctium.EffectCall.encodeState Tally.state (ledger values) = some (nodes values) := by
  refine encode_fields rfl ?_ ?_
  · simp [Fields.Fit, Held.Fits, visits, last]
    decide
  · simp [Fields.In, Held.In, ledger, List.lookup]

prove_cell_call Tally addOne against AddOneBytes.circuit on Nat × Nat using nodes
  starting start

run_cmd CellTrace.checkAxioms [``exactCall]

end TallyProof
