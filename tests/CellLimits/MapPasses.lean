import tests.CellLimits.MapContract
import tests.CellLimits.FlipBytes
import proofs.CellCall

namespace LampsProof
open CellTrace

structure State where
  lit : Bool
  entries : List (Noctium.Value × Noctium.Value)
  node : Noctium.EffectCall.Node
  encoded : (Held.map (.uint 255) .bool entries node).Fits

def flip := Lamps.entrypoints[0]'(by decide)

def fields (s : State) : Fields :=
  [("lit", .bool s.lit), ("seen", .map (.uint 255) .bool s.entries s.node)]

def nodes (s : State) := (fields s).nodes

def ledger (s : State) : Noctium.LedgerState where
  cells := [("lit", .bool s.lit)]
  maps := [("seen", s.entries)]

theorem start (s : State) :
    Noctium.EffectCall.encodeState Lamps.state (ledger s) = some (nodes s) := by
  refine encode_fields (fields := fields s) rfl ?_ ?_
  · simp [Fields.Fit, fields, s.encoded, show (Held.bool s.lit).Fits from trivial]
  · simp [Fields.In, fields, Held.In, ledger]

prove_cell_call Lamps flip against FlipBytes.circuit on State using nodes
  starting start

run_cmd CellTrace.checkAxioms [``exactCall, ``start]

end LampsProof
