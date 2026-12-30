import tests.CellGate.Contract
import proofs.CellCall

namespace GateProof
open EitherKeyRules (Bytes32)
open CellTrace

structure State where
  lock : Bytes32
  visits : Nat

def fields (s : State) : Fields :=
  [("lock", .bytes s.lock), ("visits", .uint 4294967295 s.visits)]

def nodes (s : State) := (fields s).nodes

def ledger (s : State) : Noctium.LedgerState where
  cells := [("lock", .bytes 32 s.lock.bytes), ("visits", .uint 4294967295 s.visits)]

theorem declared (s : State) : (fields s).Declared Gate.state := rfl

theorem fit (s : State) (small : s.visits ≤ 4294967295) : (fields s).Fit := by
  simp [Fields.Fit, fields, Held.Fits, small]
  decide

theorem held (s : State) : (fields s).In (ledger s) := by
  simp [Fields.In, fields, Held.In, ledger, List.lookup]

theorem start (s : State) (small : s.visits ≤ 4294967295) :
    Noctium.EffectCall.encodeState Gate.state (ledger s) = some (nodes s) :=
  encode_fields (declared s) (fit s small) (held s)

end GateProof
