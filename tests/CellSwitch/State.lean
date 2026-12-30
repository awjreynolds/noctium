import tests.CellSwitch.Contract
import proofs.CellCall

namespace SwitchProof
open EitherKeyRules (Bytes32)
open CellTrace

structure State where
  lock : Bytes32
  opened : Bool
  level : Nat

def fields (s : State) : Fields :=
  [("lock", .bytes s.lock), ("opened", .bool s.opened), ("level", .uint 255 s.level)]

def nodes (s : State) := (fields s).nodes

def ledger (s : State) : Noctium.LedgerState where
  cells := [("lock", .bytes 32 s.lock.bytes), ("opened", .bool s.opened),
    ("level", .uint 255 s.level)]

theorem declared (s : State) : (fields s).Declared Switch.state := rfl

theorem fit (s : State) (small : s.level ≤ 255) : (fields s).Fit := by
  simp [Fields.Fit, fields, Held.Fits, small]
  decide

theorem held (s : State) : (fields s).In (ledger s) := by
  simp [Fields.In, fields, Held.In, ledger, List.lookup]

theorem start (s : State) (small : s.level ≤ 255) :
    Noctium.EffectCall.encodeState Switch.state (ledger s) = some (nodes s) :=
  encode_fields (declared s) (fit s small) (held s)

end SwitchProof
