import Contract
import Noctium.Testing

open Noctium.Testing
test_interface PrivateStateCounter

private def update (n : Nat) (commitUpdate : Bool) :=
  PrivateStateCounter.advance (expected := n) (commitUpdate := commitUpdate) (nextValue := n)

def tests : List Test := [
  unit "stage only on acceptance" do
    let start ← PrivateStateCounter.deploy (Wallet_saved := 0)
    let first ← call start (update 1 true)
    let kept ← refuse first "cancelled" (update 2 false)
    unless PrivateStateCounter.Wallet_saved kept == some 1 do throw "private rollback"
    let next ← call kept (update 2 true)
    unless PrivateStateCounter.Wallet_saved next == some 2 do throw "private commit"
    unless PrivateStateCounter.count next == some 2 do throw "public commit"
]
