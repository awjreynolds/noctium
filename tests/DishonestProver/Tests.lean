import Contract
import Noctium.Testing

open Noctium.Testing
test_interface Split

private def store (account left right : Nat) :=
  Split.store (account := account) (total := left + right) (limit := 900) (mark := [1, 2, 3]) (left := left)
    (right := right) (low := 2) (small := 5) (approved := true) (code := [1, 2, 3])
    (spare := 4) (floor := 1) (odd := 9)

def tests : List Test := [
  unit "sums across calls" do
    let start ← Split.deploy
    let first ← call start (store 1 7 5)
    let next ← call first (store 1 8 6)
    unless Split.sums next 1 == some 26 do throw "sum"
    unless Split.current next == some 14 do throw "current"
]
