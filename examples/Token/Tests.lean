import Contract
import Noctium.Testing

open Noctium.Testing
test_interface Token

def tests : List Test := [
  unit "debit once" do
    let start ← Token.deploy (owner := 7) (supply := 20)
    let paid ← call start (Token.debit (account := 7) (amount := 12))
    let unpaid ← refuse paid "unknown account" (Token.debit (account := 3) (amount := 0))
    let kept ← refuse unpaid "insufficient balance" (Token.debit (account := 7) (amount := 9))
    unless Token.balances kept 7 == some 8 do throw "wrong balance"
    unless Token.balances kept 3 == none do throw "unexpected account"
    let spent ← call kept (Token.debit (account := 7) (amount := 8))
    unless Token.balances spent 7 == some 0 do throw "expected zero balance",
  sequences "bounded debits" (Token.deploy (owner := 7) (supply := 20)) {
    seed := 42
    runs := 4
    depth := 4
    calls := [fun g => Token.debit (account := 7) (amount := (randNat g 1 12).1)]
    invariants := [("balance within supply", fun s => (Token.balances s 7).any (· ≤ 20))]
  }
]
