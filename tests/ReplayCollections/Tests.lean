import Contract
import Noctium.Testing

open Noctium.Testing
test_interface Vault

def tests : List Test := [
  unit "collection state across calls" do
    let start ← Vault.deploy (maximum := 10)
    let first ← call start (Vault.deposit (account := 1) (amount := 3) (ticket := 73))
    let next ← call first (Vault.deposit (account := 1) (amount := 4) (ticket := 73))
    unless Vault.balances next 1 == some 7 do throw "sum"
    unless Vault.seen next 1 && !Vault.seen next 2 do throw "membership"
    unless Vault.deposits next == some 2 do throw "count"
    unless Vault.amounts next == some [4, 3] do throw "order"
    unless Vault.history next 1 3 == some true do throw "nested entry"
    unless Vault.last_amount next == some 4 do throw "record"
    discard (refuse next "invalid ticket" (Vault.deposit (account := 1) (amount := 1) (ticket := 74)))
]
