import Contract
import Noctium.Testing

open Noctium.Testing
test_interface Gate

def tests : List Test := [
  unit "record threshold" do
    let start ← Gate.deploy
    let next ← call start (Gate.claim (minimum := 42) (findSecret := 43))
    unless Gate.last next == some 42 do throw "wrong threshold"
]
