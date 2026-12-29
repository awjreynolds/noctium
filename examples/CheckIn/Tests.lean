import Contract
import Noctium.Testing

open Noctium.Testing
test_interface CheckIn

def tests : List Test := [
  unit "one positive visitor per deployment" do
    let empty ← CheckIn.deploy
    unless CheckIn.visitor empty == some 0 do throw "desk already occupied"
    let vacant ← refuse empty "Choose a positive visitor number." (CheckIn.arrive (number := 0))
    let first ← call vacant (CheckIn.arrive (number := 42))
    unless CheckIn.visitor first == some 42 do throw "visitor missing"
    let kept ← refuse first "Already checked in. Read the recorded visitor." (CheckIn.arrive (number := 43))
    unless CheckIn.visitor kept == some 42 do throw "visitor changed"
]
