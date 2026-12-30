import Contract
import Noctium.Testing

open Noctium.Testing NoctiumExamples
test_interface PrivateStateCounter

def tests : List Test := [
  unit "each accepted increment commits the wallet and ledger together" do
    let s ← call (← PrivateStateCounter.deploy 0) (PrivateStateCounter.advance 1 1)
    let t ← call s (PrivateStateCounter.advance 2 2)
    unless PrivateStateCounter.count t == some 2 && t.wallet != s.wallet do
      throw "counter did not advance",
  unit "a stale wallet keeps its previous value after ledger refusal" do
    let s ← PrivateStateCounter.deploy 8
    let t ← refuse s "counter does not match expected increment" (PrivateStateCounter.advance 9 9)
    unless t.wallet == s.wallet && PrivateStateCounter.count t == some 0 do
      throw "refused increment changed state"
]
