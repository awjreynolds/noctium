import Contract
import Noctium.Testing

open Noctium.Testing
test_interface EligibilityEscrow

private def tag : Nat := 30163380346669859919087905165202891300970602597241572273250994342291082384494

def tests : List Test := [
  unit "the registered beneficiary receives the full escrow once" do
    let s ← EligibilityEscrow.deploy tag 25
    let paid ← call s (EligibilityEscrow.release 7 tag 9)
    unless EligibilityEscrow.payee paid == some 7 && EligibilityEscrow.credited paid == some 25 &&
        EligibilityEscrow.locked paid == some 0 do throw "wrong escrow credit"
    discard (refuse paid "escrow has no funds" (EligibilityEscrow.release 7 tag 9)),
  unit "the credential binds the beneficiary" do
    let s ← EligibilityEscrow.deploy tag 25
    discard (refuse s "credential does not match the beneficiary" (EligibilityEscrow.release 8 tag 9))
    discard (refuse s "credential does not match the beneficiary" (EligibilityEscrow.release 7 tag 10)),
  unit "a valid credential needs the registered tag" do
    discard (refuse (← EligibilityEscrow.deploy (tag + 1) 25) "registered does not match tag"
      (EligibilityEscrow.release 7 tag 9))
]
