import Contract
import Noctium.Testing

open Noctium.Testing
test_interface PrivateClaim

private def root : Nat := 25821717033404137353818241574184270510975026976183277863510674109833920854852
private def nullifier : Nat := 46783603009511029037899874994176246051092040914893813585882044079327075181649
private def claim := PrivateClaim.claim root 7 nullifier 9 11 13 false true

def tests : List Test := [
  unit "a valid path spends its nullifier once" do
    let paid ← call (← PrivateClaim.deploy root 7) claim
    unless PrivateClaim.spent paid nullifier == some true do throw "missing spent marker"
    discard (refuse paid "nullifier already spent" claim),
  unit "path direction and nullifier bind the secret" do
    let s ← PrivateClaim.deploy root 7
    discard (refuse s "computedRoot does not match root"
      (PrivateClaim.claim root 7 nullifier 9 11 13 true true))
    discard (refuse s "computedNullifier does not match suppliedNullifier"
      (PrivateClaim.claim root 7 (nullifier + 1) 9 11 13 false true)),
  unit "a valid path belongs to the deployed root and campaign" do
    discard (refuse (← PrivateClaim.deploy (root + 1) 7) "claim root changed" claim)
    discard (refuse (← PrivateClaim.deploy root 8) "campaign changed" claim)
]
