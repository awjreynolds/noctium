import Contract
import Noctium.Testing

open Noctium.Testing
test_interface PrivateClaim

private def root : Nat := 25821717033404137353818241574184270510975026976183277863510674109833920854852
private def nullifier : Nat := 46783603009511029037899874994176246051092040914893813585882044079327075181649
private def root8 : Nat := 49561287936514734615536545778645077353532549560532877805234138173272813727670
private def nullifier8 : Nat := 22748170854543797949199716774594908843172852511129350042425640444140563133378
private def claim := PrivateClaim.claim root 7 nullifier 9 11 13 false true

def tests : List Test := [
  unit "a valid path spends its nullifier once" do
    let paid ← call (← PrivateClaim.deploy root 7) claim
    unless PrivateClaim.spent paid nullifier == some true do throw "missing spent marker"
    discard (refuse paid "nullifier already spent" claim),
  unit "campaign eight has its own root and nullifier" do
    let paid ← call (← PrivateClaim.deploy root8 8) (PrivateClaim.claim root8 8 nullifier8 9 11 13 false true)
    unless PrivateClaim.spent paid nullifier8 == some true do throw "missing campaign eight marker",
  unit "the secret, siblings and both directions determine the root" do
    let s ← PrivateClaim.deploy root 7
    discard (refuse s "computedRoot does not match root"
      (PrivateClaim.claim root 7 nullifier 9 11 13 true true))
    discard (refuse s "computedRoot does not match root"
      (PrivateClaim.claim root 7 nullifier 10 11 13 false true))
    discard (refuse s "computedRoot does not match root"
      (PrivateClaim.claim root 7 nullifier 9 12 13 false true))
    discard (refuse s "computedRoot does not match root"
      (PrivateClaim.claim root 7 nullifier 9 11 14 false true))
    discard (refuse s "computedRoot does not match root"
      (PrivateClaim.claim root 7 nullifier 9 11 13 false false)),
  unit "the nullifier binds the secret to the campaign" do
    let s ← PrivateClaim.deploy root 7
    discard (refuse s "computedNullifier does not match suppliedNullifier"
      (PrivateClaim.claim root 7 (nullifier + 1) 9 11 13 false true)),
  unit "a valid path belongs to the deployed root and campaign" do
    discard (refuse (← PrivateClaim.deploy (root + 1) 7) "claim root changed" claim)
    discard (refuse (← PrivateClaim.deploy root 8) "campaign changed" claim)
]
