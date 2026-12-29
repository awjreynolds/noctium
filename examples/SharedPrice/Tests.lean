import Contract
import Noctium.Testing

open Noctium.Testing
test_interface SharedPrice

private def update (seen next : Nat) :=
  SharedPrice.reprice (seen := seen) (next := next)

private def store (before : Snapshot SharedPrice) (seen next : Nat) :
    Check (Snapshot SharedPrice) := do
  let after ← call before (update seen next)
  unless SharedPrice.price after == some next do throw s!"expected price {next}"
  return after

def tests : List Test := [
  unit "reject stale price" do
    let kept ← refuse (← SharedPrice.deploy) "stale price" (update 4 8)
    unless SharedPrice.price kept == some 5 do throw "changed on refusal",
  property "store the new price" (List.range 16 ++ [UInt32.size - 1]) fun price => do
    discard (store (← SharedPrice.deploy) 5 price),
  scenario "retry after stale update" SharedPrice.deploy
    [(5, 8, true), (5, 9, false), (8, 9, true)]
    (fun before (seen, next, accept) =>
      if accept then store before seen next
      else refuse before "stale price" (update seen next))
    (fun (seen, next, _) => update seen next)
]
