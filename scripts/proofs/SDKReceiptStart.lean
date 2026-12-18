import proofs.SDKReceiptStart
import Lean

open Lean Noctium.SDKDeploymentReceipt Noctium.SDKReceiptIdentity Noctium.SDKReceiptStart

run_cmd do
  let env ← getEnv
  for root in [``fresh_window, ``crossed_start_rejected, ``offline_permutation_iff] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing start-bound theorem {root}"
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

-- Symbolic block names stand for canonical digests after decoding.
private def block (tag : String) (height : UInt64) : String :=
  if height = 0 then genesis else tag ++ toString height

private def pair (tag : String) (deploy : UInt64) : Pair :=
  ⟨⟨⟨"Deploy", tag ++ "d", "contract", ⟨deploy, block tag deploy, deployedState⟩,
      tag ++ "dx", 2⟩, ⟨5, block tag 5⟩⟩,
    ⟨⟨"Call", tag ++ "c", "contract", ⟨7, block tag 7, calledState⟩,
      tag ++ "cx", 1⟩, ⟨9, block tag 9⟩⟩⟩

private def view (tag : String) (deploy tip : UInt64) : Node :=
  let p := pair tag deploy
  { tip
    block := fun h => if h ≤ tip then some (block tag h) else none
    verified := fun tx =>
      if tx = p.deployment.included.transaction && deploy ≤ tip then some p.deployment.included
      else if tx = p.call.included.transaction && 7 ≤ tip then some p.call.included
      else none
    cold := fun address hash =>
      if address ≠ "contract" then none
      else if hash ∈ [block tag deploy, block tag 5] then some (1482, deployedState)
      else if hash ∈ [block tag 7, block tag 9] then some (1482, calledState)
      else none }

private def verify : Except String Unit := do
  let p := pair "a" 4
  let before := view "a" 4 3
  let after := view "a" 4 10
  let zero : Head := ⟨0, genesis⟩
  let start : Head := ⟨3, "a3"⟩
  unless fresh before after start p && fresh (view "a" 4 0) after zero p do
    throw "valid canonical start rejected"
  -- Replacing the captured tip with a real earlier block is invisible
  -- offline. Neither a stale hash nor the wrong tip qualifies live.
  for bad in [zero, ⟨1, "a1"⟩, ⟨3, "b3"⟩] do
    unless decide (Window bad p) && !fresh before after bad p do
      throw "unobserved start substituted for the actual tip"
  let fork := {after with block := fun h => if h = 3 then some "other" else after.block h}
  let gap := {after with block := fun h => if h = 3 then none else after.block h}
  for changed in [fork, gap] do
    unless audit changed p && !fresh before changed start p do
      throw "historical pair bypassed the live start lookup"
  for bad in [⟨0, "x"⟩, ⟨1, genesis⟩, ⟨4, "x"⟩, ⟨5, "y"⟩] do
    if decide (Window bad p) then throw "noncanonical or late start accepted"
  for hash in hashes p do
    if decide (Window ⟨1, hash⟩ p) then throw "start reused an inclusion or head hash"
  for h in [4, 5, 9] do
    if fresh (view "a" 4 h) after ⟨h, block "a" h⟩ p then
      throw "old deployment passed with a newer observation head"
  let q := pair "b" 2
  let rest := [pair "c" 4, pair "d" 4]
  let runs := p :: q :: rest
  let swapped := q :: p :: rest
  let normal : Slot := ⟨zero, 7, some 8, 9⟩
  let dropped : Slot := ⟨zero, 7, none, 9⟩
  let tail := [normal, dropped, dropped]
  let slots := {normal with start} :: tail
  unless decide (Offline runs slots) && !decide (Offline swapped slots) &&
      decide (Offline runs (normal :: tail)) && decide (Offline swapped (normal :: tail)) do
    throw "equal-height swaps did not respect per-slot start windows"
  for bad in [{normal with acknowledged := some 6}, {normal with acknowledged := some 9},
      {normal with included := 8}, {normal with observed := 10}, dropped] do
    if decide (Offline runs (bad :: tail)) then throw "crossed acknowledgement or call height accepted"
  if decide (Offline runs [normal, normal, normal, dropped]) then
    throw "dropped mode retained an acknowledgement"

def main : IO Unit := do
  IO.ofExcept verify
  IO.println "Receipt start checked 3 theorems, canonical tips, stale deployments and offline swaps."
