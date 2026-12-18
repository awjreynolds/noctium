import proofs.ConfidentialTokenMintNativeObservers

open Lean Noctium Noctium.Verification Noctium.Verification.NativeRelation
open OpenZeppelinPort ConfidentialTokenMintNativeObservers ConfidentialTokenMintPairExamples
open ConfidentialTokenMintCaller (mintSelector)
open ConfidentialTokenMintNativeRelease (mintOutputWidths)
open ConfidentialTokenMintRelease (Release allowed)

run_cmd do
  let env ← getEnv
  for root in [``linked_iff, ``private_iff, ``decoded_link_exact, ``communication_exact,
      ``selected_exact, ``selected_two_run_iff, ``committed_chain_iff, ``refused_after_preview] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing mint observer theorem {root}"
    for ax in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"

/- These are synthetic decoder controls. The caller's other groups and the
mint fields outside the two membership reads are padding, not witnesses for
a successful processor run. The source example uses a modulo-97 oracle. -/
private def claimGroup : List Scalar :=
  [scalar 16, one, scalar 3, scalar 32, scalar 32, scalar (Field.modulus - 2),
    zero, scalar 2, scalar (mintSelector[31]?.getD 0),
    scalar (NativeRelationJson.littleEndianValue (mintSelector.take 31)), scalar 21]

private def padding (widths : List Nat) : List (List Scalar) :=
  widths.map fun width => List.replicate width zero

private def mintFields (r : Release) : List Scalar :=
  [zero, scalar 21] ++ (padding (mintOutputWidths.take 28) ++ allowed r ++
    padding (mintOutputWidths.drop 46)).flatten

private def mkFrame (r : Release) : Frame :=
  { caller := intent.caller.address, target := intent.token.address
    callerCommitment := scalar 13, pub := [zero, scalar 2]
    groups := [[], [], [scalar 12, one, scalar 32, zero, scalar 2], [], [], [], [], claimGroup]
    stored := some (scalar 21), hashInputs := request.preimage
    opening := intent.opening, args := [zero, scalar 9, one], fields := mintFields r }

private def first : Release :=
  ConfidentialTokenMintRelease.release before.callee request.recipient

private def changed (base : Frame) : List (String × Frame) :=
  let row := fun group => {base with groups := base.groups.set 7 group}
  [("changed route", {base with pub := [zero, scalar 3]}),
   ("missing read", {base with groups := base.groups.set 2 []}),
   ("changed destination", {base with target := 3 :: List.replicate 31 0}),
   ("reentry", {base with caller := base.target}),
   ("duplicate commitment", {base with callerCommitment := scalar 21}),
   ("changed selector", row (claimGroup.set 9 zero)),
   ("changed caller claim", row (claimGroup.set 10 (scalar 22))),
   ("missing claim", row []),
   ("extra argument", row (claimGroup ++ [zero])),
   ("changed header", {base with fields := base.fields.set 1 (scalar 22)}),
   ("missing header", {base with fields := [zero]}),
   ("changed hash result", {base with stored := some (scalar 22)}),
   ("missing hash result", {base with stored := none}),
   ("changed opening", {base with opening := 12}),
   ("swapped limbs", {base with args := [scalar 9, zero, one]}),
   ("changed amount", {base with args := [zero, scalar 9, scalar 2]}),
   ("dropped amount", {base with args := [zero, scalar 9]}),
   ("colliding private amount", {base with hashInputs := differentAmount.preimage}),
   ("colliding private recipient", {base with hashInputs := differentRecipient.preimage})]

private def attempt : ConfidentialTokenMintPairRelease.Attempt :=
  ⟨reviewed, identifier, Bool.true, ctx, intent, request, inputs, before⟩

def main : IO Unit := do
  let base := mkFrame first
  unless base.linked && decide (base.selected = (some claim, some (scalar 21), some first)) do
    throw (IO.userError "linked projection disagrees with the source control")
  let some view := (ConfidentialTokenMintChainObserver.observe attempt).2
    | throw (IO.userError "missing committed source observation")
  unless decide (view.claim = base.claim ∧ some view.membership = base.selected.2.2 ∧
      view.recoveredAmount = some request.value ∧
      ConfidentialTokenMintPreview.communication ctx base.opening base.args = base.selected.2.1) do
    throw (IO.userError "decoded fields differ from the source claim, membership, amount or hash")
  let rebound := {base with fields := base.fields.set 0 (scalar 7)}
  unless rebound.fields != base.fields && decide (rebound.selected = base.selected) do
    throw (IO.userError "the binding field entered the selected projection")
  for other in [differentAmount, differentRecipient] do
    unless (ctx.transientHash other.preimage).toOption == some 21 &&
        other.preimage != request.preimage do
      throw (IO.userError "expected two different inputs with equal test hashes")
  for (label, bad) in changed base do
    if bad.linked then throw (IO.userError s!"accepted {label}")
  let mut releases : List Release := []
  for addr in [request.recipient, differentRecipient.recipient] do
    for memo in [Bool.false, Bool.true] do
      for epoch in [Bool.false, Bool.true] do
        releases := ⟨addr, memo, epoch⟩ :: releases
  for left in releases do
    let f := mkFrame left
    unless decide (f.selected.2.2 = some left) do
      throw (IO.userError "wrong decoded membership or address")
    for right in releases do
      unless decide (f.selected = (mkFrame right).selected ↔ left = right) do
        throw (IO.userError "wrong selected observation equality")
  for bad in [base.fields.drop 1, base.fields ++ [zero]] do
    if ({base with fields := bad} : Frame).selected.2.2.isSome then
      throw (IO.userError "accepted malformed membership width")
  let refused := {attempt with accepted := Bool.false}
  unless decide (ConfidentialTokenMintPairRelease.observe attempt = (Bool.true, some claim)) &&
      decide (ConfidentialTokenMintPairRelease.preview refused = base.claim) &&
      decide (ConfidentialTokenMintPairRelease.observe refused = (Bool.false, none)) &&
      !(ConfidentialTokenMintChainObserver.observe refused).2.isSome do
    throw (IO.userError "wrong committed or refused source release")
  IO.println s!"mint pair observers: 8 roots, {releases.length ^ 2} membership comparisons, {(changed base).length} rejected links, 2 malformed widths, commit and refusal"
