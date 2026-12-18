import proofs.ConfidentialTokenMintNativeObservers

namespace OpenZeppelinPort.ConfidentialTokenMintNativeObservers

open Noctium
open ConfidentialTokenMintCaller (mintSelector)
open ConfidentialTokenMintPairRelease (Attempt result)

variable {a b : Attempt}

private theorem reviewed_claim_by_decision (t : Trace a) :
    (frame t).reviewedClaim (result a).isSome =
      if (frame t).linked && (result a).isSome then
        (Bool.true, some ⟨a.review.token.address, mintSelector,
          t.callee.preimage.communicationCommitment.val⟩)
      else (Bool.false, none) := by
  unfold Frame.reviewedClaim
  split
  · rename_i accepted
    simp only [Bool.and_eq_true] at accepted
    obtain ⟨claim, evaluated, header, _, _, _⟩ := decoded_link_exact t accepted.1
    simp [claim, evaluated, header]
  · rfl

/-- The checked link and modeled commit together determine the decision.
Two refusals agree even when different checks fail. On commit the observer
compares the reviewed destination and checked mint commitment. The mint
selector is fixed for both runs. -/
theorem reviewed_claim_two_run_iff (left : Trace a) (right : Trace b) :
    (frame left).reviewedClaim (result a).isSome =
      (frame right).reviewedClaim (result b).isSome ↔
    let leftDecision := (frame left).linked && (result a).isSome
    let rightDecision := (frame right).linked && (result b).isSome
    leftDecision = rightDecision ∧
      (leftDecision = Bool.true → a.review.token.address = b.review.token.address ∧
        left.callee.preimage.communicationCommitment.val =
          right.callee.preimage.communicationCommitment.val) := by
  rw [reviewed_claim_by_decision left, reviewed_claim_by_decision right]
  dsimp only
  by_cases leftAccepted : ((frame left).linked && (result a).isSome) = Bool.true
  all_goals by_cases rightAccepted : ((frame right).linked && (result b).isSome) = Bool.true
  all_goals simp [leftAccepted, rightAccepted]

end OpenZeppelinPort.ConfidentialTokenMintNativeObservers

open Lean Noctium Noctium.Verification Noctium.Verification.NativeRelation
open OpenZeppelinPort ConfidentialTokenMintNativeObservers ConfidentialTokenMintPairExamples
open ConfidentialTokenMintCaller (mintSelector)
open ConfidentialTokenMintNativeRelease (mintOutputWidths)
open ConfidentialTokenMintRelease (Release allowed)

run_cmd do
  let env ← getEnv
  for root in [``linked_iff, ``private_iff, ``decoded_link_exact, ``communication_exact,
      ``selected_exact, ``selected_two_run_iff, ``committed_chain_iff, ``refused_after_preview,
      ``reviewed_claim_exact, ``reviewed_claim_committed, ``reviewed_claim_refused,
      ``reviewed_claim_two_run_iff] do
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
    unless decide (bad.reviewedClaim Bool.true = (Bool.false, none)) do
      throw (IO.userError s!"released a claim for {label}")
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
  let committedView := ConfidentialTokenMintPairRelease.observe attempt
  let refusedView := ConfidentialTokenMintPairRelease.observe refused
  unless decide (committedView = (Bool.true, some claim)) &&
      decide (base.reviewedClaim Bool.true = committedView) &&
      decide (ConfidentialTokenMintPairRelease.preview refused = base.claim) &&
      decide (refusedView = (Bool.false, none)) &&
      decide (base.reviewedClaim Bool.false = refusedView) &&
      !(ConfidentialTokenMintChainObserver.observe refused).2.isSome do
    throw (IO.userError "wrong committed or refused source release")
  -- Change the route consistently in the public tape, read, claim and offer.
  let redirected : Frame := {base with
    target := wrongClaim.target
    pub := [zero, scalar 3]
    groups := (base.groups.set 2 [scalar 12, one, scalar 32, zero, scalar 3]).set 7
      (claimGroup.set 7 (scalar 3))}
  let redirectedView := redirected.reviewedClaim Bool.true
  unless decide (redirectedView = (Bool.true, some wrongClaim) ∧ redirectedView ≠ committedView) do
    throw (IO.userError "committed view failed to distinguish the changed destination")
  -- Change the claim digest, stored hash result and mint header together.
  let digest := scalar 22
  let changedCommitment : Frame := {base with
    groups := base.groups.set 7 (claimGroup.set 10 digest)
    stored := some digest
    fields := base.fields.set 1 digest}
  let changedCommitmentView := changedCommitment.reviewedClaim Bool.true
  unless decide (changedCommitmentView = (Bool.true, some {claim with commitment := digest.val}) ∧
      changedCommitmentView ≠ committedView) do
    throw (IO.userError "committed view failed to distinguish the changed commitment")
  let failedLink : Frame := {base with target := wrongClaim.target}
  unless !failedLink.linked && decide (failedLink.reviewedClaim Bool.true = refusedView ∧
      redirected.reviewedClaim Bool.false = refusedView) do
    throw (IO.userError "the refused view distinguished a failed link from a refused settlement")
  IO.println s!"mint pair observers: 12 roots, {releases.length ^ 2} membership comparisons, {(changed base).length} rejected links, 2 malformed widths, 3 two-run controls"
