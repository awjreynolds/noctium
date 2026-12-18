import proofs.ConfidentialTokenMintCommittedRelease

/-! Synthetic linked fields let the release controls change the recipient
and either membership bit without changing the claim or its operands. -/

open Noctium Noctium.Verification Noctium.Verification.NativeRelation
open OpenZeppelinPort ConfidentialTokenMintPairExamples
open ConfidentialTokenMintCaller (mintSelector)
open ConfidentialTokenMintNativeObservers (Frame)
open ConfidentialTokenMintNativeRelease (mintOutputWidths)
open ConfidentialTokenMintRelease (Release allowed release)
open ConfidentialTokenMintCommittedRelease (checkedRelease)

private def claimGroup : List Scalar :=
  [scalar 16, one, scalar 3, scalar 32, scalar 32, scalar (Field.modulus - 2),
    zero, scalar 2, scalar (mintSelector[31]?.getD 0),
    scalar (NativeRelationJson.littleEndianValue (mintSelector.take 31)), scalar 21]

private def fields (r : Release) : List Scalar :=
  let padding := fun widths : List Nat => widths.map fun width => List.replicate width zero
  [zero, scalar 21] ++ (padding (mintOutputWidths.take 28) ++ allowed r ++
    padding (mintOutputWidths.drop 46)).flatten

private def linkedFrame (r : Release) : Frame :=
  { caller := intent.caller.address, target := intent.token.address
    callerCommitment := scalar 13, pub := [zero, scalar 2]
    groups := [[], [], [scalar 12, one, scalar 32, zero, scalar 2], [], [], [], [], claimGroup]
    stored := some (scalar 21), hashInputs := request.preimage
    opening := intent.opening, args := inputs.arguments, fields := fields r }

def main : IO Unit := do
  let expected := release before.callee request.recipient
  let base := linkedFrame expected
  unless base.linked && decide (checkedRelease base Bool.true expected = some (claim, expected)) do
    throw (IO.userError "committed linked mint omitted its claim or membership")
  unless (checkedRelease base Bool.false expected).isNone do
    throw (IO.userError "unsettled mint published a release")
  let unlinked := {base with opening := base.opening + 1}
  unless !unlinked.linked && (checkedRelease unlinked Bool.true expected).isNone do
    throw (IO.userError "failed link published a release")
  for (label, changed) in [
      ("recipient", {expected with address := differentRecipient.recipient}),
      ("memo presence", {expected with hasMemos := !expected.hasMemos}),
      ("epoch presence", {expected with hasEpoch := !expected.hasEpoch})] do
    let crossed := {base with fields := fields changed}
    unless crossed.linked && decide (crossed.selected.2.2 = some changed) &&
        (checkedRelease crossed Bool.true expected).isNone do
      throw (IO.userError s!"committed mint accepted a crossed {label} or the control missed the gate")
  let committed := checkedRelease base Bool.true expected
  let rebound := {base with fields := base.fields.set 0 (scalar 7)}
  unless rebound.linked && rebound.fields != base.fields &&
      decide (checkedRelease rebound Bool.true expected = committed) do
    throw (IO.userError "an unselected binding changed the committed release")
  let other := {expected with hasEpoch := !expected.hasEpoch}
  let different := linkedFrame other
  unless different.linked && decide (checkedRelease different Bool.true other = some (claim, other) ∧
      checkedRelease different Bool.true other ≠ committed) do
    throw (IO.userError "changed authorized membership did not distinguish committed releases")
  let refusedLink := {different with opening := different.opening + 1}
  unless !refusedLink.linked && decide (checkedRelease refusedLink Bool.true other =
      checkedRelease base Bool.false expected) do
    throw (IO.userError "different refusal causes changed the public release")
  IO.println "Committed mint release checked both gates, crossed membership fields and three two-run comparisons."
