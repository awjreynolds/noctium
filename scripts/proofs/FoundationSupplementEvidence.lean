import proofs.BoundedScalarsRawABI
import proofs.PrivateClaimImpactLowering
import proofs.PrivateClaimHistory
import proofs.PrivateClaimNativeHistory
import Lean

open Lean Noctium

set_option pp.fullNames true
set_option pp.proofs true
set_option pp.funBinderTypes true
set_option pp.universes true
set_option pp.maxSteps 1000000

/- These roots supplement the Foundation profiles. The ABI theorems start
with a parsed input map or a raw configuration for the Lean parser. The Impact theorems cover
the selected entry and lowering mode. The history roots cover the source
entrypoint and matched native steps. No profile gate changes here. -/
run_cmd do
  let groups : List (String × List Name) := [
    ("foundation.bounded-scalars-abi", [
      ``BoundedScalarsABI.layout, ``BoundedScalarsABI.parse_iff, ``BoundedScalarsABI.decode_iff,
      ``BoundedScalarsABI.project_iff, ``BoundedScalarsABI.accepted_iff,
      ``BoundedScalarsABI.unique_frame, ``BoundedScalarsABI.checkFrame_iff]),
    ("foundation.bounded-scalars-raw-abi", [
      ``BoundedScalarsRawABI.projectConfig_iff, ``BoundedScalarsRawABI.projectRaw_iff,
      ``BoundedScalarsRawABI.checkRaw_native_iff, ``BoundedScalarsRawABI.checkRaw_iff,
      ``BoundedScalarsRawABI.decoded_key_controls, ``BoundedScalarsRawABI.decision_controls]),
    ("foundation.private-claim-impact-lowering", [
      ``PrivateClaimImpactLowering.plan_and_boundaries, ``PrivateClaimImpactLowering.plan_lowered,
      ``PrivateClaimImpactLowering.checked, ``PrivateClaimImpactLowering.operations,
      ``PrivateClaimImpactLowering.decoded, ``PrivateClaimImpactLowering.emitted]),
    ("foundation.private-claim-history", [
      ``PrivateClaimHistory.result, ``PrivateClaimHistory.preserves, ``PrivateClaimHistory.replay,
      ``PrivateClaimHistory.nonempty_history]),
    ("foundation.private-claim-native-history", [
      ``PrivateClaimNativeHistory.stack_injective, ``PrivateClaimNativeHistory.source_step,
      ``PrivateClaimNativeHistory.source_history, ``PrivateClaimNativeHistory.source_retry,
      ``PrivateClaimNativeHistory.native_retry, ``PrivateClaimNativeHistory.crossed_successor,
      ``PrivateClaimNativeHistory.crossed_witness, ``PrivateClaimNativeHistory.linked_complete,
      ``PrivateClaimNativeHistory.nonempty_history])]
  let mut seen := #[]
  let mut rows := #[]
  for (channel, roots) in groups do
    for root in roots do
      if seen.contains root then throwError "duplicate Foundation supplement theorem {root}"
      seen := seen.push root
      let .thmInfo info ← getConstInfo root | throwError "expected a theorem {root}"
      let axioms ← collectAxioms root
      for ax in axioms do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "unapproved axiom {ax} in {root}"
      let proposition ← Elab.Command.liftTermElabM do
        return (← Meta.ppExpr info.type).pretty
      rows := rows.push (Json.mkObj [("channel", toJson channel), ("declaration", toJson root.toString),
        ("proposition", toJson proposition), ("axioms", toJson (axioms.map Name.toString))])
  IO.println (Json.mkObj [("schemaVersion", toJson (1 : Nat)), ("evidence", Json.arr rows)]).compress
