import proofs.SDKApprovalIdentity
import proofs.SDKScalarStatement
import proofs.SDKDeploymentReceipt
import proofs.SDKCompetingAttempts
import proofs.SDKScalarABI
import proofs.SDKReceiptStart
import Lean

open Lean Noctium

set_option pp.fullNames true
set_option pp.proofs true
set_option pp.funBinderTypes true
set_option pp.universes true
set_option pp.maxSteps 1000000

/- List the exact obligations separately from the broader observer report.
The same fresh kernel verifier replays all six groups from one export. -/
run_cmd do
  let groups : List (String × List Name) := [
    ("sdk.approval-identity", [
      ``SDKApprovalIdentity.validId_iff, ``SDKApprovalIdentity.ask_iff, ``SDKApprovalIdentity.wallet_iff,
      ``SDKApprovalIdentity.crossed, ``SDKApprovalIdentity.crossed_target, ``SDKApprovalIdentity.stale,
      ``SDKApprovalIdentity.cancelled_before, ``SDKApprovalIdentity.asked_once, ``SDKApprovalIdentity.cancelled_after,
      ``SDKApprovalIdentity.no_second_decision, ``SDKApprovalIdentity.wallet_trace, ``SDKApprovalIdentity.two_services]),
    ("sdk.scalar-statement", [
      ``SDKScalarStatement.layout, ``SDKScalarStatement.fields_eq_iff, ``SDKScalarStatement.statement,
      ``SDKScalarStatement.accepted_transcript, ``SDKScalarStatement.check_iff]),
    ("sdk.deployment-receipt", [
      ``SDKDeploymentReceipt.published_projection, ``SDKDeploymentReceipt.attempt_erased,
      ``SDKDeploymentReceipt.audit_iff, ``SDKDeploymentReceipt.accepted_pair, ``SDKDeploymentReceipt.after_start,
      ``SDKDeploymentReceipt.inclusion_fixed, ``SDKDeploymentReceipt.head_fixed_at_height,
      ``SDKDeploymentReceipt.reassignment_iff, ``SDKDeploymentReceipt.crossed_node_rejected,
      ``SDKDeploymentReceipt.distinct_runs, ``SDKDeploymentReceipt.duplicate_rejected,
      ``SDKDeploymentReceipt.relabelling_invisible, ``SDKDeploymentReceipt.corpus_permutation_iff]),
    ("sdk.competing-attempts", [
      ``SDKCompetingAttempts.both_lost, ``SDKCompetingAttempts.replay_both_orders,
      ``SDKCompetingAttempts.terminal_iff, ``SDKCompetingAttempts.reload_iff]),
    ("sdk.scalar-abi", [
      ``SDKScalarABI.parse_decimal, ``SDKScalarABI.parse_iff, ``SDKScalarABI.parsed,
      ``SDKScalarABI.roundtrip, ``SDKScalarABI.decode_iff, ``SDKScalarABI.source_layout,
      ``SDKScalarABI.decoded_slots, ``SDKScalarABI.accepted_of_frame, ``SDKScalarABI.unique_frame]),
    ("sdk.receipt-start", [
      ``SDKReceiptStart.fresh_window, ``SDKReceiptStart.crossed_start_rejected,
      ``SDKReceiptStart.offline_permutation_iff])]
  let mut seen := #[]
  let mut rows := #[]
  for (channel, roots) in groups do
    for root in roots do
      if seen.contains root then throwError "duplicate SDK boundary theorem {root}"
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
