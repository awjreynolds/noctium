import proofs.SDKScalarElaboration
import proofs.SDKPairWitnessElaboration
import proofs.SDKConstructorInspectReconstruction
import proofs.SDKPairCallerReconstruction
import proofs.SDKTransactionSurface
import proofs.SDKScalarControlElaboration
import proofs.SDKScalarRecording
import proofs.SDKScalarReplay
import proofs.SDKScalarRefusal
import proofs.SDKDelayedAcceptance
import proofs.SDKRecoveryCallbacks
import proofs.SDKRecoveryRead
import proofs.SDKPairNativeJoin
import proofs.SDKPendingProgress
import proofs.SDKScalarElaborationJoin
import proofs.SDKScalarStatementJoin
import Lean

open Lean Noctium

set_option pp.fullNames true
set_option pp.proofs true
set_option pp.funBinderTypes true
set_option pp.universes true
set_option pp.maxSteps 1000000

/- Keep these checks separate from the approved boundary report. Native
reconstruction and elaboration describe selected operations. The caller
projection compares scripted replies with a separate TypeScript driver. -/
run_cmd do
  let groups : List (String × List Name) := [
    ("sdk.scalar-elaboration", [
      ``SDKScalarElaboration.expanded, ``SDKScalarElaboration.erased, ``SDKScalarElaboration.arguments,
      ``SDKScalarElaboration.providers, ``SDKScalarElaboration.source_iff,
      ``SDKScalarElaboration.preservation, ``SDKScalarElaboration.refused,
      ``SDKScalarElaboration.erased_iff]),
    ("sdk.pair-witness-elaboration", [
      ``SDKPairWitnessElaboration.recover, ``SDKPairWitnessElaboration.env_injective,
      ``SDKPairWitnessElaboration.run_iff, ``SDKPairWitnessElaboration.admission_of_success]),
    ("sdk.constructor-inspect-reconstruction", [
      ``SDKConstructorInspectReconstruction.operand_bound,
      ``SDKConstructorInspectReconstruction.run_iff, ``SDKConstructorInspectReconstruction.circuit_iff,
      ``SDKConstructorInspectReconstruction.accepted_raw_iff,
      ``SDKConstructorInspectReconstruction.decode_iff,
      ``SDKConstructorInspectReconstruction.checkInputs_iff,
      ``SDKConstructorInspectReconstruction.reconstruct]),
    ("sdk.pair-caller-reconstruction", [
      ``SDKPairCallerReconstruction.route_inverse, ``SDKPairCallerReconstruction.decode_encode,
      ``SDKPairCallerReconstruction.decode_iff, ``SDKPairCallerReconstruction.accepted_raw_iff,
      ``SDKPairCallerReconstruction.checkInputs_iff, ``SDKPairCallerReconstruction.unique,
      ``SDKPairCallerReconstruction.reconstruct]),
    ("sdk.transaction-surface", [
      ``SDKTransactionSurface.request_iff, ``SDKTransactionSurface.cancelled_iff,
      ``SDKTransactionSurface.cancellation_pair, ``SDKTransactionSurface.uncertain_pair,
      ``SDKTransactionSurface.restore_iff, ``SDKTransactionSurface.conflict_without_observation,
      ``SDKTransactionSurface.refused_iff, ``SDKTransactionSurface.success_iff,
      ``SDKTransactionSurface.progress_iff, ``SDKTransactionSurface.late_abort_reload]),
    ("sdk.scalar-control-elaboration", [
      ``SDKScalarControlElaboration.calls_exact, ``SDKScalarControlElaboration.compact_writes,
      ``SDKScalarControlElaboration.completed_iff, ``SDKScalarControlElaboration.waiting_iff,
      ``SDKScalarControlElaboration.failed_iff, ``SDKScalarControlElaboration.refused_iff,
      ``SDKScalarControlElaboration.erased_iff]),
    ("sdk.scalar-recording", [
      ``SDKScalarRecording.recorded, ``SDKScalarRecording.projection, ``SDKScalarRecording.successful,
      ``SDKScalarRecording.realizable, ``SDKScalarRecording.replayed]),
    ("sdk.scalar-replay", [
      ``SDKScalarReplay.bound, ``SDKScalarReplay.complete, ``SDKScalarReplay.slot_identity,
      ``SDKScalarReplay.exact_replay, ``SDKScalarReplay.record_then_replay, ``SDKScalarReplay.realized]),
    ("sdk.scalar-refusal", [
      ``SDKScalarRefusal.cache_refusal, ``SDKScalarRefusal.lookup_refusal, ``SDKScalarRefusal.boundary_iff,
      ``SDKScalarRefusal.success_iff, ``SDKScalarRefusal.cache_replay, ``SDKScalarRefusal.lookup_replay]),
    ("sdk.delayed-acceptance", [
      ``SDKDelayedAcceptance.handoff_iff, ``SDKDelayedAcceptance.delayed,
      ``SDKDelayedAcceptance.terminal_absorbs, ``SDKDelayedAcceptance.refreshed,
      ``SDKDelayedAcceptance.restored_conflict]),
    ("sdk.recovery-callbacks", [
      ``SDKRecoveryCallbacks.both_starts_revoke, ``SDKRecoveryCallbacks.ordered,
      ``SDKRecoveryCallbacks.old_independent, ``SDKRecoveryCallbacks.cancellation_first,
      ``SDKRecoveryCallbacks.invalid_current, ``SDKRecoveryCallbacks.ready_current,
      ``SDKRecoveryCallbacks.crossed_two_run]),
    ("sdk.recovery-read", [
      ``SDKRecoveryRead.latest_counts_starts, ``SDKRecoveryRead.revoked_after_start,
      ``SDKRecoveryRead.start_before_dispatch, ``SDKRecoveryRead.start_in_provider,
      ``SDKRecoveryRead.start_in_decode, ``SDKRecoveryRead.read_without_interruption,
      ``SDKRecoveryRead.same_pin_counterexample, ``SDKRecoveryRead.competing_start_counterexample,
      ``SDKRecoveryRead.final_cell_revokes_release]),
    ("sdk.pair-native-join", [
      ``SDKPairNativeJoin.check_iff, ``SDKPairNativeJoin.complete, ``SDKPairNativeJoin.reconstruct,
      ``SDKPairNativeJoin.preserves, ``SDKPairNativeJoin.public_iff, ``SDKPairNativeJoin.opened_iff,
      ``SDKPairNativeJoin.oracle_mismatch, ``SDKPairNativeJoin.collision, ``SDKPairNativeJoin.full_iff,
      ``SDKPairNativeJoin.opened_limit]),
    ("sdk.pending-progress", [
      ``SDKPendingProgress.no_delivery, ``SDKPendingProgress.after_cleanup,
      ``SDKPendingProgress.awaiting_cleanup, ``SDKPendingProgress.released_once,
      ``SDKPendingProgress.prepared_effect, ``SDKPendingProgress.accepted_effect,
      ``SDKPendingProgress.committed_effect]),
    ("sdk.scalar-elaboration-join", [
      ``SDKScalarElaborationJoin.frame_exact, ``SDKScalarElaborationJoin.recorder_iff,
      ``SDKScalarElaborationJoin.completed, ``SDKScalarElaborationJoin.cache_refused,
      ``SDKScalarElaborationJoin.lookup_refused, ``SDKScalarElaborationJoin.evaluate_iff]),
    ("sdk.scalar-statement-join", [
      ``SDKScalarStatementJoin.tape_exact, ``SDKScalarStatementJoin.tape_iff,
      ``SDKScalarStatementJoin.transcript_ok, ``SDKScalarStatementJoin.linked_iff,
      ``SDKScalarStatementJoin.decoded_iff, ``SDKScalarStatementJoin.seed_scope])]
  let mut seen := #[]
  let mut rows := #[]
  for (channel, roots) in groups do
    for root in roots do
      if seen.contains root then throwError "duplicate SDK supplement theorem {root}"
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
