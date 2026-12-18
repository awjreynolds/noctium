import proofs.ObserverPolicy
import proofs.PrivateClaimRetryObserver
import proofs.ConfidentialTokenMintNativeObservers
import proofs.ConfidentialTokenMintSuccessor
import proofs.ConfidentialTokenMintChainPrivacy
import proofs.SDKFinality
import proofs.SDKReceiptIdentity
import proofs.SDKScalarFinality
import proofs.SDKPersistence
import proofs.SDKPersistenceObserver
import proofs.SDKCommitRecovery
import proofs.SDKPairObservers
import proofs.SDKScalarObserver
import proofs.SDKCallerObservers
import Lean

open Lean Noctium OpenZeppelinPort

set_option pp.fullNames true
set_option pp.proofs true
set_option pp.funBinderTypes true
set_option pp.universes true
set_option pp.maxSteps 1000000

namespace ObserverEvidence

def historical : List (String × List Name) := [
    ("claim.successful-public-transcript", [
      ``PrivateClaimNativePrivacy.privacy, ``PrivateClaimNativePrivacy.no_private_release,
      ``PrivateClaimNativePrivacy.decoded_bound_privacy, ``PrivateClaimNativePrivacy.wrong_scope_rejected]),
    ("mint.decision-and-membership", [
      ``ConfidentialTokenMintFailureRelease.two_run,
      ``ConfidentialTokenMintFailureRelease.private_value_decision_leak,
      ``ConfidentialTokenMintFailureRelease.refusal_hides_reason,
      ``ConfidentialTokenMintNativeRelease.two_run_iff,
      ``ConfidentialTokenMintNativeRelease.success_signal_is_authorized,
      ``ConfidentialTokenMintNativeRelease.private_value_overflow_changes_success_signal,
      ``ObserverPolicy.membership_exact, ``ObserverPolicy.changed_recipient_rejected]),
    ("pair.committed-event", [
      ``ObserverPolicy.undeclared_call_rejected,
      ``ConfidentialTokenMintPairRelease.source_scope, ``ConfidentialTokenMintPairRelease.two_run,
      ``ConfidentialTokenMintPairRelease.secret_dependent_failure,
      ``ObserverPolicy.event_exact, ``ObserverPolicy.event_two_run, ``ObserverPolicy.premature_preview_leaks,
      ``ConfidentialTokenMintPairRollback.reviewed_callee_failure_rolls_back,
      ``ConfidentialTokenMintPairRollback.reviewed_overflow_is_nonvacuous]),
    ("pair.peer-preview", [
      ``ConfidentialTokenMintPairRelease.preview_two_run, ``ObserverPolicy.wrong_peer,
      ``ObserverPolicy.no_public_preview]),
    ("pair.chain-state", [
      ``ConfidentialTokenMintChainObserver.committed_amount_and_count,
      ``ConfidentialTokenMintChainObserver.checked_membership,
      ``ConfidentialTokenMintChainObserver.swapped_roles_refused,
      ``ConfidentialTokenMintChainObserver.crossed_identifier_refused,
      ``ConfidentialTokenMintChainObserver.committed_two_run_iff,
      ``ConfidentialTokenMintChainObserver.refused_two_run,
      ``ConfidentialTokenMintChainObserver.commit_distinguishes_refusal]),
    ("guarded.return-and-state", [
      ``GuardedWitnessOperation.preservation, ``GuardedWitnessOperation.source_native_iff,
      ``GuardedWitnessDisclosure.same_statement_iff, ``ObserverPolicy.returned_exact,
      ``ObserverPolicy.caller_two_run]),
    ("guarded.provider", [``ObserverPolicy.callback_policy, ``ObserverPolicy.provider_is_distinct]),
    ("guarded.staged-writes", [
      ``ObserverPolicy.private_write_scope, ``ObserverPolicy.write_policy,
      ``GuardedWitnessJournal.failure_suffix, ``GuardedWitnessJournal.issuance_possible_iff]),
    ("journal.finality", [
      ``Witness.JournalLifecycle.reachable_issuedCas_has_authorized_evidence,
      ``Witness.JournalLifecycle.reachable_issuedCas_matches_journal,
      ``Witness.JournalLifecycle.crossed_digest_reply_cannot_finalize_lifecycle,
      ``Witness.JournalLifecycle.rejected_trace_drops_journal_and_never_issues_cas,
      ``Witness.JournalLifecycle.cancelled_trace_drops_journal_and_cannot_submit,
      ``Witness.JournalLifecycle.out_of_scope_write_is_rejected]),
    ("sdk.private-store", [
      ``SDKJournal.history_two_run, ``SDKJournal.applied_once, ``SDKJournal.crossed_rejected,
      ``SDKJournal.stale_conflict, ``SDKJournal.before_acceptance]),
    ("sdk.caller-failure", [
      ``SDKRecovery.crossed_two_run, ``SDKRecovery.ready_iff, ``SDKRecovery.late_sequence,
      ``SDKRecovery.immutable_pin]),
    ("journal.execution-retry", [``Witness.JournalLifecycle.prepared_retry_iff]),
    ("sdk.precommit", [
      ``SDKFinality.applied_iff, ``SDKFinality.submitted_status_is_not_accepted,
      ``SDKFinality.crossed_observation_refuses_transition,
      ``SDKFinality.unaccepted_request_refuses_transition,
      ``SDKFinality.authorized_commit_retries_once, ``SDKFinality.dropped_ack_then_retry,
      ``SDKFinality.stale_store_revision_conflicts_without_writing]),
    ("sdk.commit-reply", [
      ``SDKFinality.post_commit_iff,
      ``SDKFinality.finality_mismatch_reports_invalid_after_private_commit,
      ``SDKFinality.missing_commit_receipt_reports_invalid_after_private_commit,
      ``SDKFinality.crossed_recovery_is_refused]),
    ("mint.membership-guard", [``ConfidentialTokenMintRelease.crossed_guard_rejected]),
    ("sdk.receipt-identity", [
      ``SDKReceiptIdentity.accepted_iff, ``SDKReceiptIdentity.changed_head_invalid,
      ``SDKReceiptIdentity.published_iff, ``SDKReceiptIdentity.published_identity,
      ``SDKReceiptIdentity.pinned_recovery_iff, ``SDKReceiptIdentity.recovery_iff,
      ``SDKReceiptIdentity.changed_snapshot_refused]),
    ("sdk.scalar-handoff", [
      ``SDKScalarFinality.frozen_iff, ``SDKScalarFinality.waiting_refused,
      ``SDKScalarFinality.failure_refused, ``SDKScalarFinality.changed_batch_refused,
      ``SDKScalarFinality.unauthorized_refused, ``SDKScalarFinality.applied_iff,
      ``SDKScalarFinality.stale_base_conflict, ``SDKScalarFinality.native_commit_once]),
    ("sdk.attempt-journal", [
      ``SDKPersistence.first_write_iff, ``SDKPersistence.predecessor_iff,
      ``SDKPersistence.retry_iff, ``SDKPersistence.first_retry, ``SDKPersistence.zero_refused,
      ``SDKPersistence.stale_changed_refused, ``SDKPersistence.advance_iff,
      ``SDKPersistence.lost_ack_retry, ``SDKPersistence.written_in_range,
      ``SDKPersistence.exhausted_refused]),
    ("sdk.persistence-driver", [
      ``SDKPersistence.Driver.handoff_iff, ``SDKPersistence.Driver.cancellation_iff,
      ``SDKPersistence.Driver.cancellation_retry_iff, ``SDKPersistence.Driver.automatic_iff,
      ``SDKPersistence.Driver.store_sequence, ``SDKPersistence.Driver.two_run_iff,
      ``SDKPersistence.Driver.retry_visible, ``SDKPersistence.Driver.submitted_faults]),
    ("sdk.commit-recovery", [
      ``SDKCommitRecovery.changed_batch_refused, ``SDKCommitRecovery.cache_hit_with_changed_batch,
      ``SDKCommitRecovery.unauthorized_refused, ``SDKCommitRecovery.unretained_refused,
      ``SDKCommitRecovery.committed_reload, ``SDKCommitRecovery.lost_then_retry]),
    ("sdk.pair-source", [
      ``SDKPairObservers.status_iff, ``SDKPairObservers.scope_iff,
      ``SDKPairObservers.successful_sources, ``SDKPairObservers.all_outcomes_refuted]),
    ("sdk.pair-staged-writes", [``SDKPairObservers.stages_iff]),
    ("sdk.pair-provider", [``SDKPairObservers.provider_iff]),
    ("sdk.pair-opened-header", [``SDKPairObservers.opened_iff, ``SDKPairObservers.successful_native]),
    ("sdk.scalar-caller", [
      ``SDKScalarVerification.caller_iff, ``SDKScalarVerification.native_signal,
      ``SDKScalarVerification.changed_lookup_visible]),
    ("sdk.scalar-provider", [``SDKScalarControl.provider_iff]),
    ("sdk.scalar-staged-writes", [``SDKScalarControl.writes_iff]),
    ("sdk.caller-public-claim", [
      ``SDKCallerObservers.publication, ``SDKCallerObservers.public_iff,
      ``SDKCallerObservers.opening_visibility, ``SDKCallerObservers.selective_failure,
      ``SDKCallerObservers.noncanonical_refusal]),
    ("sdk.caller-oracle-input", [``SDKCallerObservers.oracle_input_iff]),
    ("sdk.caller-transcript", [
      ``SDKCallerObservers.claim_selector, ``SDKCallerObservers.transcript_iff,
      ``SDKCallerObservers.native_iff, ``SDKCallerObservers.policy_transfer]),
    ("mint.linked-native", [
      ``ConfidentialTokenMintNativeObservers.linked_iff,
      ``ConfidentialTokenMintNativeObservers.private_iff,
      ``ConfidentialTokenMintNativeObservers.decoded_link_exact,
      ``ConfidentialTokenMintNativeObservers.communication_exact,
      ``ConfidentialTokenMintNativeObservers.selected_exact,
      ``ConfidentialTokenMintNativeObservers.selected_two_run_iff,
      ``ConfidentialTokenMintNativeObservers.committed_chain_iff,
      ``ConfidentialTokenMintNativeObservers.reviewed_claim_exact,
      ``ConfidentialTokenMintNativeObservers.reviewed_claim_committed,
      ``ConfidentialTokenMintNativeObservers.reviewed_claim_refused,
      ``ConfidentialTokenMintNativeObservers.refused_after_preview]),
    ("mint.linked-successor", [
      ``ConfidentialTokenMintSuccessor.source_of_streams,
      ``ConfidentialTokenMintSuccessor.inputs_unique,
      ``ConfidentialTokenMintSuccessor.committed_successor,
      ``ConfidentialTokenMintSuccessor.committed_of_streams,
      ``ConfidentialTokenMintSuccessor.committed_ledger]),
    ("claim.linked-retry", [
      ``PrivateClaimRetryObserver.linked_retry_observation,
      ``PrivateClaimRetryObserver.linked_diagnostics_distinguish,
      ``PrivateClaimRetryObserver.raw_all_outcomes_fails,
      ``PrivateClaimRetryObserver.fresh_decision_distinguishes])]

def emit (channels : List (String × List Name)) : Elab.Command.CommandElabM Unit := do
  let mut seen := #[]
  let mut rows := #[]
  for (channel, roots) in channels do
    for root in roots do
      if seen.contains root then throwError "duplicate observer theorem {root}"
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

run_cmd emit historical

end ObserverEvidence
