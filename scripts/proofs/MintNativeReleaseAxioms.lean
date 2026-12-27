import proofs.ConfidentialTokenMintNativeRelease
import proofs.ConfidentialTokenMintRunFailure
import Lean

/-! Refuse any theorem about failed mint runs and the native mint release that depends on more than
Lean's three standard axioms. -/

open Lean OpenZeppelinPort

run_cmd do
  let roots := [
    ``ConfidentialTokenMintSupply.mint_run_effect_error,
    ``ConfidentialTokenMintSupply.mint_run_prefix_error,
    ``ConfidentialTokenMintSupply.mint_run_supply_overflow,
    ``ConfidentialTokenMintSupply.mint_run_overflow_via_effect_lift,
    ``ConfidentialTokenMintNativeRelease.success_signal_is_authorized,
    ``ConfidentialTokenMintNativeRelease.source_success,
    ``ConfidentialTokenMintNativeRelease.checked_fields_exact,
    ``ConfidentialTokenMintNativeRelease.decoded_native_groups_exact,
    ``ConfidentialTokenMintNativeRelease.controlOutput_decodes_policy,
    ``ConfidentialTokenMintNativeRelease.public_presence_field_mutation_changes_policy,
    ``ConfidentialTokenMintNativeRelease.source_policy_exact,
    ``ConfidentialTokenMintNativeRelease.accepted_observe_exact,
    ``ConfidentialTokenMintNativeRelease.matched_observer_complete,
    ``ConfidentialTokenMintNativeRelease.two_run,
    ``ConfidentialTokenMintNativeRelease.two_run_iff,
    ``ConfidentialTokenMintNativeRelease.changed_authorized_release_rejected,
    ``ConfidentialTokenMintNativeRelease.private_value_overflow_changes_success_signal,
    ``ConfidentialTokenMintFailureRelease.refusal_hides_reason]
  for root in roots do
    for axiomName in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "unapproved axiom {axiomName} in {root}"
  logInfo m!"checked the axioms of {roots.length} mint release theorems"
