#!/usr/bin/env bash
# Source-first replay of the accepted mint native-release theorem.
set -euo pipefail
umask 077
cd "$(dirname "$0")/../.."
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/mint-native-release.XXXXXX")
cleanup() {
  if [[ "${NOCTIUM_KEEP_MINT_NATIVE_RELEASE_SCRATCH:-0}" == 1 ]]; then
    printf 'retained mint native-release scratch: %s\n' "$scratch" >&2
  else
    rm -rf -- "$scratch"
  fi
}
trap cleanup EXIT

source scripts/noctium-dev-env.sh
source scripts/proofs/mint-source-closure.sh --proof-only proofs.ConfidentialTokenMintNativeRelease \
  proofs.ConfidentialTokenMintRunFailure

cat > "$scratch/Controls.lean" <<'EOF'
import proofs.ConfidentialTokenMintNativeRelease
import proofs.ConfidentialTokenMintRunFailure
import Lean

open Lean
run_cmd do
  let roots := [
    ``OpenZeppelinPort.ConfidentialTokenMintSupply.mint_run_effect_error,
    ``OpenZeppelinPort.ConfidentialTokenMintSupply.mint_run_prefix_error,
    ``OpenZeppelinPort.ConfidentialTokenMintSupply.mint_run_supply_overflow,
    ``OpenZeppelinPort.ConfidentialTokenMintSupply.mint_run_overflow_via_effect_lift,
    ``OpenZeppelinPort.ConfidentialTokenMintNativeRelease.success_signal_is_authorized,
    ``OpenZeppelinPort.ConfidentialTokenMintNativeRelease.source_success,
    ``OpenZeppelinPort.ConfidentialTokenMintNativeRelease.checked_fields_exact,
    ``OpenZeppelinPort.ConfidentialTokenMintNativeRelease.decoded_native_groups_exact,
    ``OpenZeppelinPort.ConfidentialTokenMintNativeRelease.controlOutput_decodes_policy,
    ``OpenZeppelinPort.ConfidentialTokenMintNativeRelease.public_presence_field_mutation_changes_policy,
    ``OpenZeppelinPort.ConfidentialTokenMintNativeRelease.source_policy_exact,
    ``OpenZeppelinPort.ConfidentialTokenMintNativeRelease.accepted_observe_exact,
    ``OpenZeppelinPort.ConfidentialTokenMintNativeRelease.matched_observer_complete,
    ``OpenZeppelinPort.ConfidentialTokenMintNativeRelease.two_run,
    ``OpenZeppelinPort.ConfidentialTokenMintNativeRelease.two_run_iff,
    ``OpenZeppelinPort.ConfidentialTokenMintNativeRelease.changed_authorized_release_rejected,
    ``OpenZeppelinPort.ConfidentialTokenMintNativeRelease.private_value_overflow_changes_success_signal,
    ``OpenZeppelinPort.ConfidentialTokenMintFailureRelease.refusal_hides_reason]
  for root in roots do
    let axioms ← Lean.collectAxioms root
    logInfo m!"{root} axioms: {axioms}"
    for axiomName in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "unapproved axiom {axiomName} in {root}"
EOF
isolated_lean "$scratch/Controls.lean"

echo 'mint native-release replay passed: source-first closure, exact checked fields, policy, two-run controls and axiom scan'
