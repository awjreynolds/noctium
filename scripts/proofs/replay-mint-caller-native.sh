#!/usr/bin/env bash
# Source-first caller proof and fresh-artifact native composition replay.
set -euo pipefail
umask 077
cd "$(dirname "$0")/../.."
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/mint-caller-native.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
source scripts/noctium-dev-env.sh

if [[ $# == 1 && $1 == --native-only ]]; then
  native_only=1
elif [[ $# == 0 ]]; then
  native_only=0
else
  echo "usage: $0 [--native-only]" >&2
  exit 2
fi

check_composition_proofs() {
source scripts/proofs/mint-source-closure.sh proofs.ConfidentialTokenMintComposition \
  proofs.ConfidentialTokenMintPairRollback
cat > "$scratch/Axioms.lean" <<'EOF'
import Lean
import proofs.ConfidentialTokenMintComposition
import proofs.ConfidentialTokenMintPairRollback

open Lean

run_cmd do
  let roots := [
    ``OpenZeppelinPort.ConfidentialTokenMintPairRollback.reviewed_callee_failure_rolls_back,
    ``OpenZeppelinPort.ConfidentialTokenMintPairRollback.reviewed_overflow_is_nonvacuous,
    ``OpenZeppelinPort.ConfidentialTokenMintComposition.compositionParentsTwo_rejects_duplicate_commitment,
    ``OpenZeppelinPort.ConfidentialTokenMintComposition.compositionParentsTwo_success_matches,
    ``OpenZeppelinPort.ConfidentialTokenMintComposition.compositionParentsTwo_linked_iff,
    ``OpenZeppelinPort.ConfidentialTokenMintComposition.compositionParentsTwo_rejects_later_claim,
    ``OpenZeppelinPort.ConfidentialTokenMintComposition.compositionParentsTwo_rejects_extra_claim,
    ``OpenZeppelinPort.ConfidentialTokenMintComposition.compositionParentsTwo_rejects_reentry,
    ``OpenZeppelinPort.ConfidentialTokenMintComposition.compositionParentsTwo_rejects_reversed_child,
    ``OpenZeppelinPort.ConfidentialTokenMintComposition.source_claim_is_evaluated,
    ``OpenZeppelinPort.ConfidentialTokenMintComposition.production_wrapper_emits_source_claim_row,
    ``OpenZeppelinPort.ConfidentialTokenMintComposition.caller_selector_is_mint_entry_hash,
    ``OpenZeppelinPort.ConfidentialTokenMintComposition.checked_public_communication_commitment,
    ``OpenZeppelinPort.ConfidentialTokenMintComposition.public_communication_commitment_is_checked,
    ``OpenZeppelinPort.ConfidentialTokenMintComposition.successful_composition_binds_source_claim,
    ``OpenZeppelinPort.ConfidentialTokenMintComposition.accepted_selected_observation,
    ``OpenZeppelinPort.ConfidentialTokenMintComposition.two_run_selected_observation,
    ``OpenZeppelinPort.ConfidentialTokenMintNativeRelease.accepted_observe_exact,
    ``OpenZeppelinPort.ConfidentialTokenMintCallerNative.caller_lowering_succeeds,
    ``OpenZeppelinPort.ConfidentialTokenMintCallerNative.caller_plan_lowered,
    ``OpenZeppelinPort.ConfidentialTokenMintCallerNative.caller_plan_is_checked,
    ``OpenZeppelinPort.ConfidentialTokenMintCallerNative.accepted_production_wrapper_plan_is_compiler_plan,
    ``OpenZeppelinPort.ConfidentialTokenMintCallerNative.caller_source_claim_effect,
    ``OpenZeppelinPort.ConfidentialTokenMintCallerNative.caller_plan_claim_operation,
    ``OpenZeppelinPort.ConfidentialTokenMintCallerNative.compiler_native_operations_claim_row,
    ``OpenZeppelinPort.ConfidentialTokenMintCallerNative.production_plan_json_operations,
    ``OpenZeppelinPort.ConfidentialTokenMintCallerNative.source_claim_prepared_visible_tuple,
    ``OpenZeppelinPort.ConfidentialTokenMintCallerNative.wrong_target_visible_tuple,
    ``OpenZeppelinPort.ConfidentialTokenMintCallerNative.wrong_selector_visible_tuple,
    ``OpenZeppelinPort.ConfidentialTokenMintCallerNative.wrong_commitment_visible_tuple,
    ``OpenZeppelinPort.ConfidentialTokenMintCallerNative.source_pair_rejects_swapped_caller_callee]
  for root in roots do
    let axioms ← Lean.collectAxioms root
    logInfo m!"{root} axioms: {axioms}"
    for axiomName in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "unapproved axiom {axiomName} in {root}"
EOF
if ! isolated_lean "$scratch/Axioms.lean" >"$scratch/axioms.log" 2>&1; then
  cat "$scratch/axioms.log" >&2
  exit 1
fi
cat "$scratch/axioms.log"
echo 'mint caller and composition proofs passed the standard axiom scan'
}

if [[ $native_only == 0 ]]; then
  check_composition_proofs
fi

target=profiles/midnight-ledger-9-zkir-3.2.1-target.json
artifacts="$scratch/artifacts"
mkdir -p "$artifacts" "$scratch/oleans/examples/openzeppelin"
# The proof closure already compiled the token. Native-only runs need the
# same import, scoped to this invocation so it cannot mask missing inputs.
if [[ $native_only == 1 ]]; then
  lake build Noctium.Cli Noctium.Compiler Noctium.Frontend Noctium.Semantics
  base_lean_path=$(lake env printenv LEAN_PATH)
fi
export LEAN_PATH="$scratch/oleans:$base_lean_path"
token_module="$scratch/oleans/examples/openzeppelin/ConfidentialToken.olean"
if [[ $native_only == 1 ]]; then
  lean -o "$token_module" examples/openzeppelin/ConfidentialToken.lean
fi
[[ -s "$token_module" && ! -L "$token_module" ]]
# The CLI launches the source frontend through Lake, which prepends the
# project library path. Reject a stale project import before reading plans.
lake env lean --deps examples/openzeppelin/ConfidentialTokenComposition.lean > "$scratch/imports"
if ! grep -Fxq "$token_module" "$scratch/imports"; then
  echo 'The caller resolves a different token module. Check .lake/build/lib/lean/examples for stale outputs.' >&2
  exit 1
fi
lean --run NoctiumMain.lean compile examples/openzeppelin/ConfidentialToken.lean \
  --target "$target" --emit ledger --emit witness --output "$artifacts/callee"
lean --run NoctiumMain.lean compile examples/openzeppelin/ConfidentialTokenComposition.lean \
  --target "$target" --emit ledger --emit witness --output "$artifacts/caller"

shasum -a 256 \
  "$artifacts/caller/OpenZeppelinPort.TokenMinter.claimMint.impact.json" \
  "$artifacts/callee/OpenZeppelinPort.ConfidentialToken.mint.impact.json"
NOCTIUM_MINT_BINDING_ARTIFACTS="$artifacts" \
  cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked --offline \
    --no-default-features --features zkir-321 --test confidential_token \
    confidential_token_mint_binds_recipient_and_amount_across_calls \
    -- --ignored --exact --nocapture | tee "$scratch/native.log"
grep -q '^test result: ok\. 1 passed; 0 failed;' "$scratch/native.log" || {
  echo 'expected exactly one passing mint integration test' >&2
  exit 1
}

echo 'mint native replay passed with fresh plans and composition controls'
