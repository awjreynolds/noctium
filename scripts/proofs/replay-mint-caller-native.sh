#!/usr/bin/env bash
# Source-first caller proof and fresh-artifact native composition replay.
set -euo pipefail
umask 077
cd "$(dirname "$0")/../.."
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/mint-caller-native.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
source scripts/noctium-dev-env.sh

linked=0
if [[ $# == 1 && $1 == --linked ]]; then
  test -f "${NOCTIUM_CLAIM_MINT_PROOF_SRS:?set the official K9 SRS path}"
  test -f "${NOCTIUM_MINT_PROOF_SRS:?set the official K15 SRS path}"
  linked=1
  native_only=0
elif [[ $# == 1 && $1 == --native-only ]]; then
  native_only=1
elif [[ $# == 0 ]]; then
  native_only=0
else
  echo "usage: $0 [--native-only|--linked]" >&2
  exit 2
fi

check_composition_proofs() {
source scripts/proofs/mint-source-closure.sh proofs.ConfidentialTokenMintComposition \
  proofs.ConfidentialTokenMintPairRollback proofs.ConfidentialTokenMintProcessorStatement \
  proofs.ConfidentialTokenMintProcessorCases proofs.ConfidentialTokenReviewedSettlement \
  proofs.ConfidentialTokenMintNativeObservers proofs.ConfidentialTokenMintFreshSupply
isolated_lean -DElab.async=false -DwarningAsError=true proofs/ConfidentialTokenMintFailureFrame.lean
isolated_lean -DElab.async=false -DwarningAsError=true --run scripts/proofs/ConfidentialTokenMintSuccessor.lean
cat > "$scratch/Axioms.lean" <<'EOF'
import Lean
import proofs.ConfidentialTokenMintComposition
import proofs.ConfidentialTokenMintFreshSupply
import proofs.ConfidentialTokenReviewedSettlement
import proofs.ConfidentialTokenMintPairRollback
import proofs.ConfidentialTokenMintProcessorStatement

open Lean

run_cmd do
  let roots := [
    ``OpenZeppelinPort.ConfidentialTokenMintPreviewClaim.checked_arguments,
    ``OpenZeppelinPort.ConfidentialTokenMintPreviewClaim.checked_preimage_iff,
    ``OpenZeppelinPort.ConfidentialTokenMintPreviewClaim.checked_communication_eq_claim,
    ``OpenZeppelinPort.ConfidentialTokenMintProcessorLedger.parsed_program,
    ``OpenZeppelinPort.ConfidentialTokenMintProcessorLedger.checked_ledger_execution,
    ``OpenZeppelinPort.ConfidentialTokenMintProcessorPair.recovered_source,
    ``OpenZeppelinPort.ConfidentialTokenMintProcessorPair.agreed_inputs,
    ``OpenZeppelinPort.ConfidentialTokenMintProcessorPair.mismatch_preserves_snapshot,
    ``OpenZeppelinPort.ConfidentialTokenMintProcessorPair.commit_once,
    ``OpenZeppelinPort.ConfidentialTokenMintProcessorSchedule.checked_run_schedule,
    ``OpenZeppelinPort.ConfidentialTokenMintProcessorCredit.accepted_transition,
    ``OpenZeppelinPort.ConfidentialTokenMintProcessorStatement.accepted_statement,
    ``OpenZeppelinPort.ConfidentialTokenMintProcessorStatement.statement_iff,
    ``OpenZeppelinPort.ConfidentialTokenMintProcessorStatement.checked_mint,
    ``OpenZeppelinPort.ConfidentialTokenMintVMReverse.agreement,
    ``OpenZeppelinPort.ConfidentialTokenMintProcessorStatement.packed_mint,
    ``OpenZeppelinPort.ConfidentialTokenMintPreview.scan_schedule,
    ``OpenZeppelinPort.ConfidentialTokenMintPreview.preview_payload,
    ``OpenZeppelinPort.ConfidentialTokenMintPreview.communication_eq_claim,
    ``OpenZeppelinPort.ConfidentialTokenMintPreview.statement_eq,
    ``OpenZeppelinPort.ConfidentialTokenMintPreview.source_preview_complete,
    ``OpenZeppelinPort.ConfidentialTokenMintPairRollback.reviewed_callee_failure_rolls_back,
    ``OpenZeppelinPort.ConfidentialTokenMintPairRollback.reviewed_overflow_is_nonvacuous,
    ``OpenZeppelinPort.ConfidentialTokenMintFreshSupply.matching_read,
    ``OpenZeppelinPort.ConfidentialTokenMintFreshSupply.failed_read,
    ``OpenZeppelinPort.ConfidentialTokenMintFreshSupply.distinct_fresh_offer_after_positive_mint,
    ``OpenZeppelinPort.ConfidentialTokenMintFreshSupply.distinct_fresh_offers_control,
    ``OpenZeppelinPort.ConfidentialTokenMintFreshSupply.checked_plan_supply_control,
    ``OpenZeppelinPort.ConfidentialTokenClaimProcessor.replay_bound,
    ``OpenZeppelinPort.ConfidentialTokenClaimBinding.request_bounds,
    ``OpenZeppelinPort.ConfidentialTokenClaimBinding.operands_exact,
    ``OpenZeppelinPort.ConfidentialTokenClaimBinding.operands_iff,
    ``OpenZeppelinPort.ConfidentialTokenClaimBinding.checked_pair,
    ``OpenZeppelinPort.ConfidentialTokenClaimBinding.mismatch_rolls_back,
    ``OpenZeppelinPort.ConfidentialTokenClaimObservation.unique,
    ``OpenZeppelinPort.ConfidentialTokenClaimObservation.observed_source,
    ``OpenZeppelinPort.ConfidentialTokenReviewedSettlement.changed_iff,
    ``OpenZeppelinPort.ConfidentialTokenClaimProcessor.replay_satisfies_and_schedule,
    ``OpenZeppelinPort.ConfidentialTokenClaimProcessor.replay_satisfies,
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

target=profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json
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
# Keep the frontend and dependency probe on the same isolated import path.
# A second Lake environment would shadow scratch imports under examples/.
export NOCTIUM_USE_LEAN_PATH=1
lean --deps examples/openzeppelin/ConfidentialTokenComposition.lean > "$scratch/imports"
if ! grep -Fxq "$token_module" "$scratch/imports"; then
  echo 'The caller resolves a different token module. Check .lake/build/lib/lean/examples for stale outputs.' >&2
  exit 1
fi
lean --run NoctiumMain.lean compile examples/openzeppelin/ConfidentialToken.lean \
  --target "$target" --emit ledger --emit witness --output "$artifacts/callee"
lean --run NoctiumMain.lean compile examples/openzeppelin/ConfidentialTokenComposition.lean \
  --target "$target" --emit ledger --emit witness --output "$artifacts/caller"

if [[ $native_only == 0 ]]; then
  cat > "$scratch/CheckArtifacts.lean" <<'EOF'
import proofs.ConfidentialTokenMintProcessorStatement

open OpenZeppelinPort

def main (args : List String) : IO Unit := do
  let [callee, caller] := args | throw (IO.userError "expected callee and caller prefixes")
  let read := fun (path : String) => do pure (← IO.FS.readBinFile path).data.toList
  let zkir ← read (callee ++ ".zkir")
  let impact ← read (callee ++ ".impact.json")
  let claimZkir ← read (caller ++ ".zkir")
  let claimImpact ← read (caller ++ ".impact.json")
  unless ConfidentialTokenMintSoundness.check zkir impact &&
      ConfidentialTokenMintProcessorWhole.checkedArtifact zkir do
    throw (IO.userError "fresh mint failed the source or typed processor artifact checks")
  if ConfidentialTokenMintSoundness.check zkir claimImpact ||
      ConfidentialTokenMintSoundness.check claimZkir impact ||
      ConfidentialTokenMintProcessorWhole.checkedArtifact claimZkir then
    throw (IO.userError "mint artifact checks accepted a caller substitution")
  IO.println "mint artifact checks passed and rejected all three caller substitutions"
EOF
  isolated_lean --run "$scratch/CheckArtifacts.lean" \
    "$artifacts/callee/OpenZeppelinPort.ConfidentialToken.mint" \
    "$artifacts/caller/OpenZeppelinPort.TokenMinter.claimMint"
  isolated_lean -DElab.async=false -DwarningAsError=true --run \
    scripts/proofs/ConfidentialTokenMintFreshSupply.lean \
    "$artifacts/callee/OpenZeppelinPort.ConfidentialToken.mint.impact.json"
fi

shasum -a 256 \
  "$artifacts/caller/OpenZeppelinPort.TokenMinter.claimMint.impact.json" \
  "$artifacts/callee/OpenZeppelinPort.ConfidentialToken.mint.impact.json"
# Keep all decoded public offers local to this replay, including native-only runs.
mkdir -m 700 "$scratch/parents"
NOCTIUM_MINT_PARENT_DIR="$scratch/parents" \
NOCTIUM_MINT_BINDING_ARTIFACTS="$artifacts" \
  cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked --offline \
    --test confidential_token \
    confidential_token_mint_binds_recipient_and_amount_across_calls \
    -- --ignored --exact --nocapture | tee "$scratch/native.log"
grep -Fxq "test confidential_token_mint_binds_recipient_and_amount_across_calls ... ok" "$scratch/native.log"
grep -q '^test result: ok\. 1 passed; 0 failed;' "$scratch/native.log" || {
  echo 'expected exactly one passing mint integration test' >&2
  exit 1
}

NOCTIUM_MINT_PARENT_DIR="$scratch/parents" \
  cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked --offline \
    --lib \
    assembly::mint_parent_replay::replay_mint_parents \
    -- --ignored --exact | tee "$scratch/parent-test.log"
grep -Fxq "test assembly::mint_parent_replay::replay_mint_parents ... ok" "$scratch/parent-test.log"
grep -q '^test result: ok\. 1 passed; 0 failed;' "$scratch/parent-test.log" || {
  echo 'expected exactly one passing mint parent replay' >&2
  exit 1
}
test -s "$scratch/parents/parents.json"
if [[ $native_only == 0 ]]; then
  python3 -B scripts/proofs/test-mint-parent-replay.py "$scratch/parents/parents.json"
fi

echo 'mint native replay passed with fresh plans and composition controls'

if [[ $linked == 1 ]]; then
  mkdir -m 700 "$scratch/cases"
  NOCTIUM_MINT_BINDING_ARTIFACTS="$artifacts" \
    NOCTIUM_LINKED_MINT_CASE_DIR="$scratch/cases" \
    python3 -B scripts/proofs/run-native-assurance.py confidential_token \
      confidential_token_mint_proves_linked_intent -- --ignored --exact --nocapture \
      | tee "$scratch/linked.log"
  grep -Fxq "test confidential_token_mint_proves_linked_intent ... ok" "$scratch/linked.log"
  grep -q '^test result: ok\. 1 passed; 0 failed;' "$scratch/linked.log" || {
    echo 'expected exactly one passing linked mint proof test' >&2
    exit 1
  }
  cargo +1.100.0 build --manifest-path runtime/Cargo.toml --locked --offline \
    --example mint_processor_oracle
  isolated_lean --run scripts/proofs/ConfidentialTokenMintLinkedAgreement.lean --pair \
    "$CARGO_TARGET_DIR/debug/examples/mint_processor_oracle" \
    "$artifacts/callee/OpenZeppelinPort.ConfidentialToken.mint.zkir" \
    "$artifacts/caller/OpenZeppelinPort.TokenMinter.claimMint.zkir" \
    "$scratch/cases"
  isolated_lean -DElab.async=false -DwarningAsError=true --run \
    scripts/proofs/ConfidentialTokenMintLinkedObservers.lean \
    "$artifacts/caller/OpenZeppelinPort.TokenMinter.claimMint.zkir" "$scratch/cases"
  isolated_lean -DElab.async=false -DwarningAsError=true --run \
    scripts/proofs/ConfidentialTokenMintLinkedSuccessor.lean \
    "$artifacts/callee/OpenZeppelinPort.ConfidentialToken.mint.impact.json" "$scratch/cases"
fi
