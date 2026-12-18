#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/sdk-approval.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
lake build Noctium.Verification.ImpactDecimal
mkdir -p "$scratch/proofs"
export LEAN_PATH
LEAN_PATH="$scratch:$(lake env printenv LEAN_PATH)"
for name in SDKRecovery SDKApprovalIdentity; do
  lean -DwarningAsError=true -o "$scratch/proofs/$name.olean" "proofs/$name.lean"
done
lean -DwarningAsError=true --run scripts/proofs/SDKApprovalIdentity.lean

tests=(
  wallet_requests_share_the_typed_runtime_deployment_identity
  wallet_requests_share_the_maintenance_event
  unbound_adapter_refuses_to_request_wallet_service
  wallet_requests_share_the_plain_host_call_identity
  changed_funded_intent_never_reaches_signing
  persistence_tests::failed_reload_preserves_receipt_bytes_but_refuses_current_state
  persistence_tests::rejected_cancel_keeps_the_outstanding_private_cas
  persistence_tests::crossed_digest_reply_refuses_terminal_cas_and_retries_frozen_record
)
cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml --lib \
  --no-default-features --features zkir-321 -- --exact --color never --format pretty \
  "${tests[@]/#/native_client::tests::}" | tee "$scratch/approval.log"
for name in "${tests[@]}"; do
  grep -Fxq "test native_client::tests::$name ... ok" "$scratch/approval.log"
done
