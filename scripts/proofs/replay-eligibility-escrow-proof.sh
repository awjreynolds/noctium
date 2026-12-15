#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
unset LEAN_PATH LEAN_SRC_PATH
export CARGO_NET_OFFLINE=true CARGO_PROFILE_TEST_DEBUG=0
export NOCTIUM_ELIGIBILITY_ESCROW_SRS_DIR="$NOCTIUM_CHECKOUT/build/verified-params/ledger-9-zkir-321"

mkdir -p build/experiments
scratch="$(mktemp -d "$PWD/build/experiments/eligibility-proof.XXXXXX")"
trap 'rm -rf -- "$scratch"' EXIT
mkdir -p "$scratch/examples" "$scratch/proofs" "$scratch/artifacts"
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend Noctium.Semantics \
  Noctium.Verification.SourceEffects
export LEAN_PATH="$scratch:$(lake env printenv LEAN_PATH)"
lean -o "$scratch/examples/EligibilityEscrow.olean" examples/EligibilityEscrow.lean
lean -o "$scratch/proofs/EligibilityEscrow.olean" proofs/EligibilityEscrow.lean
lean --run NoctiumMain.lean compile examples/EligibilityEscrow.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --emit witness --output "$scratch/artifacts"
export NOCTIUM_ELIGIBILITY_ESCROW_DIR="$scratch/artifacts"
cargo +1.100.0 test --offline --locked --manifest-path runtime/Cargo.toml \
  --no-default-features --features zkir-321 --test eligibility_escrow --test eligibility_escrow_proof \
  -- --ignored --exact --nocapture
