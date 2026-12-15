#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
repo="$PWD"
cache="$repo"
if [[ "$repo" == */build/worktrees/* ]]; then
  cache="$(cd "$repo/../../.." && pwd)"
fi
export CARGO_HOME="${CARGO_HOME:-$cache/build/toolchains/cargo}"
export RUSTUP_HOME="${RUSTUP_HOME:-$cache/build/toolchains/rustup}"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$cache/runtime/target}"
export CARGO_NET_OFFLINE=true
export CARGO_PROFILE_TEST_DEBUG=0 CARGO_INCREMENTAL=0
export PATH="$CARGO_HOME/bin:$PATH"
export NOCTIUM_ELIGIBILITY_ESCROW_SRS_DIR="$cache/build/verified-params/ledger-9-zkir-321"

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
  --no-default-features --features zkir-321 --test eligibility_escrow_proof \
  -- --ignored --exact --nocapture
