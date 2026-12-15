#!/usr/bin/env bash
# Default to local proofs with predicted states. --funded submits five transactions.
set -euo pipefail
umask 077
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
unset LEAN_PATH LEAN_SRC_PATH PYTHONOPTIMIZE
mode=offline
if [[ $# == 1 && $1 == --funded ]]; then
  mode=funded
elif [[ $# != 0 ]]; then
  echo "usage: $0 [--funded]" >&2
  exit 2
fi
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/opaque-byte-cell.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
export CARGO_NET_OFFLINE=true
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
compile=(lake env lean --run NoctiumMain.lean compile tests/OpaqueByteWitnessCell.lean
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json)
"${compile[@]}" --output "$scratch/full"
"${compile[@]}" --emit ledger --emit witness --emit observations --output "$scratch/selected"
python3 -B scripts/proofs/check-opaque-byte-witness.py "$scratch/full" "$scratch/selected"
test_name=localnet::tests::opaque_byte_witness_cell_test::${mode}_opaque_byte_cell
export NOCTIUM_CELL_WORK="$scratch"
export NOCTIUM_CELL_REVISION="$(git rev-parse HEAD)"
export NOCTIUM_CELL_CACHE="${NOCTIUM_CELL_CACHE:-$NOCTIUM_CHECKOUT/build/verified-params/ledger-9-zkir-321}"
export NOCTIUM_CELL_TOOLCHAIN="${NOCTIUM_CELL_TOOLCHAIN:-$NOCTIUM_CHECKOUT/build/experiments/1608-zkir/build-manifest.json}"
NOCTIUM_CELL_MODE="$mode" cargo +1.100.0 test --offline --locked --manifest-path runtime/Cargo.toml \
  --no-default-features --features localnet,zkir-321 --lib "$test_name" \
  -- --exact --ignored --nocapture | tee "$scratch/replay.log"
grep -q '^test result: ok\. 1 passed; 0 failed;' "$scratch/replay.log"
