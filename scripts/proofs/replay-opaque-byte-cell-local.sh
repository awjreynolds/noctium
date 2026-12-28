#!/usr/bin/env bash
# Default to local proofs with predicted states. --funded submits five transactions.
set -euo pipefail
umask 077
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
unset LEAN_PATH LEAN_SRC_PATH PYTHONOPTIMIZE
mode=offline
test_name=localnet::tests::opaque_byte_witness_cell_test::offline_opaque_byte_cell
if [[ $# == 1 && $1 == --funded ]]; then
  mode=funded
  test_name=localnet::tests::opaque_byte_witness_cell_test::funded_opaque_byte_cell
elif [[ $# != 0 ]]; then
  echo "usage: $0 [--funded]" >&2
  exit 2
fi
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/opaque-byte-cell.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
export CARGO_NET_OFFLINE=true
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend noctium
profile=profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json
compiler=$(python3 -B scripts/compiler_identity.py built contracts/OpaqueByteWitnessCell.lean "$profile")
compile=(lake env lean --run NoctiumMain.lean compile contracts/OpaqueByteWitnessCell.lean
  --target "$profile")
"${compile[@]}" --output "$scratch/full"
"${compile[@]}" --emit ledger --emit witness --emit observations --output "$scratch/selected"
python3 -B scripts/proofs/check-opaque-byte-witness.py "$scratch/full" "$scratch/selected"
export NOCTIUM_CELL_WORK="$scratch"
NOCTIUM_CELL_COMPILER_DIGEST=$(python3 -c 'import json, sys; print(json.loads(sys.argv[1])["compilerDigest"])' "$compiler")
export NOCTIUM_CELL_COMPILER_DIGEST
export NOCTIUM_CELL_CACHE="${NOCTIUM_CELL_CACHE:-$NOCTIUM_CHECKOUT/build/verified-params}"
export NOCTIUM_CELL_TOOLCHAIN="${NOCTIUM_CELL_TOOLCHAIN:-$NOCTIUM_CHECKOUT/build/zkir/build-manifest.json}"
NOCTIUM_CELL_MODE="$mode" cargo +1.100.0 test --offline --locked --manifest-path runtime/Cargo.toml \
  --features localnet --lib "$test_name" \
  -- --exact --ignored --nocapture | tee "$scratch/replay.log"
grep -Fxq "test $test_name ... ok" "$scratch/replay.log"
grep -q '^test result: ok\. 1 passed; 0 failed;' "$scratch/replay.log"
