#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
: "${NOCTIUM_LOCALNET_RPC:?set the disposable development node endpoint}"
export MIDNIGHT_PP="${MIDNIGHT_PP:-$NOCTIUM_CHECKOUT/build/verified-params}"
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/prepared-move.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
export NOCTIUM_CALLER_DIR="$scratch/emitted"
lake build noctium
profile=profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json
compiler=$(python3 -B scripts/compiler_identity.py built tests/ContractCaller.lean "$profile")
NOCTIUM_CALLER_COMPILER=$(python3 -c 'import json, sys; print(json.loads(sys.argv[1])["compilerDigest"])' "$compiler")
export NOCTIUM_CALLER_COMPILER
lake env .lake/build/bin/noctium compile tests/ContractCaller.lean --target "$profile" \
  --emit ledger --output "$NOCTIUM_CALLER_DIR"
names=(
  assembly::prepared_callee::tests::prepared_move_binds_parent_state_key_and_single_result
  localnet::tests::prepared_move::prepared_move_finalizes_and_checks_recovery_without_private_writes
)
cargo test --locked --offline --manifest-path runtime/Cargo.toml --features localnet --lib \
  -- --ignored --exact --show-output --test-threads=1 "${names[@]}" | tee "$scratch/tests.log"
for name in "${names[@]}"; do
  grep -Fxq "test $name ... ok" "$scratch/tests.log"
done
