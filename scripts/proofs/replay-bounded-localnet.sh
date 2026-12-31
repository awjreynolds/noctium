#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
record="$PWD/build/experiments/bounded-live.json"
if [[ -e $record ]]; then
  echo "A live record exists: $record. Keep or remove it before another run." >&2
  exit 2
fi
export CARGO_HOME="${CARGO_HOME:-$HOME/.cargo}"
export RUSTUP_HOME="${RUSTUP_HOME:-$HOME/.rustup}"
export NOCTIUM_ZKIR_BUILD_DIR="$NOCTIUM_CHECKOUT/build/zkir"
export RAYON_NUM_THREADS=4
export LEAN_NUM_THREADS=2
export CARGO_BUILD_JOBS=4
mkdir -p build/experiments
work=$(mktemp -d "$PWD/build/experiments/bounded-live.XXXXXXXX")
trap 'rm -rf -- "${work:?}"' EXIT
lake build noctium Noctium.Cli Noctium.Compiler Noctium.Frontend Noctium.Semantics \
  Noctium.Verification
cargo=(--locked --offline --manifest-path runtime/Cargo.toml)
cargo +1.100.0 build "${cargo[@]}" --bin noctium-bundle
cargo +1.100.0 test "${cargo[@]}" --no-run --lib --test guarded_witness
cargo +1.100.0 build "${cargo[@]}" --features localnet --bin noctium-bundle
cargo +1.100.0 test "${cargo[@]}" --no-run --features localnet --test bounded_scalars_finality \
  --test typed_witness_localnet --test eligibility_escrow_funded
python3 -B scripts/proofs/replay-bounded-scalars-finality.py
python3 -B scripts/proofs/replay-guarded-witness-finality.py >"$work/guarded"
python3 -B scripts/proofs/replay-eligibility-escrow-funded.py
python3 -B scripts/proofs/bounded-trace.py join "$work/guarded" "$record"
python3 -B scripts/proofs/bounded-trace.py try "$record"
