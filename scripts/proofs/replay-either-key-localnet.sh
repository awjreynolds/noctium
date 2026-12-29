#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
if [[ $CARGO_TARGET_DIR != "$PWD/runtime/target" ]]; then
  echo "EitherKey requires this checkout's runtime/target" >&2
  exit 2
fi
if [[ ${1:-} == --check-target ]]; then exit 0; fi
node scripts/proofs/check-either-key-pair.mjs
umask 077
mkdir -p build/experiments
work=$(mktemp -d "$PWD/build/experiments/either-key-live.XXXXXXXX")
trap 'rm -rf -- "${work:?}"' EXIT
export RAYON_NUM_THREADS=4
export LEAN_NUM_THREADS=2
export CARGO_BUILD_JOBS=4
cargo build --locked --offline --manifest-path runtime/Cargo.toml --features localnet \
  --bin noctium-bundle --bin noctium-replay --example native_client
bash scripts/proofs/either-key-fields.sh "$work"
node scripts/proofs/either-key-localnet.mjs prepare "$work"
digest=$(shasum -a 256 "$work/expected.json" | cut -d' ' -f1)
"$CARGO_TARGET_DIR/debug/examples/native_client" --check-either-key "$work"
node scripts/proofs/either-key-localnet.mjs live "$work" "$digest"
