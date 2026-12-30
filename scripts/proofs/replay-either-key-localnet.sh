#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
if [[ $CARGO_TARGET_DIR != "$PWD/runtime/target" ]]; then
  echo "EitherKey requires this checkout's runtime/target" >&2
  exit 2
fi
if [[ ${1:-} == --check-target ]]; then exit 0; fi
subject=stop name=either-key
if [[ ${1:-} == --release ]]; then
  subject=release name=release
  shift
fi
record="$PWD/build/experiments/$name-live.json"
if [[ ${1:-} != --offline && -e $record ]]; then
  echo "A live record exists: $record. Keep or remove it before another run." >&2
  exit 2
fi
node scripts/proofs/check-either-key-pair.mjs
node scripts/proofs/check-release-run.mjs
umask 077
mkdir -p build/experiments
work=$(mktemp -d "$PWD/build/experiments/$name-live.XXXXXXXX")
trap 'rm -rf -- "${work:?}"' EXIT
export RAYON_NUM_THREADS=4
export LEAN_NUM_THREADS=2
export CARGO_BUILD_JOBS=4
cargo build --locked --offline --manifest-path runtime/Cargo.toml --features localnet \
  --bin noctium-bundle --bin noctium-replay --example native_client
bash scripts/proofs/either-key-fields.sh "$work" "$subject"
node scripts/proofs/either-key-localnet.mjs prepare "$work" "$subject"
"$CARGO_TARGET_DIR/debug/examples/native_client" --check-either-key "$work"
digest=$(cat "$work/expected.json" "$work/readback.json" | shasum -a 256 | cut -d' ' -f1)
if [[ ${1:-} == --offline ]]; then
  echo "NOT RUN: the local network. The offline part passed." >&2
  exit 0
fi
node scripts/proofs/either-key-localnet.mjs live "$work" "$subject" "$digest"
cp -n "$work/live.json" "$record"
if [[ $subject == release ]]; then python3 -B scripts/proofs/release-trace.py try "$record"; fi
