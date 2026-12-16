#!/usr/bin/env bash
set -euo pipefail

cd "$(git rev-parse --show-toplevel)"
source scripts/noctium-dev-env.sh
receipt=docs/development/two-parent-counter-maximum-c-receipt.json
target_profile=profiles/midnight-ledger-9-zkir-3.2.1-target.json

: "${COMPACTC:?Set the absolute path to the Compact compiler launcher}"
: "${NOCTIUM_COMPACT_RUNTIME_DIR:?Set the absolute path to the installed Compact Runtime package}"
: "${NOCTIUM_COMPACT_RUNTIME_ARCHIVE:?Set the absolute path to the official Compact Runtime archive}"
if [[ $COMPACTC != /* || $NOCTIUM_COMPACT_RUNTIME_DIR != /* || $NOCTIUM_COMPACT_RUNTIME_ARCHIVE != /* ]]; then
  echo 'Use absolute paths for Compact replay inputs.' >&2
  exit 1
fi

verify_input() {
  local expected
  expected=$(jq -er --arg key "$1" '.replayInputSha256[$key]' "$receipt")
  printf '%s  %s\n' "$expected" "$2" | shasum -a 256 -c
}

compact_dir=$(cd -P -- "${COMPACTC%/*}/" && pwd -P)
compact_binary="$compact_dir/compactc.bin"
verify_input compactCompilerLauncher "$COMPACTC"
verify_input compactCompilerBinary "$compact_binary"
verify_input compactRuntimeArchive "$NOCTIUM_COMPACT_RUNTIME_ARCHIVE"
verify_input targetProfile "$target_profile"
# The historical receipt predates the optional continuation dependencies.
# Pin this replay separately. The selected 3.2.1 feature tree and both
# emitted artifacts matched the original in the 15 December qualification.
printf '%s  %s\n' 4bc3c5b2ecef7ff69d5d600a310601ef19ca257bc077d1b5aa1bde9b75a2cd90 \
  runtime/Cargo.lock | shasum -a 256 -c
jq -er '.sourceSha256 | to_entries[] | "\(.value)  \(.key)"' "$receipt" | shasum -a 256 -c

mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/2315-counter-max-c.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
tar -xzf "$NOCTIUM_COMPACT_RUNTIME_ARCHIVE" -C "$scratch"
diff -qr "$scratch/package" "$NOCTIUM_COMPACT_RUNTIME_DIR"

# Preserve the launcher environment while calling the verified binary directly.
test "$(PATH="$compact_dir:$PATH" "$compact_binary" --version)" = "$(jq -er .profile.compactCompiler "$receipt")"
jq -e --arg version "$(jq -er .profile.compactRuntime "$receipt")" \
  '.name == "@midnight-ntwrk/compact-runtime" and .version == $version' \
  "$NOCTIUM_COMPACT_RUNTIME_DIR/package.json" >/dev/null

lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
lake env lean tests/CounterAmounts.lean
lake env lean --run NoctiumMain.lean compile tests/CounterAmounts.lean \
  --target "$target_profile" --emit ledger --output "$scratch/lean"

PATH="$compact_dir:$PATH" "$compact_binary" --skip-zk tests/compact/CounterAmounts.compact "$scratch/compact"
mkdir -p "$scratch/compact/node_modules/@midnight-ntwrk"
ln -s "$NOCTIUM_COMPACT_RUNTIME_DIR" "$scratch/compact/node_modules/@midnight-ntwrk/compact-runtime"
node tests/compact/counter-amounts.mjs "$scratch/compact" > "$scratch/compact-oracle.json"
printf '%s  %s\n' "$(jq -er .freshCompactOracleSha256 "$receipt")" "$scratch/compact-oracle.json" | shasum -a 256 -c
jq -er --arg directory "$scratch/lean" '.selectedNativeSha256 | to_entries[] | "\(.value)  \($directory)/\(.key)"' \
  "$receipt" | shasum -a 256 -c

NOCTIUM_COUNTER_AMOUNTS_DIR="$scratch/lean" \
  NOCTIUM_COUNTER_MAXIMUM_ORACLE_PATH="$scratch/compact-oracle.json" \
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml --no-default-features \
  --features zkir-321 --test counter_maximum_snapshot_ffi \
  two_parent_counter_maximum_and_rollback_match_compact_snapshot -- --exact --ignored \
  | tee "$scratch/native.log"
grep -Fx 'test two_parent_counter_maximum_and_rollback_match_compact_snapshot ... ok' "$scratch/native.log"
