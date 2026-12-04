#!/usr/bin/env bash
set -euo pipefail

repo_root=$(git rev-parse --show-toplevel)
cd "$repo_root"

main_checkout=$(printenv MAIN_CHECKOUT || true)
if [[ -z "$main_checkout" ]]; then
  main_checkout=$(git worktree list --porcelain | sed -n '1s/^worktree //p')
fi
if [[ -z "$main_checkout" ]]; then
  printf '%s\n' 'Set MAIN_CHECKOUT to the main Noctium checkout.' >&2
  exit 1
fi

compactc=$(printenv COMPACTC_0361 || true)
if [[ -z "$compactc" ]]; then
  compactc="$main_checkout/build/experiments/1647-immediate-merge/compact-bin/compactc"
fi
runtime=$(printenv COMPACT_RUNTIME_0210 || true)
if [[ -z "$runtime" ]]; then
  runtime="$main_checkout/build/experiments/1647-immediate-merge/compact-runtime/package"
fi

rust_bin=$(printenv RUST_TOOLCHAIN_BIN || true)
rustc_cmd=
cargo_cmd=$(printenv CARGO || true)
if [[ -n "$rust_bin" ]]; then
  rustc_cmd="$rust_bin/rustc"
  if [[ -z "$cargo_cmd" ]]; then
    cargo_cmd="$rust_bin/cargo"
  fi
else
  rustc_cmd=$(command -v rustc || true)
  if [[ -z "$cargo_cmd" ]]; then
    cargo_cmd=$(command -v cargo || true)
  fi
fi
if [[ -z "$rustc_cmd" || -z "$cargo_cmd" ]]; then
  toolchains="$main_checkout/build/toolchains/rustup/toolchains"
  rust_toolchain=
  if [[ -d "$toolchains" ]]; then
    rust_toolchain=$(find "$toolchains" -mindepth 1 -maxdepth 1 \
      -type d -name '1.100.0-*' -print -quit)
  fi
  if [[ -n "$rust_toolchain" ]]; then
    rust_bin="$rust_toolchain/bin"
    rustc_cmd="$rust_bin/rustc"
    if [[ -z "$cargo_cmd" ]]; then
      cargo_cmd="$rust_bin/cargo"
    fi
  fi
fi
if [[ -z "$rustc_cmd" || -z "$cargo_cmd" || ! -x "$cargo_cmd" || ! -x "$rustc_cmd" ]]; then
  printf '%s\n' 'Pinned Rust 1.100.0 Cargo and rustc are required.' >&2
  exit 1
fi

if [[ -n "$rust_bin" ]]; then
  export PATH="$rust_bin:$PATH"
fi
export RUSTC="$rustc_cmd"
CARGO_HOME=$(printenv CARGO_HOME || true)
if [[ -z "$CARGO_HOME" ]]; then
  CARGO_HOME="$main_checkout/build/toolchains/cargo"
fi
CARGO_TARGET_DIR=$(printenv CARGO_TARGET_DIR || true)
if [[ -z "$CARGO_TARGET_DIR" ]]; then
  CARGO_TARGET_DIR="$main_checkout/runtime/target"
fi
LAKE_CACHE_DIR=$(printenv LAKE_CACHE_DIR || true)
if [[ -z "$LAKE_CACHE_DIR" ]]; then
  LAKE_CACHE_DIR="$main_checkout/.lake/artifact-cache"
fi
export CARGO_HOME CARGO_TARGET_DIR LAKE_CACHE_DIR
export LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true

if [[ ! -x "$compactc" || ! -d "$runtime" ]]; then
  printf '%s\n' 'Set COMPACTC_0361 and COMPACT_RUNTIME_0210 to the pinned tools.' >&2
  exit 1
fi
compiler_version=$("$compactc" --version)
case "$compiler_version" in
  '0.36.1 (7fa3a117c'*) ;;
  *)
    printf 'Unexpected Compact compiler: %s\n' "$compiler_version" >&2
    exit 1
    ;;
esac
lean_version=$(lake env lean --version)
case "$lean_version" in
  'Lean (version 4.35.0,'*) ;;
  *)
    printf 'Unexpected Lean toolchain: %s\n' "$lean_version" >&2
    exit 1
    ;;
esac
if ! cargo_version=$("$cargo_cmd" --version) ||
  [[ ! "$cargo_version" =~ ^cargo[[:blank:]]+1\.100\.0([[:blank:]]|$) ]] ||
  ! rustc_version=$("$RUSTC" --version) ||
  [[ ! "$rustc_version" =~ ^rustc[[:blank:]]+1\.100\.0([[:blank:]]|$) ]]; then
  printf '%s\n' 'The selected Rust toolchain is not 1.100.0.' >&2
  exit 1
fi
node - "$runtime/package.json" <<'NODE'
const pkg = require(process.argv[2]);
if (pkg.name !== '@midnight-ntwrk/compact-runtime' || pkg.version !== '0.21.0') {
  throw new Error('Expected @midnight-ntwrk/compact-runtime 0.21.0');
}
NODE

lake build noctium Noctium:shared

receipt="$repo_root/docs/development/strict-block-time-call-receipt.json"
experiments="$repo_root/build/experiments"
mkdir -p "$experiments"
scratch_root=$(mktemp -d "$experiments/2181-strict-block-time-replay.XXXXXX")
trap 'rm -rf "$scratch_root"' EXIT

assert_no_runtime_ancestor() {
  local generated=$1
  local check="$generated/contract/runtime-resolution-check.mjs"
  cat > "$check" <<'NODE'
let missing = false;
try {
  await import('@midnight-ntwrk/compact-runtime');
} catch (error) {
  if (error.code !== 'ERR_MODULE_NOT_FOUND' ||
      !error.message.includes("Cannot find package '@midnight-ntwrk/compact-runtime'")) {
    throw error;
  }
  missing = true;
}
if (!missing) throw new Error('generated tree found an ambient Compact Runtime package');
NODE
  if node "$check"; then
    rm "$check"
  else
    rm "$check"
    return 1
  fi
}

wire_runtime() {
  local generated=$1
  local link="$generated/node_modules/@midnight-ntwrk/compact-runtime"
  mkdir -p "$(dirname "$link")"
  ln -s "$runtime" "$link"
}

verify_receipt() {
  node - "$repo_root" "$1" "$2" <<'NODE'
const { createHash } = require('node:crypto');
const { readFileSync } = require('node:fs');
const { resolve } = require('node:path');
const [root, receiptPath, nativeDirectory] = process.argv.slice(2);
const receipt = JSON.parse(readFileSync(receiptPath, 'utf8'));
const sources = Object.entries(receipt.sourceSha256);
const artifacts = Object.entries(receipt.selectedArtifactsSha256);
if (sources.length !== 3 || artifacts.length !== 5) {
  throw new Error('Expected three source pins and five native artifact pins');
}
function check(file, expected, kind) {
  const actual = createHash('sha256').update(readFileSync(file)).digest('hex');
  if (actual !== expected) {
    throw new Error(kind + ' hash mismatch for ' + file.split('/').pop());
  }
  console.log(kind + ' pin ok: ' + file.split('/').pop());
}
for (const [name, expected] of sources) check(resolve(root, name), expected, 'source');
for (const [name, expected] of artifacts) check(resolve(nativeDirectory, name), expected, 'artifact');
NODE
}

run_pass() {
  local name=$1
  local fresh="$scratch_root/$name"
  local native="$fresh/native"
  local compact="$fresh/compact"
  local control_native="$fresh/control-native"
  local control_compact="$fresh/control-compact"
  local tampered="$fresh/tampered-receipt.json"
  if [[ -e "$fresh" ]]; then
    printf 'Scratch path was not clean: %s\n' "$fresh" >&2
    exit 1
  fi
  mkdir -p "$fresh"

  printf 'Replay pass: %s\n' "$name"
  lake env lean tests/StrictBlockTimeCall.lean
  lake env lean --run NoctiumMain.lean compile tests/StrictBlockTimeCall.lean \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json --emit ledger --output "$native"
  "$compactc" --skip-zk tests/compact/StrictBlockTimeCall.compact "$compact"
  assert_no_runtime_ancestor "$compact"
  wire_runtime "$compact"
  NOCTIUM_COMPACT_RUNTIME_DIR="$runtime" \
    node tests/compact/strict-block-time-call.mjs "$compact" > "$fresh/strict-compact.json"

  lake env lean tests/NativeBlockTime.lean
  lake env lean --run NoctiumMain.lean compile tests/NativeBlockTime.lean \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json --emit ledger --output "$control_native"
  "$compactc" --skip-zk tests/compact/BlockTime.compact "$control_compact"
  assert_no_runtime_ancestor "$control_compact"
  wire_runtime "$control_compact"
  NOCTIUM_COMPACT_RUNTIME_DIR="$runtime" \
    node tests/compact/block-time.mjs "$control_compact" > "$fresh/control-compact.json"

  verify_receipt "$receipt" "$native"
  cp "$receipt" "$tampered"
  node - "$tampered" <<'NODE'
const { readFileSync, writeFileSync } = require('node:fs');
const receiptPath = process.argv[2];
const receipt = JSON.parse(readFileSync(receiptPath, 'utf8'));
const name = 'StrictTimeCallee.observe.zkir';
const digest = receipt.selectedArtifactsSha256[name];
receipt.selectedArtifactsSha256[name] = (digest[0] === '0' ? '1' : '0') + digest.slice(1);
writeFileSync(receiptPath, JSON.stringify(receipt, null, 2) + '\n');
NODE
  if verify_receipt "$tampered" "$native" > "$fresh/tampered.stdout" 2> "$fresh/tampered.stderr"; then
    printf '%s\n' 'A copied receipt with a changed callee circuit digest passed.' >&2
    exit 1
  fi
  if ! grep -Fq 'artifact hash mismatch for StrictTimeCallee.observe.zkir' "$fresh/tampered.stderr"; then
    cat "$fresh/tampered.stderr" >&2
    printf '%s\n' 'The altered callee digest did not fail at its artifact pin.' >&2
    exit 1
  fi
  if [[ -e "$fresh/native-verification.started" ]]; then
    printf '%s\n' 'Tampered receipt was checked after native verification started.' >&2
    exit 1
  fi
  printf '%s\n' 'Tampered callee circuit digest rejected before native verification.'

  touch "$fresh/native-verification.started"
  NOCTIUM_STRICT_BLOCK_TIME_CALL_DIR="$native" \
    "$cargo_cmd" test --manifest-path "$repo_root/runtime/Cargo.toml" --locked --offline \
    --no-default-features --features zkir-321 --test native_strict_block_time_call \
    strict_callee_result_binds_checked_claim_and_shared_clock -- --ignored --exact
  NOCTIUM_BLOCK_TIME_DIR="$control_native" \
    "$cargo_cmd" test --manifest-path "$repo_root/runtime/Cargo.toml" --locked --offline \
    --no-default-features --features zkir-321 --test native_block_time \
    strict_and_inclusive_block_time_reads_bind_the_native_result -- --ignored --exact
  rm -rf "$fresh"
}

run_pass first
run_pass second
printf '%s\n' 'Two clean strict block-time replay passes completed.'
