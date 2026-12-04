#!/usr/bin/env bash
set -Eeuo pipefail

if (( $# > 1 )); then
  printf 'Usage: %s [receipt.json]\n' "$0" >&2
  exit 2
fi

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
receipt_path="${1:-$repo_root/docs/development/partially-positional-record-receipt.json}"
if [[ ! -f "$receipt_path" ]]; then
  printf 'Receipt file does not exist: %s\n' "$receipt_path" >&2
  exit 2
fi
receipt_path="$(cd "$(dirname "$receipt_path")" && pwd)/$(basename "$receipt_path")"

git_common_dir="$(git -C "$repo_root" rev-parse --path-format=absolute --git-common-dir)"
shared_root="${NOCTIUM_SHARED_ROOT:-$(cd "$(dirname "$git_common_dir")" && pwd)}"
shared_root="$(cd "$shared_root" && pwd)"
export NOCTIUM_SHARED_ROOT="$shared_root"

compactc="${COMPACTC_0361:?Set COMPACTC_0361 to Compact compiler 0.36.1}"
runtime_package="${COMPACT_RUNTIME_0210:?Set COMPACT_RUNTIME_0210 to the Compact Runtime 0.21.0 package}"
compactc="$(cd "$(dirname "$compactc")" && pwd)/$(basename "$compactc")"
runtime_package="$(cd "$runtime_package" && pwd)"

rust_bin="${NOCTIUM_RUST_BIN:-$shared_root/build/toolchains/rustup/toolchains/1.100.0-aarch64-apple-darwin/bin}"
rustc_bin="${RUSTC_BIN:-$rust_bin/rustc}"
cargo_bin="${CARGO_BIN:-$rust_bin/cargo}"
[[ -x "$rustc_bin" ]] || { printf 'Pinned rustc is not executable: %s\n' "$rustc_bin" >&2; exit 2; }
[[ -x "$cargo_bin" ]] || { printf 'Pinned cargo is not executable: %s\n' "$cargo_bin" >&2; exit 2; }

node --input-type=module - "$receipt_path" "$repo_root" "$compactc" \
  "$runtime_package/package.json" <<'NODE'
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';

const [receiptPath, repoRoot, compactcPath, runtimeManifestPath] = process.argv.slice(2);
const receipt = JSON.parse(readFileSync(receiptPath, 'utf8'));
const sha256 = path => createHash('sha256').update(readFileSync(path)).digest('hex');
const runtimeManifest = JSON.parse(readFileSync(runtimeManifestPath, 'utf8'));

assert.equal(sha256(compactcPath), receipt.toolchains.compactCompilerSha256,
  'Compact compiler SHA-256 differs from the receipt');
assert.equal(sha256(runtimeManifestPath), receipt.toolchains.compactRuntimePackageSha256,
  'Compact Runtime package.json SHA-256 differs from the receipt');
assert.equal(runtimeManifest.version, receipt.toolchains.compactRuntime,
  'Compact Runtime version differs from the receipt');

const sourceEntries = Object.entries(receipt.sourceSha256);
assert.equal(sourceEntries.length, 3, 'receipt must pin three source files');
for (const [relativePath, expected] of sourceEntries) {
  assert.equal(sha256(join(repoRoot, relativePath)), expected,
    `source SHA-256 mismatch for ${relativePath}`);
}

console.log('Pinned Compact inputs and three source files match the receipt.');
NODE

export CARGO_HOME="${CARGO_HOME:-$shared_root/build/toolchains/cargo}"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$shared_root/runtime/target}"
export LAKE_CACHE_DIR="${LAKE_CACHE_DIR:-$shared_root/.lake/artifact-cache}"
export LAKE_ARTIFACT_CACHE="${LAKE_ARTIFACT_CACHE:-true}"
export LAKE_RESTORE_ARTIFACTS="${LAKE_RESTORE_ARTIFACTS:-true}"
export RUSTC="$rustc_bin"

compact_version="$("$compactc" --version)"
rustc_version="$("$rustc_bin" --version)"
cargo_version="$("$cargo_bin" --version)"
[[ "$compact_version" == '0.36.1 (7fa3a117c 2026-11-11)' ]] || {
  printf 'Unexpected Compact compiler version: %s\n' "$compact_version" >&2
  exit 1
}
[[ "$rustc_version" == 'rustc 1.100.0 '* ]] || {
  printf 'Unexpected rustc version: %s\n' "$rustc_version" >&2
  exit 1
}
[[ "$cargo_version" == 'cargo 1.100.0 '* ]] || {
  printf 'Unexpected Cargo version: %s\n' "$cargo_version" >&2
  exit 1
}

experiments="$repo_root/build/experiments"
mkdir -p "$experiments"
scratch="$(mktemp -d "$experiments/2174-partially-positional-record.XXXXXX")"
cleanup() {
  rm -rf "$scratch"
}
trap cleanup EXIT

native_directory="$scratch/partially-positional-record"
control_directory="$scratch/readable-record-construction"
oracle_output="$scratch/compact-oracle.json"
mkdir -p "$native_directory" "$control_directory"

printf 'Replay directory: %s\n' "$scratch"
printf 'Compact compiler: %s\n' "$compact_version"
printf 'Rust toolchain: %s; %s\n' "$rustc_version" "$cargo_version"
printf 'Shared root: %s\n' "$shared_root"

node "$repo_root/tests/compact/partially-positional-record.mjs" \
  "$compactc" "$runtime_package" > "$oracle_output"

cd "$repo_root"
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend

lean_version="$(lake env lean --version)"
[[ "$lean_version" == 'Lean (version 4.35.0,'* ]] || {
  printf 'Unexpected Lean version: %s\n' "$lean_version" >&2
  exit 1
}
printf 'Lean toolchain: %s\n' "$lean_version"

lake env lean tests/PartiallyPositionalRecord.lean
lake env lean --run NoctiumMain.lean compile tests/PartiallyPositionalRecord.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --emit witness --output "$native_directory"

node --input-type=module - "$receipt_path" "$repo_root" "$runtime_package/package.json" \
  "$oracle_output" "$native_directory" "$compactc" "$compact_version" "$lean_version" \
  "$rustc_version" "$cargo_version" <<'NODE'
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';

const [receiptPath, repoRoot, runtimeManifestPath, oraclePath, artifactsDirectory,
  compactcPath, compactVersion, leanVersion, rustcVersion, cargoVersion] = process.argv.slice(2);
const receipt = JSON.parse(readFileSync(receiptPath, 'utf8'));
const sha256 = path => createHash('sha256').update(readFileSync(path)).digest('hex');
const runtimeManifest = JSON.parse(readFileSync(runtimeManifestPath, 'utf8'));
const leanVersionMatch = leanVersion.match(/Lean \(version ([^,]+),/);

assert.equal(compactVersion, receipt.toolchains.compactCompiler,
  'Compact compiler version differs from the receipt');
assert.equal(sha256(compactcPath), receipt.toolchains.compactCompilerSha256,
  'Compact compiler SHA-256 differs from the receipt');
assert.equal(sha256(runtimeManifestPath), receipt.toolchains.compactRuntimePackageSha256,
  'Compact Runtime package.json SHA-256 differs from the receipt');
assert.equal(runtimeManifest.version, receipt.toolchains.compactRuntime,
  'Compact Runtime version differs from the receipt');
assert.ok(leanVersionMatch, `unrecognized Lean version output: ${leanVersion}`);
assert.equal(leanVersionMatch[1], receipt.toolchains.lean,
  'Lean version differs from the receipt');
assert.equal(rustcVersion.split(' ')[1], receipt.toolchains.rust,
  'rustc version differs from the receipt');
assert.equal(cargoVersion.split(' ')[1], receipt.toolchains.rust,
  'Cargo version differs from the receipt');

const sourceEntries = Object.entries(receipt.sourceSha256);
assert.equal(sourceEntries.length, 3, 'receipt must pin three source files');
for (const [relativePath, expected] of sourceEntries) {
  const actual = sha256(join(repoRoot, relativePath));
  assert.equal(actual, expected, `source SHA-256 mismatch for ${relativePath}`);
}

const oracleSha256 = sha256(oraclePath);
assert.equal(oracleSha256, receipt.compactObservation.runnerOutputSha256,
  'Compact oracle output SHA-256 differs from the receipt');

const artifactEntries = Object.entries(receipt.freshArtifactSha256);
assert.equal(artifactEntries.length, 5, 'receipt must pin five native artifacts');
const artifactSha256 = {};
for (const [fileName, expected] of artifactEntries) {
  const actual = sha256(join(artifactsDirectory, fileName));
  assert.equal(actual, expected, `native artifact SHA-256 mismatch for ${fileName}`);
  artifactSha256[fileName] = actual;
}

console.log(JSON.stringify({
  status: 'verified',
  toolchains: {
    compactCompiler: compactVersion,
    compactRuntime: runtimeManifest.version,
    lean: leanVersionMatch[1],
    rustc: rustcVersion,
    cargo: cargoVersion,
  },
  sourceSha256: Object.fromEntries(sourceEntries),
  compactOracleSha256: oracleSha256,
  nativeArtifactSha256: artifactSha256,
}, null, 2));
NODE

NOCTIUM_POSITIONAL_RECORD_DIR="$native_directory" \
  "$cargo_bin" test --manifest-path "$repo_root/runtime/Cargo.toml" --locked --offline \
  --no-default-features --features zkir-321 --test partially_positional_record -- \
  --ignored --exact partially_positional_record_binds_declared_fields_and_rejects_changed_result \
  --nocapture

node "$repo_root/tests/compact/readable-record-construction.mjs" \
  "$compactc" "$runtime_package"
lake env lean tests/ReadableRecordConstruction.lean
lake env lean --run NoctiumMain.lean compile tests/ReadableRecordConstruction.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --emit witness --output "$control_directory"
NOCTIUM_RECORD_CONSTRUCTION_DIR="$control_directory" \
  "$cargo_bin" test --manifest-path "$repo_root/runtime/Cargo.toml" --locked --offline \
    --no-default-features --features zkir-321 --test readable_record_construction \
    readable_record_construction_preserves_provider_order_and_field_order -- \
    --ignored --exact --nocapture

printf 'Partially positional record replay passed. Temporary outputs removed on exit.\n'
