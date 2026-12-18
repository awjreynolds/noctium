#!/usr/bin/env bash
# Offline ScalarWitness.claim K7, macOS ARM64. No wallet or node.
set -euo pipefail
umask 077

if (( $# > 1 )) || [[ ${1:-} == -* ]]; then
  echo "usage: $0 [K7_WEB_DIRECTORY]" >&2
  exit 2
fi
if [[ $(uname -s) != Darwin || $(uname -m) != arm64 ]]; then
  echo "Swift K7 replay requires macOS ARM64 and Xcode." >&2
  exit 2
fi

web=${1:+$(cd "$1" && pwd)}
cd "$(dirname "$0")/../.."
# shellcheck source=/dev/null
source scripts/noctium-dev-env.sh
web=${web:-$NOCTIUM_CHECKOUT/build/experiments/1657-k7/web}
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/swift-rust-k7.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

# Keep the host's shared native libraries and provisioned parameters unchanged.
unset CARGO_BUILD_BUILD_DIR DYLD_LIBRARY_PATH DYLD_FALLBACK_LIBRARY_PATH DYLD_INSERT_LIBRARIES
export CARGO_TARGET_DIR="$scratch/cargo" CARGO_NET_OFFLINE=true RUSTUP_AUTO_INSTALL=0
export CLANG_MODULE_CACHE_PATH="$scratch/clang-cache" SWIFTPM_MODULECACHE_OVERRIDE="$scratch/clang-cache"
export XDG_CACHE_HOME="$scratch/swiftpm-cache"
export NOCTIUM_SWIFT_PROOF_FIXTURE="$scratch/fixture"
export NOCTIUM_SWIFT_CROSS_HOST_CORPUS="$PWD/tests/fixtures/k7-rust-swift-corpus.json"
export NOCTIUM_SWIFT_RUST_CORPUS="$NOCTIUM_SWIFT_CROSS_HOST_CORPUS"
export NOCTIUM_SWIFT_RUST_REPORT="$scratch/statement.json"
export NOCTIUM_WITNESS_PUBLIC_BUNDLE="$web/bundle" NOCTIUM_WITNESS_PUBLIC_PARAMETERS="$scratch/fixture/srs"
export NOCTIUM_WITNESS_PUBLIC_MANIFEST_SHA256=700921cb3508d792be61db36f46021272a938f381c5e7d4654b8ab37b471ddfc
export NOCTIUM_WITNESS_PUBLIC_PARAMETERS_SHA256=e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d

python3 -B - "$web" <<'PY'
import hashlib
import json
import os
from pathlib import Path
import sys

def pinned(path, expected):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != expected:
        sys.exit(f"SHA-256 mismatch for {path}")
    return data

web = Path(sys.argv[1])
manifest = os.environ["NOCTIUM_WITNESS_PUBLIC_MANIFEST_SHA256"]
parameters = os.environ["NOCTIUM_WITNESS_PUBLIC_PARAMETERS_SHA256"]
pinned(web / "bundle/manifest.json", manifest)
srs = pinned(web / "srs", parameters)
pinned(Path(os.environ["NOCTIUM_SWIFT_RUST_CORPUS"]),
       "8785e2106e7a952af9accd5094ac3617f7b433edb15850676504f4f20d220da0")
target = json.loads((web / "target.json").read_bytes())
expected = {"abiVersion": 1, "profile": "midnight-ledger-9-zkir-3.2.1", "k": 7,
            "trustedManifestSha256": manifest, "proofParametersSha256": parameters}
for key, value in expected.items():
    if type(target.get(key)) is not type(value) or target[key] != value:
        sys.exit(f"Unexpected target field {key}")
fixture = Path(os.environ["NOCTIUM_SWIFT_PROOF_FIXTURE"])
fixture.mkdir()
(fixture / "srs").write_bytes(srs)
(fixture / "target.json").write_text(json.dumps({
    **expected, "bundleDirectory": str(web / "bundle"), "ttl": 2000000000,
}))
PY

run_swift_cases() {
  local mode=$1
  shift
  local package="$scratch/$mode" log="$scratch/$mode.log" filter="" selector
  local package_args=("$package" aarch64-apple-darwin)
  if [[ $mode == transaction ]]; then package_args=(--localnet "${package_args[@]}"); fi
  for selector in "$@"; do filter+="${filter:+|}$selector"; done
  echo "Building macOS ARM64 package for $mode"
  if ! bash sdk/swift/package.sh "${package_args[@]}" \
      > "$scratch/$mode-build.log" 2>&1; then
    tail -40 "$scratch/$mode-build.log" >&2
    exit 1
  fi
  printf '%s static archive SHA-256 ' "$mode"
  shasum -a 256 < "$package/CNoctium.xcframework/macos-arm64/libnoctium_runtime.a"
  if ! swift test --disable-sandbox --disable-automatic-resolution --skip-update \
      --package-path "$package" --scratch-path "$scratch/$mode-build" \
      --cache-path "$scratch/swift-cache" --manifest-cache local --filter "$filter" \
      > "$log" 2>&1; then
    grep -v 'NOCTIUM_SWIFT_STATEMENT' "$log" | tail -25 >&2
    exit 1
  fi
  for selector in "$@"; do
    local name="Test Case '-[NoctiumTests.${selector/\// }]'"
    if [[ $(grep -Fc "$name started." "$log") != 1 || $(grep -Fc "$name passed" "$log") != 1 ]]; then
      echo "Expected one passing Swift test for $selector" >&2
      exit 1
    fi
    echo "Passed $selector"
  done
}

run_swift_cases proof WitnessSessionTests/testAuthenticatedWitnessProvesLocally \
  WitnessHandoffTests/testAuthenticatedWitnessHandoffAndProofCancellation
python3 -B - "$scratch/proof.log" "$NOCTIUM_SWIFT_RUST_REPORT" <<'PY'
import json
from pathlib import Path
import sys

prefix = "NOCTIUM_SWIFT_STATEMENT "
lines = Path(sys.argv[1]).read_text().splitlines()
reports = [json.loads(line[len(prefix):]) for line in lines if line.startswith(prefix)]
if len(reports) != 1 or reports[0].get("staleReplyRejected") is not True:
    sys.exit("Expected one Swift statement with a refused stale callback")
Path(sys.argv[2]).write_text(json.dumps(reports[0]))
PY

selector=packaged_swift_and_rust_verify_one_scalar_witness_statement
if ! MACOSX_DEPLOYMENT_TARGET=13.0 cargo +1.100.0 test --offline --locked \
    --manifest-path runtime/Cargo.toml --no-default-features --features zkir-321 \
    --target aarch64-apple-darwin --test witness_execution_public \
    "$selector" -- --ignored --exact --nocapture > "$scratch/rust.log" 2>&1; then
  tail -25 "$scratch/rust.log" | cut -c1-250 >&2
  exit 1
fi
grep -Fx "test $selector ... ok" "$scratch/rust.log"
grep -E '^\{.*"publicStatementFields":22[,}]' "$scratch/rust.log"

# Enable the transaction API only for a manually failed snapshot request.
run_swift_cases transaction WitnessHandoffTests/testProvedWitnessRejectsStaleSnapshotAndCancelsBeforeFunding
echo "Offline Swift and Rust K7 comparison passed."
