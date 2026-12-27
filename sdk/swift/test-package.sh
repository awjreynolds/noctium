#!/usr/bin/env bash
set -euo pipefail
if (( $# > 1 )) || [[ ${1:-} == -* ]]; then
  echo "usage: $0 [BOOTED_IOS_SIMULATOR_ID]   (default: macOS)" >&2
  exit 2
fi
simulator=${1:-}
cd "$(dirname "$0")/../.."
expected=17
needs_compiler_output=(NestedEitherWitnessTests WitnessVisibilitySessionTests)
needs_proof_fixture_or_ledger=(WitnessSessionTests WitnessHandoffTests)
skipped=("${needs_compiler_output[@]}" "${needs_proof_fixture_or_ledger[@]}")
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/swift-tests.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
export CLANG_MODULE_CACHE_PATH="$scratch/clang" SWIFTPM_MODULECACHE_OVERRIDE="$scratch/modules"
export XDG_CACHE_HOME="$scratch/xdg"
export NOCTIUM_SWIFT_CHAIN_PARAMETERS="$PWD/runtime/tests/fixtures/ledger-parameters/development.params"
export TEST_RUNNER_NOCTIUM_SWIFT_CHAIN_PARAMETERS="$NOCTIUM_SWIFT_CHAIN_PARAMETERS"
if [[ -n $simulator ]]; then
  bash sdk/swift/package.sh "$scratch/package" aarch64-apple-ios-sim
  (cd "$scratch/package" && xcodebuild test -scheme Noctium -destination "id=$simulator" \
    -parallel-testing-enabled NO -derivedDataPath "$scratch/build" \
    "${skipped[@]/#/-skip-testing:NoctiumTests/}") 2>&1 | tee "$scratch/swift.log"
else
  bash sdk/swift/package.sh "$scratch/package" aarch64-apple-darwin
  swift test --disable-sandbox --package-path "$scratch/package" --scratch-path "$scratch/build" \
    --cache-path "$scratch/cache" --manifest-cache local "${skipped[@]/#/--skip=}" \
    2>&1 | tee "$scratch/swift.log"
fi
if ! grep -Eq "Executed $expected tests, with 0 failures" "$scratch/swift.log"; then
  echo "expected $expected Swift tests, 0 failures and 0 skipped tests" >&2
  exit 1
fi
