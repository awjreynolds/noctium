#!/usr/bin/env bash
# Standalone, or reuse check.sh's private Native import and production emission.
set -euo pipefail
cd "$(dirname "$0")/../.."
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/module-positive.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
imports="$scratch/imports/tests/modules"
mkdir -p "$imports"
target=profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json
case "$#" in
  0)
    actual="$scratch/generated"
    lake build Noctium.Verification noctium
    lake env .lake/build/bin/noctium compile tests/modules/Native.lean \
      --target "$target" --emit ledger --output "$actual"
    lake env lean -D Elab.async=false -o "$imports/Native.olean" tests/modules/Native.lean
    ;;
  2)
    cp "$1/tests/modules/Native.olean" "$imports/Native.olean"
    actual=$2
    ;;
  *)
    echo "usage: bash tests/modules/positive-coverage.sh [IMPORTS GENERATED_LEDGER]" >&2
    exit 2
    ;;
esac

LEAN_PATH="$scratch/imports:$(lake env printenv LEAN_PATH)"
export LEAN_PATH
# Check the unregistered export before introducing the independent model and proofs.
for name in QuotedLedger ConcreteLedger UpdatePolicies ReaderPolicy QuotedCoverage; do
  lean -D Elab.async=false -D warningAsError=true -o "$imports/$name.olean" \
    "tests/modules/$name.lean" > "$scratch/$name.log" || { cat "$scratch/$name.log" >&2; exit 1; }
done

# Same contract and circuit names, separate compiler process. Fail even on
# drift in a single payload byte, path, or manifest field.
.lake/build/bin/noctium compile tests/modules/CompileConcreteLedger.lean \
  --target "$target" --emit ledger --output "$scratch/model"
diff -r "$actual" "$scratch/model"
python3 -B tests/modules/check-positive-coverage.py "$actual" \
  "$scratch/QuotedLedger.log" "$scratch/UpdatePolicies.log" "$scratch/ReaderPolicy.log" \
  "$scratch/QuotedCoverage.log"
