#!/usr/bin/env bash
# Compare the evaluator of the reuse theorems with the pinned ZKIR executor
# on generated programs. This is test evidence. It does not prove agreement.
set -euo pipefail
count=${1:-2000}
if [[ $# -gt 1 || ! $count =~ ^[1-9][0-9]*$ ]]; then
  echo "usage: $0 [PROGRAMS]" >&2
  exit 2
fi
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
source scripts/noctium-dev-env.sh
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/reuse-evaluator.XXXXXXXX")
trap 'rm -rf -- "${scratch:?}"' EXIT

lake build Noctium.Verification.ReuseEvaluator >&2
lake env lean -D warningAsError=true --run tests/ReuseEvaluator.lean "$count" >"$scratch/cases"
[[ $(wc -l <"$scratch/cases") -eq $count ]]
NOCTIUM_REUSE_EVALUATOR_CASES="$scratch/cases" cargo +1.100.0 test \
  --manifest-path runtime/Cargo.toml --locked \
  --test reuse_evaluator -- --ignored --nocapture | tee "$scratch/result"
grep -Fxq "test the_lean_evaluator_agrees_with_the_pinned_executor ... ok" "$scratch/result"
