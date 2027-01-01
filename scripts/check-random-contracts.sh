#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
cargo +1.100.0 build --locked --manifest-path runtime/Cargo.toml --bin noctium-replay
python3 -B -m unittest tests/test_random_contracts.py tests/test_random_faults.py
mkdir -p build/experiments
plans="$(mktemp -d build/experiments/host-limits.XXXXXX)"
trap 'rm -rf "$plans"' EXIT
lake env lean --run tests/HostLimits.lean "$plans"
NOCTIUM_HOST_LIMITS_DIR="$PWD/$plans" cargo +1.100.0 test --locked \
  --manifest-path runtime/Cargo.toml --test host_limits \
  a_plan_just_below_each_compiler_limit_finishes -- --exact --ignored
python3 -B scripts/random-contracts.py
