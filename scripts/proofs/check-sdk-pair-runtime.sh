#!/usr/bin/env bash
# Pass the same fresh WitnessSource output used by the SDK inventory and Lean replay.
set -euo pipefail
if [[ $# != 1 || ! -d "$1" ]]; then
  echo "usage: $0 WITNESS_SOURCE_OUTPUT_DIRECTORY" >&2
  exit 2
fi
export NOCTIUM_AGGREGATE_ARGUMENT_ARTIFACTS
NOCTIUM_AGGREGATE_ARGUMENT_ARTIFACTS=$(cd "$1" && pwd -P)
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
tests=(
  emitted_callbacks_bind_the_checked_scalar_and_nominal_inputs
  emitted_pair_control_drives_the_optimized_claim
)
if [[ -n "${NOCTIUM_PAIR_WITNESS_PROOF_SRS:-}" ]]; then
  test -f "$NOCTIUM_PAIR_WITNESS_PROOF_SRS"
  tests+=(emitted_pair_claim_proves_and_verifies_the_bound_statement)
fi
result=$(cargo +1.100.0 test --offline --locked --manifest-path runtime/Cargo.toml \
  --no-default-features --features zkir-321 --test witness_checker \
  -- --ignored --exact --color never --format pretty "${tests[@]}") || {
  printf '%s\n' "$result" >&2
  exit 1
}
printf '%s\n' "$result"
for name in "${tests[@]}"; do
  grep -Fxq "test $name ... ok" <<<"$result"
done
grep -Fq "test result: ok. ${#tests[@]} passed; 0 failed;" <<<"$result"
