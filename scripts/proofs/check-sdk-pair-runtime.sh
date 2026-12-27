#!/usr/bin/env bash
# Use the same WitnessSource and ConstructorPreflight outputs as the SDK inventory.
set -euo pipefail
if [[ $# -lt 1 || $# -gt 2 || ! -d "$1" || ( $# == 2 && ! -d "$2" ) ]]; then
  echo "usage: $0 WITNESS_SOURCE_OUTPUT_DIRECTORY [CONSTRUCTOR_PREFLIGHT_OUTPUT_DIRECTORY]" >&2
  exit 2
fi
export NOCTIUM_AGGREGATE_ARGUMENT_ARTIFACTS
NOCTIUM_AGGREGATE_ARGUMENT_ARTIFACTS=$(cd "$1" && pwd -P)

parameter_file() {
  if [[ ! -f "${!1:-}" || ! -r "${!1}" ]]; then
    echo "missing input: set $1 to the K9 parameter file bls_midnight_2p9" >&2
    return 2
  fi
  # Cargo runs each binary in the runtime crate's directory.
  if [[ "${!1}" == /* ]]; then
    printf '%s\n' "${!1}"
  else
    printf '%s\n' "$PWD/${!1}"
  fi
}

checker_tests=(
  emitted_callbacks_bind_the_checked_scalar_and_nominal_inputs
  emitted_pair_control_drives_the_optimized_claim
  emitted_scalar_claim_proves_and_verifies_the_bound_statement
  emitted_pair_claim_proves_and_verifies_the_bound_statement
)
control_tests=(
  aggregate_argument_binds_hosted_callee_and_typed_caller
  emitted_scalar_control_checks_independent_replies
  aggregate_argument_proves_the_assembled_callee_commitment
  aggregate_argument_proves_the_assembled_caller_and_callee_commitments
)
# check-sdk-inventory.sh emits ctor beside first, both with TypeScript bindings.
ctor=${2:-"${NOCTIUM_AGGREGATE_ARGUMENT_ARTIFACTS%/*}/ctor"}
if [[ ! -d "$ctor" ]]; then
  echo "SDK replay requires the ConstructorPreflight SDK output directory: $ctor" >&2
  exit 2
fi
export NOCTIUM_CONSTRUCTOR_PREFLIGHT_DIR
NOCTIUM_CONSTRUCTOR_PREFLIGHT_DIR=$(cd "$ctor" && pwd -P)
witness_srs=$(parameter_file NOCTIUM_PAIR_WITNESS_PROOF_SRS)
caller_srs=$(parameter_file NOCTIUM_PAIR_CALLER_PROOF_SRS)
export NOCTIUM_PAIR_WITNESS_PROOF_SRS="$witness_srs" NOCTIUM_PAIR_CALLER_PROOF_SRS="$caller_srs"
export NOCTIUM_PAIR_ARGUMENTS_PROOF_SRS="$witness_srs" NOCTIUM_CONSTRUCTOR_PROOF_SRS="$witness_srs"

cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh

run_pair_tests() {
  local target=$1 result name
  local -a selector=(--test "$target")
  if [[ "$target" == --lib ]]; then
    selector=(--lib)
  fi
  shift
  result=$(cargo +1.100.0 test --offline --locked --manifest-path runtime/Cargo.toml \
 "${selector[@]}" \
    -- --ignored --exact --color never --format pretty "$@") || {
    printf '%s\n' "$result" >&2
    exit 1
  }
  printf '%s\n' "$result"
  for name in "$@"; do
    grep -Fxq "test $name ... ok" <<<"$result"
  done
  grep -Fq "test result: ok. $# passed; 0 failed; 0 ignored; 0 measured;" <<<"$result"
}

run_pair_tests witness_checker "${checker_tests[@]}"
run_pair_tests witness_control "${control_tests[@]}"
run_pair_tests pair_callback_identity emitted_pair_control_rejects_crossed_request_ids
run_pair_tests constructor_preflight constructor_initial_bytes_cover_uint16
run_pair_tests --lib assembly::tests::constructor_deployment_bytes_match_both_targets
run_pair_tests sdk_scalar_key emitted_scalar_key_matches_both_retained_states
run_pair_tests constructor_preflight constructor_preflight_proves_inspect_from_initialized_state
