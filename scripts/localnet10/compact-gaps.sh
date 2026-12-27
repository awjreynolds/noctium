#!/usr/bin/env bash
set -euo pipefail

run_contract() {
  local name=$1 test=$2 prefix=$3
  local directory=${4:?supply the directory holding bundles/ and pins.json}
  env "NOCTIUM_${prefix}_BUNDLES=$directory/bundles" \
      "NOCTIUM_${prefix}_MANIFESTS=$(cat "$directory/pins.json")" \
      "NOCTIUM_${prefix}_NODE=${NOCTIUM_NODE:?set the development node URL}" \
      "NOCTIUM_${prefix}_PARAMETER_CACHE=${MIDNIGHT_PP:?set the verified parameter cache}" \
      cargo test --locked --manifest-path runtime/Cargo.toml --features localnet --lib \
        "localnet::tests::${name}::${test}" -- --ignored --exact --nocapture
}

case "$1" in
  ConstructorLoops) run_contract aggregate_state constructor_loops_match_compact SETUP "$2" ;;
  NumberedMembers) run_contract aggregate_state numbered_members_match_compact NUMBERED "$2" ;;
  ConstructorMerkle) run_contract aggregate_state constructor_merkle_matches_compact_bytes TREES "$2" ;;
  AggregateState) run_contract aggregate_state aggregate_state_matches_compact_bytes AGGREGATE "$2" ;;
  LedgerLocals) run_contract aggregate_state ledger_locals_keep_the_first_read LOCALS "$2" ;;
  LedgerLoops) run_contract aggregate_state ledger_loops_preserve_read_order LOOPS "$2" ;;
  ImplicitDefaults) run_contract aggregate_state implicit_defaults_match_compact DEFAULTS "$2" ;;
  CounterRaise) run_contract live_contract raise_after_an_intervening_call RAISE "$2" ;;
  CounterLower) run_contract live_contract lower_after_an_intervening_call LOWER "$2" ;;
  *) exit 2 ;;
esac
