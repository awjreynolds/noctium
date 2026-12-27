#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
: "${COMPACTC:?}" "${COMPACT_RUNTIME:?}" "${NOCTIUM_EVENT_ROLLBACK_ARTIFACTS:?}"

node tests/compact/event-assertion-rollback.mjs "$COMPACTC" "$COMPACT_RUNTIME"
cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml --test standard_events \
  assertion_after_event_preserves_seed_for_retry -- --ignored --exact | tee /dev/stderr |
  grep -F '1 passed; 0 failed' >/dev/null
