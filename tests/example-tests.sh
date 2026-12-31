#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
source tests/refused.sh

lake build noctium Noctium.Testing Noctium.Verification.EntryAcceptTactic Noctium.Verification.EntryTactic
cargo +1.100.0 build --locked --manifest-path runtime/Cargo.toml --bin noctium-replay
TIMEFORMAT='Package reuse took %3R seconds'
time {
  bash tests/package-reuse.sh
}

mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/example-tests.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
stop="$scratch/stop.log"
booking="$scratch/booking.log"

.lake/build/bin/noctium test examples/EitherKey | tee "$stop"
grep -Fq 'PASS compiled circuit replay (7 calls)' "$stop"
grep -Fq 'EitherKey.stop compiled replay: 5 accepted, 2 refused' "$stop"

refused "$booking" "$booking" .lake/build/bin/noctium test examples/DoubleBooking
cat "$booking"
grep -Fq 'PASS unit invalid ticket for either booking' "$booking"
grep -Fq 'shortened to 2 calls: bookAlice(confirm=true) -> bookBob(confirm=true)' "$booking"
grep -Fq 'PASS compiled circuit replay (2 calls)' "$booking"
grep -Fq '2 passed, 1 failed' "$booking"

python3 -B scripts/run-python-tests.py tests/test_replay_preparation.py tests/test_replay_identity.py \
  tests/test_replay_metadata.py tests/test_replay_points.py tests/test_replay_assertions.py &
first=$!
python3 -B scripts/run-python-tests.py tests/test_replay_arguments.py tests/test_replay_hash.py \
  tests/test_replay_review.py tests/test_replay_steps.py tests/test_replay_texts.py \
  tests/test_replay_wallet.py
wait "$first"
