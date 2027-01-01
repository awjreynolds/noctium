#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
cargo +1.100.0 build --locked --manifest-path runtime/Cargo.toml --bin noctium-replay
python3 -B -m unittest tests/test_random_contracts.py tests/test_random_faults.py tests/test_replay_ledger.py
python3 -B scripts/random-contracts.py
