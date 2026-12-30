#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 0 && $* != --record ]]; then
  echo "usage: $0 [--record]" >&2
  exit 2
fi
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
source scripts/noctium-dev-env.sh
unset LEAN_PATH LEAN_SRC_PATH
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/either-key-hostile.XXXXXXXX")
trap 'rm -rf -- "${scratch:?}"' EXIT
profile=profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json

lake build Noctium.Cli Noctium.Compiler Noctium.Frontend Noctium.Verification.HelperShipped >&2
emit() {
  lake env lean --run NoctiumMain.lean compile "$1" --target "$profile" \
    --emit ledger --emit witness --output "$scratch/$2" >&2
}
emit examples/openzeppelin/ConfidentialToken.lean token &
emit examples/EitherKey/Contract.lean EitherKey &
emit tests/EitherKey/Control.lean EitherKeyControl &
for job in $(jobs -p); do wait "$job"; done

cargo build --locked --manifest-path runtime/Cargo.toml --profile test --example hostile_wires >&2
for contract in EitherKey EitherKeyControl; do
  RAYON_NUM_THREADS=1 "$CARGO_TARGET_DIR/debug/examples/hostile_wires" \
    "$scratch/$contract" "$contract" >"$scratch/$contract.json"
done
python3 -B -c 'import json, sys; print(json.dumps([json.load(open(p)) for p in sys.argv[1:]]))' \
  "$scratch/EitherKey.json" "$scratch/EitherKeyControl.json" >"$scratch/report.json"

export NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR="$scratch/token"
export NOCTIUM_PROOF_JOBS=${NOCTIUM_PROOF_JOBS-3}
# shellcheck source=scripts/proofs/mint-source-closure.sh
source scripts/proofs/mint-source-closure.sh --proof-only proofs.EitherKeyRules \
  proofs.EffectCallDecides examples.EitherKey.Contract >&2
mkdir -p "$scratch/oleans/tests/EitherKey"
for module in Control Attempt; do
  isolated_lean -D warningAsError=true -o "$scratch/oleans/tests/EitherKey/$module.olean" \
    "tests/EitherKey/$module.lean" >&2
done
EITHER_KEY_HOSTILE="$scratch/report.json" isolated_lean -D warningAsError=true \
  tests/EitherKey/Hostile.lean
python3 -B scripts/proofs/check-either-key-hostile.py "$scratch/report.json" "$@"
