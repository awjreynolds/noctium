#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
source scripts/noctium-dev-env.sh
unset LEAN_PATH LEAN_SRC_PATH
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/either-key.XXXXXXXX")
trap 'rm -rf -- "${scratch:?}"' EXIT
profile=profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json

lake build Noctium.Cli Noctium.Compiler Noctium.Frontend Noctium.Verification.HelperShipped >&2
emit() {
  lake env lean --run NoctiumMain.lean compile "$1" --target "$profile" \
    --emit ledger --emit witness --output "$scratch/$2" >&2
}
emit examples/openzeppelin/ConfidentialToken.lean token &
emit examples/EitherKey/Contract.lean Contract &
emit tests/EitherKey/Leak.lean Leak &
emit tests/EitherKey/Control.lean Control &
for job in $(jobs -p); do wait "$job"; done

export NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR="$scratch/token"
export NOCTIUM_PROOF_JOBS=${NOCTIUM_PROOF_JOBS-3}
# shellcheck source=scripts/proofs/mint-source-closure.sh
source scripts/proofs/mint-source-closure.sh --proof-only proofs.EitherKeyRules \
  proofs.EitherKeyProof >&2
python3 -B scripts/proofs/write-either-key-bytes.py "$scratch/Contract/EitherKey.stop.zkir" --check
mkdir -p "$scratch/oleans/tests/EitherKey"
for module in Leak Control Attempt Literals; do
  isolated_lean -D warningAsError=true -o "$scratch/oleans/tests/EitherKey/$module.olean" \
    "tests/EitherKey/$module.lean" >&2
done
isolated_lean -D warningAsError=true tests/EitherKeyRules.lean
isolated_lean -D warningAsError=true tests/EitherKey/SourceRule.lean
EITHER_KEY_FIELDS="$scratch/fields.json" isolated_lean -D warningAsError=true \
  tests/EitherKey/Fields.lean
EITHER_KEY_BOTH="$scratch/both.zkir" isolated_lean -D warningAsError=true \
  tests/EitherKey/Refusals.lean
unset LEAN_PATH
cargo build --locked --manifest-path runtime/Cargo.toml --example public_fields >&2
python3 -B scripts/proofs/check-either-key.py "$scratch" "$scratch/fields.json" \
  "$CARGO_TARGET_DIR/debug/examples/public_fields"
python3 -B scripts/proofs/check-either-key-disjunction.py "$scratch" "$scratch/both.zkir" \
  "$scratch/fields.json" "$CARGO_TARGET_DIR/debug/examples/public_fields"
