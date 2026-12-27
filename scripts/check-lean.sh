#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

modules=$(find Noctium -name '*.lean' | sed 's/\.lean$//; s,/,.,g' | sort)
# shellcheck disable=SC2086 # One argument per module name.
lake build Noctium noctium $modules
sweep=(--all)
if [[ ${NOCTIUM_R4_ALONE:-} == 1 ]]; then sweep+=(--jobs 12); fi
python3 -B scripts/check-unrun-lean.py "${sweep[@]}"

lake build Noctium.Verification.UInt128ReadBound
mkdir -p .lake/build/lib/lean/tests build/experiments
lake env lean -o .lake/build/lib/lean/tests/UInt128BoundProbe.olean tests/UInt128BoundProbe.lean
artifact_dir="$(mktemp -d build/experiments/uint128-ledger-read.XXXXXX)"
trap 'rm -rf "$artifact_dir"' EXIT
.lake/build/bin/noctium compile tests/UInt128BoundProbe.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json --emit ledger \
  --output "$artifact_dir/strict"
.lake/build/bin/noctium compile tests/UInt128BoundProbe.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json --emit ledger \
  --ledger-read-bound UInt128BoundProbe.readSupply --output "$artifact_dir/optimized"
NOCTIUM_UINT128_READ_BOUND_ARTIFACT_DIR="$artifact_dir" \
  lake env lean tests/UInt128LedgerReadBoundArtifacts.lean

lake exe noctium check examples/PrivateClaim.lean
scratch="$(mktemp -d)"
trap 'rm -rf "$scratch" "$artifact_dir"' EXIT
lake exe noctium compile examples/PrivateClaim.lean --output "$scratch/claim"
bash scripts/proofs/check-private-claim.sh
bash tests/component-disclosure-cli.sh
