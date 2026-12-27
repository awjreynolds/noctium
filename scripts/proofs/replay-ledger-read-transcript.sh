#!/usr/bin/env bash
# Local theorem and emitted-artifact checks. No node or proving keys required.
set -euo pipefail
umask 077
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
unset LEAN_PATH LEAN_SRC_PATH
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/read-transcript.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
lake build Noctium.Verification.UInt128ReadBound Noctium.Verification.LedgerByteReadBounds \
  Noctium.Cli Noctium.Compiler Noctium.Frontend Noctium:shared
mkdir -p "$scratch/oleans/proofs" "$scratch/oleans/tests"
export LEAN_PATH="$scratch/oleans:$(lake env printenv LEAN_PATH)"
for module in proofs/LedgerReadTranscript tests/UInt128BoundProbe tests/NestedRecordKeyByteValues; do
  lean -o "$scratch/oleans/$module.olean" "$module.lean"
done
lean tests/UInt128LedgerReadBound.lean
emit_probe() {
  local dest=$1
  shift
  lean --run NoctiumMain.lean compile tests/UInt128BoundProbe.lean \
    --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json --emit ledger \
    "$@" --output "$scratch/$dest"
}
emit_probe strict
emit_probe optimized --ledger-read-bound UInt128BoundProbe.readSupply
NOCTIUM_UINT128_READ_BOUND_ARTIFACT_DIR="$scratch" lean tests/UInt128LedgerReadBoundArtifacts.lean
emit_record() {
  local dest=$1
  shift
  lean --run NoctiumMain.lean compile tests/NestedRecordKeyByteValues.lean \
    --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json --emit ledger \
    "$@" --output "$scratch/$dest"
}
emit_record raw
emit_record checked --ledger-read-bound NestedRecordKeyByteValues.lookup
lean --run scripts/proofs/LedgerReadTranscript.lean "$scratch"
