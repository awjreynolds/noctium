#!/usr/bin/env bash
# Compile four examples and two guarded test contracts with the default options
# and replay the theorems about the shipped relation on the emitted bytes. No proving tool or network is used.
set -euo pipefail
if [[ $# != 0 ]]; then
  echo "usage: $0" >&2
  exit 2
fi
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
source scripts/noctium-dev-env.sh
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/shipped-operations.XXXXXXXX")
cleanup() {
  if command -v trash >/dev/null; then
    trash "$scratch"
  else
    echo "scratch left at $scratch" >&2
  fi
}
trap cleanup EXIT
profile=profiles/midnight-ledger-9-zkir-3.2.1-target.json
profile_sha=02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093
echo "$profile_sha  $profile" | shasum -a 256 --check --quiet

unset LEAN_PATH LEAN_SRC_PATH
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend \
  Noctium.Verification.ShippedGuardedCertificate \
  Noctium.Verification.GenericStateMapAdmission >&2
LEAN_PATH="$scratch/imports:$(lake env printenv LEAN_PATH)"
export LEAN_PATH
mkdir -p "$scratch/imports"/{examples/openzeppelin,proofs,tests/scalars} "$scratch/artifacts"
for module in examples/BoundedScalars examples/PrivateStateCounter \
  examples/ScalarCellTranscript examples/openzeppelin/PublicSupply \
  tests/Issue43GuardedPartialWrites tests/scalars/GuardedScalarMapAdmission \
  proofs/ShippedOperations; do
  lean -D Elab.async=false -D warningAsError=true \
    -o "$scratch/imports/$module.olean" "$module.lean" >&2
done

# No rewrite option appears here, so the files are what a user gets.
emit() {
  local source_file=$1 output=$2
  shift 2
  lean --run NoctiumMain.lean compile "$source_file" --target "$profile" "$@" \
    --output "$scratch/$output" >&2
  find "$scratch/$output" -name '*.zkir' -exec cp {} "$scratch/artifacts/" \;
}
emit examples/BoundedScalars.lean bounded --emit ledger
emit examples/BoundedScalars.lean bounded-standalone --emit standalone
emit examples/PrivateStateCounter.lean counter --emit ledger --emit witness
emit examples/openzeppelin/PublicSupply.lean supply --emit ledger
emit examples/ScalarCellTranscript.lean transcript --emit ledger
emit tests/scalars/GuardedScalarMapAdmission.lean guarded-map --emit ledger
emit tests/Issue43GuardedPartialWrites.lean guarded-writes --emit ledger

SHIPPED_ARTIFACTS="$scratch/artifacts" lean -D Elab.async=false -D warningAsError=true \
  scripts/proofs/ShippedOperations.lean
(cd "$scratch/artifacts" && shasum -a 256 BoundedScalars.apply.zkir \
  NoctiumExamples.PrivateStateCounter.advance.zkir \
  OpenZeppelinPort.PublicSupply.addSupply.zkir ScalarCellTranscript.apply.zkir \
  GuardedScalarMapAdmission.guardedRoundTrip.zkir \
  Issue43GuardedPartialWrites.update.zkir boundedRelation.zkir)
