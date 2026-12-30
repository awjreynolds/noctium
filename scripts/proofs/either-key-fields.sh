#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
unset LEAN_PATH LEAN_SRC_PATH
scratch=$1
subject=${2:-stop}
profile=profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json

expectations() {
  contract=$1
  deployment=$2
  operation=$3
  codes=$4
  shift 4
  lake build noctium Noctium.Verification.HelperShipped
  for source in "examples/$contract/Contract.lean" examples/openzeppelin/ConfidentialToken.lean; do
    dest=compiled
    if [[ $source == *ConfidentialToken* ]]; then dest=token; fi
    lake env lean --run NoctiumMain.lean compile "$source" --target "$profile" \
      --emit ledger --emit witness --output "$scratch/$dest"
  done
  export NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR="$scratch/token"
  export NOCTIUM_PROOF_JOBS=2
  source scripts/proofs/mint-source-closure.sh --proof-only "$@" \
    proofs.EffectCallDecides "examples.$contract.Contract"
  mkdir -p "$scratch/oleans/tests/EitherKey"
  isolated_lean -D warningAsError=true -o "$scratch/oleans/tests/EitherKey/Attempt.olean" tests/EitherKey/Attempt.lean
  umask 077
  head -c $((32 * codes)) /dev/urandom > "$scratch/codes"
  isolated_lean -D warningAsError=true --run "tests/$deployment/Deployment.lean" \
    "$scratch/compiled/$operation.zkir" "$scratch/codes" "$scratch/lean.json"
}

if [[ $subject == stop ]]; then
  expectations EitherKey EitherKey EitherKey.stop 2 proofs.EitherKeyRules
elif [[ $subject == release ]]; then
  expectations TwoPersonBlind TwoPerson TwoCodeRelease.approve 3 proofs.TwoPersonRules proofs.CircuitBytes
else
  echo "expected stop or release" >&2
  exit 2
fi
