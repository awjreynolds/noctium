#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
unset LEAN_PATH LEAN_SRC_PATH
scratch=$1
profile=profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json
lake build noctium Noctium.Verification.HelperShipped
for source in examples/EitherKey/Contract.lean examples/openzeppelin/ConfidentialToken.lean; do
  dest=compiled
  if [[ $source == *ConfidentialToken* ]]; then dest=token; fi
  lake env lean --run NoctiumMain.lean compile "$source" --target "$profile" \
    --emit ledger --emit witness --output "$scratch/$dest"
done
export NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR="$scratch/token"
export NOCTIUM_PROOF_JOBS=2
source scripts/proofs/mint-source-closure.sh --proof-only proofs.EitherKeyRules \
  proofs.EffectCallDecides examples.EitherKey.Contract
mkdir -p "$scratch/oleans/tests/EitherKey"
isolated_lean -D warningAsError=true -o "$scratch/oleans/tests/EitherKey/Attempt.olean" tests/EitherKey/Attempt.lean
umask 077
head -c 64 /dev/urandom > "$scratch/codes"
isolated_lean -D warningAsError=true --run tests/EitherKey/Deployment.lean \
  "$scratch/compiled/EitherKey.stop.zkir" "$scratch/codes" "$scratch/lean.json"
