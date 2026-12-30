#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
unset LEAN_PATH LEAN_SRC_PATH
scratch=$1
case ${2:-stop} in
  stop) contract=EitherKey deployment=EitherKey operation=EitherKey.stop codes=2 rules=(proofs.EitherKeyRules) ;;
  release) contract=TwoPersonBlind deployment=TwoPerson operation=TwoCodeRelease.approve codes=3 rules=(proofs.TwoPersonRules proofs.CircuitBytes) ;;
  *) echo "expected stop or release" >&2 && exit 2 ;;
esac
profile=profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json
lake build noctium Noctium.Verification.HelperShipped
for source in "examples/$contract/Contract.lean" examples/openzeppelin/ConfidentialToken.lean; do
  dest=compiled
  if [[ $source == *ConfidentialToken* ]]; then dest=token; fi
  lake env lean --run NoctiumMain.lean compile "$source" --target "$profile" \
    --emit ledger --emit witness --output "$scratch/$dest"
done
export NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR="$scratch/token"
export NOCTIUM_PROOF_JOBS=2
source scripts/proofs/mint-source-closure.sh --proof-only "${rules[@]}" \
  proofs.EffectCallDecides "examples.$contract.Contract"
mkdir -p "$scratch/oleans/tests/EitherKey"
isolated_lean -D warningAsError=true -o "$scratch/oleans/tests/EitherKey/Attempt.olean" tests/EitherKey/Attempt.lean
umask 077
head -c $((32 * codes)) /dev/urandom > "$scratch/codes"
isolated_lean -D warningAsError=true --run "tests/$deployment/Deployment.lean" \
  "$scratch/compiled/$operation.zkir" "$scratch/codes" "$scratch/lean.json"
