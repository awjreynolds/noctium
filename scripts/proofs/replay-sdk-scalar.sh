#!/usr/bin/env bash
# Rebuild the operation and replay four proof terms against a pinned policy.
set -euo pipefail
umask 077
cd "$(dirname "$0")/../.."
if [[ $# != 1 || -e "$1" || -L "$1" ]]; then
  echo "usage: $0 NEW_REPORT_DIRECTORY" >&2
  exit 2
fi
source scripts/noctium-dev-env.sh
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/sdk-scalar.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
unset LEAN_PATH LEAN_SRC_PATH
python3 -B scripts/proofs/check-sdk-scalar.py --snapshot "$scratch/sources.json"
python3 -B scripts/proofs/check-sdk-pair.py --snapshot "$scratch/pair-sources.json"
lake build noctium Noctium.Frontend Noctium.Witness.Semantics Noctium.Verification.ExportAudit Noctium.Verification.GenericStateExportAudit
.lake/build/bin/noctium compile tests/WitnessSource.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --emit witness --emit control --bindings typescript --output "$scratch/first"
bash scripts/proofs/check-sdk-inventory.sh "$scratch" "$scratch/first"
bash scripts/proofs/check-sdk-native.sh "$scratch" "$scratch/first"
bash scripts/proofs/check-sdk-pair-runtime.sh "$scratch/first"
(
  export LEAN_PATH="$scratch/imports:$(lake env printenv LEAN_PATH)"
  for module in SDKScalarPolicy SDKScalarSource SDKScalarVerification SDKScalarBridge SDKScalarOperation SDKScalarReconstruction SDKScalarObserver SDKScalarControl \
    SDKJournal SDKRecovery SDKFinality SDKScalarFinality SDKReceiptIdentity; do
    lean -D Elab.async=false -D warningAsError=true \
      -o "$scratch/imports/proofs/$module.olean" "proofs/$module.lean"
  done
  cmp "$scratch/first/TypedWitness.ScalarWitness.claim.witness.control.json" \
    runtime/tests/fixtures/witness/321/TypedWitness.ScalarWitness.claim.witness.control.json
  lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKScalarControl.lean "$scratch/first"
  lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKScalarFinality.lean "$scratch/first"
  lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKReceiptIdentity.lean
  lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKScalarReconstruction.lean "$scratch/first"
  policy=Noctium.SDKScalarVerification
  exporter=$(lake env which leanexport)
  "$exporter" proofs.SDKScalarPolicy -- Noctium.Verification.FunctionalObligation \
    Noctium.Verification.PrivacyObligation "$policy.policy" Noctium.Contract.name Noctium.Entrypoint.name \
    propext Classical.choice Quot.sound \
    > "$scratch/model.ndjson"
  "$exporter" proofs.SDKScalarVerification -- "$policy.functional" "$policy.privacy" \
    > "$scratch/proofs.ndjson"
  "$exporter" proofs.SDKScalarBridge -- "$policy.Soundness" "$policy.Completeness" \
    propext Classical.choice Quot.sound > "$scratch/native-model.ndjson"
  "$exporter" proofs.SDKScalarOperation -- "$policy.soundness" "$policy.completeness" \
    > "$scratch/native-proofs.ndjson"
  for module in SDKPairWitnessPolicy SDKPairWitnessVerification SDKPairWitnessControl \
    SDKPairWitnessRelation SDKPairWitnessImpact SDKPairWitnessBridge SDKPairWitnessOperation SDKPairWitnessReconstruction; do
    lean -D Elab.async=false -D warningAsError=true \
      -o "$scratch/imports/proofs/$module.olean" "proofs/$module.lean"
  done
  pair=Noctium.SDKPairWitnessVerification
  "$exporter" proofs.SDKPairWitnessPolicy -- Noctium.Verification.FunctionalObligation \
    Noctium.Verification.PrivacyObligation "$pair.policy" Noctium.Contract.name Noctium.Entrypoint.name \
    propext Classical.choice Quot.sound > "$scratch/pair-model.ndjson"
  "$exporter" proofs.SDKPairWitnessVerification -- "$pair.functional" "$pair.privacy" \
    > "$scratch/pair-proofs.ndjson"
  "$exporter" proofs.SDKPairWitnessBridge -- "$pair.Soundness" "$pair.Completeness" \
    propext Classical.choice Quot.sound > "$scratch/pair-native-model.ndjson"
  "$exporter" proofs.SDKPairWitnessOperation -- "$pair.soundness" "$pair.completeness" \
    > "$scratch/pair-native-proofs.ndjson"
  lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKPairWitnessVerification.lean "$scratch/first"
  lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKPairWitnessOperation.lean "$scratch/first"
  lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKPairWitnessReconstruction.lean "$scratch/first"
  lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKPairWitnessControl.lean "$scratch/first"
)
python3 -B scripts/proofs/check-sdk-scalar.py "$scratch" "$1"
python3 -B sdk/typescript/test/check-scalar-profile.py "$1"
python3 -B sdk/typescript/test/check-scalar-profile-mutations.py "$1/proof-profile.json"
cp "$scratch/sdk-registry.json" "$1/sdk-registry.json"
python3 -B scripts/proofs/check-sdk-pair.py "$scratch" "$1/pair-witness"
python3 -B tests/check-sdk-operation-coverage.py "$1"
