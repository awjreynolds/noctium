#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/shared-contracts.XXXXXXXX")
trap 'rm -rf -- "${scratch:?}"' EXIT
mkdir "$scratch/contracts"
modules=(Noctium.Verification.SourceEffects)
while IFS= read -r module; do modules+=("$module"); done \
  < <(sed -n 's/^import //p' contracts/*.lean | sort -u)
lake build "${modules[@]}"
export LEAN_PATH
LEAN_PATH="$scratch:$(lake env printenv LEAN_PATH)"
for source in contracts/*.lean; do
  lean -DwarningAsError=true -o "$scratch/${source%.lean}.olean" "$source"
done
lean proofs/IndependentCalleeAdvance.lean
lean proofs/OpaqueByteWitnessDisclosure.lean
lean -DwarningAsError=true tests/HelperLowering.lean
lean -DwarningAsError=true tests/HelperLoweringPure.lean
lean tests/EventAssertionRollback.lean
lean tests/GuardedScalarCellAdmission.lean
lean tests/scalars/GuardedScalarMapAdmission.lean
lean tests/GuardedWitness.lean
lean tests/IndependentComposition.lean
lean tests/Issue43MapMembership.lean
lean tests/NativeBlockTime.lean
lean tests/NativeContractAddress.lean
lean tests/NativeHelperBranches.lean
lean tests/NativeSet.lean
lean tests/WitnessSource.lean
lean tests/Verification.lean
