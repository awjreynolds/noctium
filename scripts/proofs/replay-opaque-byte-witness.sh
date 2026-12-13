#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/opaque-witness.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
mkdir -p "$scratch"/{tests,proofs}
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend Noctium.Verification.SourceEffects \
  Noctium.Verification.ArtifactBytes Noctium.Verification.NativeRelationJson
export LEAN_PATH="$scratch:$(lake env printenv LEAN_PATH)"
for module in tests/OpaqueByteWitnessCell proofs/OpaqueByteWitnessDisclosure proofs/OpaqueByteWitnessNative; do
  lean -D Elab.async=false -o "$scratch/$module.olean" "$module.lean"
done
compile=(lean --run NoctiumMain.lean compile tests/OpaqueByteWitnessCell.lean
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json)
"${compile[@]}" --output "$scratch/full"
"${compile[@]}" --emit ledger --emit witness --emit observations --output "$scratch/selected"
python3 -B scripts/proofs/check-opaque-byte-witness.py "$scratch/full" "$scratch/selected"
lean --run scripts/proofs/OpaqueByteWitnessReplay.lean "$scratch/full"
if [[ -n "${NOCTIUM_OPAQUE_BYTE_WITNESS_SRS_DIR:-}" ]]; then
  NOCTIUM_OPAQUE_BYTE_WITNESS_DIR="$scratch/full" \
    cargo +1.100.0 test --offline --locked --manifest-path runtime/Cargo.toml \
    --no-default-features --features zkir-321 --test opaque_byte_witness_cell -- --ignored
else
  echo "Native proof replay skipped. Set NOCTIUM_OPAQUE_BYTE_WITNESS_SRS_DIR to the K6 parameter directory."
fi
