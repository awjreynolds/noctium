#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
unset LEAN_PATH LEAN_SRC_PATH
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/opaque-witness.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
mkdir -p "$scratch"/{tests,proofs}
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend Noctium.Verification.SourceEffects \
  Noctium.Verification.ArtifactBytes Noctium.Verification.NativeRelationJson \
  Noctium.Verification.NativeState
export LEAN_PATH="$scratch:$(lake env printenv LEAN_PATH)"
for module in tests/OpaqueByteWitnessCell proofs/OpaqueByteWitnessDisclosure \
  proofs/OpaqueByteWitnessNative proofs/OpaqueByteCellPreservation \
  proofs/OpaqueByteCellRoundtrip; do
  lean -D Elab.async=false -o "$scratch/$module.olean" "$module.lean"
done
cat > "$scratch/Axioms.lean" <<'EOF'
import Lean
import proofs.OpaqueByteCellRoundtrip

open Lean OpaqueByteCellPreservation

run_cmd do
  let roots := [
    ``OpaqueByteWitnessDisclosure.authorized, ``OpaqueByteWitnessDisclosure.two_run,
    ``OpaqueByteWitnessDisclosure.empty, ``OpaqueByteWitnessDisclosure.trailing_zero,
    ``OpaqueByteWitnessDisclosure.unauthorized_rejected, ``OpaqueByteWitnessDisclosure.wrong_kind,
    ``OpaqueByteWitnessDisclosure.malformed_rejected, ``OpaqueByteWitnessDisclosure.altered_binding,
    ``OpaqueByteWitnessNative.checked_roundtrip, ``OpaqueByteWitnessNative.standalone,
    ``OpaqueByteWitnessNative.altered_public_rejected, ``OpaqueByteWitnessNative.raw_substitution_rejected,
    ``write_preserves, ``read_preserves, ``OpaqueByteCellRoundtrip.write_read_roundtrip,
    ``fixture_empty_binding, ``fixture_empty_encoding,
    ``fixture_trailing_zero_write_read, ``fixture_trailing_zero_readback,
    ``fixture_source_entrypoints]
  for root in roots do
    let axioms ← Lean.collectAxioms root
    logInfo m!"{root} axioms: {axioms}"
    for name in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains name do
        throwError "unapproved axiom {name} in {root}"
EOF
lean "$scratch/Axioms.lean"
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
