#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
unset LEAN_PATH LEAN_SRC_PATH
umask 077
case "${1:-}" in
  "") [[ $# == 0 ]] || exit 2 ;;
  --require-native)
    [[ $# == 1 ]] || exit 2
    : "${NOCTIUM_OPAQUE_BYTE_WITNESS_SRS_DIR:?Required for K6 proof qualification}" ;;
  --export-model) [[ $# == 2 ]] || exit 2 ;;
  *) echo "usage: $0 [--require-native | --export-model NEW_FILE]" >&2; exit 2 ;;
esac
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/opaque-witness.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
mkdir -p "$scratch"/{tests,proofs}
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend Noctium.Verification.SourceEffects \
  Noctium.Verification.ArtifactBytes Noctium.Verification.NativeRelationJson \
  Noctium.Verification.NativeState Noctium.Verification.GenericStateExportAudit
export LEAN_PATH="$scratch:$(lake env printenv LEAN_PATH)"
for module in tests/OpaqueByteWitnessCell proofs/OpaqueByteWitnessDisclosure \
  proofs/OpaqueByteWitnessNative proofs/OpaqueByteCellPreservation \
  proofs/OpaqueByteCellRoundtrip proofs/OpaqueByteWitnessPolicy; do
  lean -D Elab.async=false -o "$scratch/$module.olean" "$module.lean"
done
exporter="$(lake env which leanexport)"
"$exporter" proofs.OpaqueByteWitnessPolicy -- \
  OpaqueByteWitnessPolicy.authorized OpaqueByteWitnessPolicy.two_run \
  OpaqueByteWitnessPolicy.checked_roundtrip OpaqueByteWitnessPolicy.write_read_roundtrip \
  propext Classical.choice Quot.sound > "$scratch/model.ndjson"
if [[ ${1:-} == --export-model ]]; then
  python3 -B - "$scratch/model.ndjson" "$2" <<'PYTHON'
import hashlib, shutil, sys
with open(sys.argv[1], "rb") as source, open(sys.argv[2], "xb") as output:
    shutil.copyfileobj(source, output)
    source.seek(0)
    print(hashlib.file_digest(source, "sha256").hexdigest())
PYTHON
  exit 0
fi
"$exporter" proofs.OpaqueByteCellRoundtrip -- \
  OpaqueByteWitnessDisclosure.authorized OpaqueByteWitnessDisclosure.two_run \
  OpaqueByteWitnessNative.checked_roundtrip OpaqueByteCellRoundtrip.write_read_roundtrip \
  > "$scratch/proofs.ndjson"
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
lean --run scripts/proofs/OpaqueByteWitnessReplay.lean "$scratch/full"
python3 -B scripts/proofs/check-opaque-byte-kernel.py "$scratch"
if [[ -n "${NOCTIUM_OPAQUE_BYTE_WITNESS_SRS_DIR:-}" ]]; then
  test_name=opaque_bytes_provider_discloses_one_cell_and_rejects_noncanonical_replies
  NOCTIUM_OPAQUE_BYTE_WITNESS_DIR="$scratch/full" \
    cargo +1.100.0 test --offline --locked --manifest-path runtime/Cargo.toml \
    --no-default-features --features zkir-321 --test opaque_byte_witness_cell "$test_name" \
      -- --ignored --exact --color never | tee "$scratch/native.log"
  grep -Fxq "test $test_name ... ok" "$scratch/native.log"
else
  echo "Native proof replay skipped. Set NOCTIUM_OPAQUE_BYTE_WITNESS_SRS_DIR to the K6 parameter directory."
fi
