#!/usr/bin/env bash
# Use the same imports and artifacts as the independent reply proof replay.
set -euo pipefail
cd "$(dirname "$0")/../.."
export NOCTIUM_SCALAR_ARTIFACT_DIR
NOCTIUM_SCALAR_ARTIFACT_DIR=$(cd "${1:?expected WitnessSource output directory}" && pwd -P)
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/scalar-matrix.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
export NOCTIUM_SCALAR_MATRIX="${2:?expected new matrix path}"
[[ "$NOCTIUM_SCALAR_MATRIX" == /* && ! -e "$NOCTIUM_SCALAR_MATRIX" && ! -L "$NOCTIUM_SCALAR_MATRIX" ]]
verify_inputs() {
  python3 -B - "$NOCTIUM_SCALAR_ARTIFACT_DIR" "$NOCTIUM_SCALAR_MATRIX" <<'PY'
from pathlib import Path
import runpy
import sys
audit = runpy.run_path("scripts/proofs/check-sdk-scalar-independent-replies.py")
audit["check_inputs"](Path(sys.argv[1]))
audit["REGISTRATION"]["check_file"](
    Path(sys.argv[2]), "d26499c1c3597c4fc2af77dc6eaf347a94977083edf213abf5b4f831a980c9f5")
PY
}
lean -DElab.async=false -DwarningAsError=true --run scripts/proofs/SDKScalarProcessorMatrix.lean > "$NOCTIUM_SCALAR_MATRIX"
verify_inputs
cargo +1.100.0 test --offline --locked --manifest-path runtime/Cargo.toml \
  --no-default-features --features zkir-321 --test sdk_scalar_matrix \
  -- --ignored --exact --test-threads=2 --nocapture --color never --format pretty scalar_processor_matrix | tee "$scratch/native.log"
grep -Fxq 'test scalar_processor_matrix ... ok' "$scratch/native.log"
verify_inputs
if [[ -n "${NOCTIUM_PAIR_WITNESS_PROOF_SRS:-}" ]]; then
  grep -Fxq 'ScalarWitness K7 verified 16 rejected 496' "$scratch/native.log"
fi
