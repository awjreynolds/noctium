#!/usr/bin/env bash
# Replay both claims against one Lean input schedule and the registered artifacts.
set -euo pipefail
cd "$(dirname "$0")/../.."
export NOCTIUM_PAIR_ARTIFACT_DIR
NOCTIUM_PAIR_ARTIFACT_DIR=$(cd "${1:?expected WitnessSource output directory}" && pwd -P)
export NOCTIUM_PAIR_MATRIX="${2:?expected new matrix path}"
[[ "$NOCTIUM_PAIR_MATRIX" == /* && ! -e "$NOCTIUM_PAIR_MATRIX" && ! -L "$NOCTIUM_PAIR_MATRIX" ]]
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/pair-matrix.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
verify_inputs() {
  python3 -B - "$NOCTIUM_PAIR_ARTIFACT_DIR" "$NOCTIUM_PAIR_MATRIX" <<'PY'
from pathlib import Path
import runpy
import sys
registration = runpy.run_path("scripts/proofs/check-sdk-pair-registration.py")
registration["check_inputs"](Path.cwd())
registration["check_replay_receipt"](Path.cwd(), registration["artifact_snapshot"](Path(sys.argv[1])))
matrix = Path(sys.argv[2])
if matrix.is_symlink() or not matrix.is_file():
    raise ValueError("missing pair processor matrix")
registration["VERIFY"]["check"](matrix, "e7c0438c70716107430f2fc44a622d3db777d9df479a950d30039bf105fe7d18")
PY
}
lean -DElab.async=false -DwarningAsError=true --run scripts/proofs/SDKPairProcessorMatrix.lean > "$NOCTIUM_PAIR_MATRIX"
verify_inputs
cargo +1.100.0 test --offline --locked --manifest-path runtime/Cargo.toml \
  --no-default-features --features zkir-321 --test sdk_pair_matrix \
  -- --ignored --exact --test-threads=2 --nocapture --color never --format pretty pair_processor_matrix | tee "$scratch/native.log"
grep -Fxq 'test pair_processor_matrix ... ok' "$scratch/native.log"
verify_inputs
if [[ -n "${NOCTIUM_PAIR_WITNESS_PROOF_SRS:-}" ]]; then
  for contract in PairWitness PairCallArguments; do
    grep -Fxq "$contract K7 verified 32 rejected 96" "$scratch/native.log"
  done
fi
