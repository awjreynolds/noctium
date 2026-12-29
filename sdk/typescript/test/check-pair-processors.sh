#!/usr/bin/env bash
# Check a prepared SDK against the same pair claims in both hosts.
set -euo pipefail
umask 077
cd "$(dirname "$0")/../../.."
source scripts/noctium-dev-env.sh
work=$(cd "${1:?pass the prepared SDK directory}" && pwd -P)
bundles=$(cd "${2:?pass the pair deployment bundle directory}" && pwd -P)
archives=("$work"/*.tgz)
[[ ${#archives[@]} == 1 && -f "${archives[0]}" ]]
archive_digest() {
  PYTHONPATH=sdk/typescript/test python3 -B - "$work" "${archives[0]}" <<'PYTHON'
import hashlib
from pathlib import Path
import sys
import runpy
from installed.archive import verify_archive

work, archive = map(Path, sys.argv[1:])
verify_archive(work, archive)
pins = runpy.run_path("scripts/proofs/check-sdk-pair-registration.py")
pins["check_replay_receipt"](Path.cwd(), pins["artifact_snapshot"](work / "compiled"))
print(hashlib.sha256(archive.read_bytes()).hexdigest())
PYTHON
}
archive=$(archive_digest)
export NOCTIUM_PAIR_WITNESS_PROOF_SRS="$work/web/srs"
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/pair-processors.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
mkdir -p "$scratch/imports/contracts" "$scratch/imports/proofs"
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_PATH="$scratch/imports:$(lake env printenv LEAN_PATH)"
for module in contracts/WitnessSource proofs/SDKPairWitnessPolicy proofs/SDKPairWitnessVerification \
    proofs/SDKPairWitnessControl proofs/SDKPairArgumentsPolicy; do
  lean -DElab.async=false -DwarningAsError=true -o "$scratch/imports/$module.olean" "$module.lean"
done
export NOCTIUM_PAIR_MATRIX="$scratch/callbacks.tsv"
bash scripts/proofs/check-sdk-pair-matrix.sh "$work/compiled" "$NOCTIUM_PAIR_MATRIX"
node sdk/typescript/test/pair-processor-matrix.mjs "$work" "$bundles" | tee "$scratch/wasm.json"
python3 -B - "$scratch/wasm.json" <<'PYTHON'
import json
from pathlib import Path
import sys

expected = {name: {"rows": 128, "completed": 32, "failed": 96}
            for name in ("PairWitness", "PairCallArguments")}
if Path(sys.argv[1]).read_text() != json.dumps(expected, separators=(",", ":")) + "\n":
    raise SystemExit("incomplete pair WASM comparison")
PYTHON
after=$(archive_digest)
[[ "$after" == "$archive" ]]
printf 'Checked installed SDK %s\n' "$archive"
