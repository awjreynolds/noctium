#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 1 ]]; then
  echo "usage: bash $0 EXISTING_SCALAR_EXPORT_DIRECTORY" >&2
  exit 2
fi
pinned=$(cd "$1" && pwd)
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
cd "$(git -C "$here" rev-parse --show-toplevel)"
mkdir -p build/experiments
work=$(mktemp -d "$PWD/build/experiments/sdk-scalar-vacuity.XXXXXX")
trap 'rm -rf -- "$work"' EXIT
unset LEAN_PATH LEAN_SRC_PATH
imports="$work:$pinned/imports:$(lake env printenv LEAN_PATH)"
lake env env "LEAN_PATH=$imports" lean -D Elab.async=false --root="$here" \
  -o "$work/SDKScalarPrivacyVacuity.olean" "$here/SDKScalarPrivacyVacuity.lean" >&2
root=Noctium.SDKScalarVerification
lake env env "LEAN_PATH=$imports" leanexport SDKScalarPrivacyVacuity -- \
  "$root.functional" "$root.Vacuity.privacy" "$root.Vacuity.successful_seed_pair_excluded" \
  >"$work/proofs.ndjson"
ln -s "$pinned/model.ndjson" "$work/model.ndjson"

TMPDIR="$work" python3 -B - "$pinned" "$work" <<'PY'
import json
from pathlib import Path
import runpy
import sys

checker = runpy.run_path("scripts/proofs/check-sdk-scalar.py")
pinned, work = map(Path, sys.argv[1:])
authentic = checker["audit"](pinned)
if (authentic["operation"], authentic["specification"]["releasePolicy"]) != (checker["OP"], "none"):
    raise ValueError("reviewed positive control changed")
functional, privacy = checker["ROLES"]
candidate = dict(privacy, proofDeclaration=f"{checker['PREFIX']}Vacuity.privacy")
try:
    checker["source_audit"](work, (functional, candidate), checker["POLICY"], checker["MODEL"], "")
except ValueError as rejected:
    expected = "SDK source kernel replay failed: wrong_obligation: privacy"
    if str(rejected) != expected:
        raise
else:
    raise AssertionError("accepted release-all privacy in place of the reviewed obligation")

print(json.dumps({"operation": checker["OP"], "expectedPolicy": checker["POLICY"],
                  "rejectedProof": candidate["proofDeclaration"], "reason": expected,
                  "reviewedModelSha256": checker["MODEL"], "reviewedSource": authentic["status"],
                  "candidateProofSha256": checker["file_digest"](work / "proofs.ndjson")}, sort_keys=True))
PY
