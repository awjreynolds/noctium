#!/usr/bin/env bash
set -euo pipefail

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$repo_root"
export PYTHONDONTWRITEBYTECODE=1

if [[ ( ${1-source-v1} != source-v1 && ${1-source-v1} != strict-v1 ) ||
      ( $# -gt 1 && ( $# -ne 3 || $2 != --bounded-completeness-output || -z $3 ) ) ]]; then
  echo "usage: $0 [source-v1|strict-v1] [--bounded-completeness-output FILE]" >&2
  exit 1
fi
readonly review_policy=${1-source-v1}
readonly completeness_output=${3-}
profile=profiles/foundation-source-v1.json
python3 scripts/proofs/check-foundation-source-profile.py --validate-profile
profile_data="$(python3 - "$profile" <<'PY'
import json
import sys
from pathlib import Path
p = Path(sys.argv[1])
data = json.loads(p.read_text(encoding="utf-8"))
print(data["name"])
print(data["targetProfile"]["path"])
for operation in data["operations"]:
    replay = operation.get("replay", {})
    print("\t".join((
        operation["operation"], operation["reportKind"], operation["sourceFile"],
        replay.get("proofModuleSource", ""), replay.get("proofModule", ""),
        replay.get("policy", ""), replay.get("functionalObligation", ""),
        replay.get("privacyObligation", ""),
        " ".join(replay.get("allowedAxioms", [])),
    )))
PY
)"
profile_name="$(printf '%s\n' "$profile_data" | sed -n '1p')"
target="$(printf '%s\n' "$profile_data" | sed -n '2p')"
mkdir -p build/experiments
scratch="$(mktemp -d "$repo_root/build/experiments/${profile_name}.XXXXXX")"
cleanup() {
  rm -rf "$scratch"
}
trap cleanup EXIT HUP INT TERM

imports="$scratch/imports"
mkdir -p "$imports"
lake build Noctium Noctium.Cli Noctium.Compiler Noctium.Frontend \
  Noctium.Verification.ExportAudit Noctium.Verification.ScalarNormalization \
  Noctium.Verification.SourceEffects Noctium.Verification.GenericStateExportAudit \
  Noctium.Verification.BoundedScalarsImpact Noctium.Verification.BoundedScalarsRelation \
  Noctium.Verification.ImpactDecimal Noctium.Verification.ArtifactCertificate
lake_import_path="$(lake env printenv LEAN_PATH)"
audit_tool=(lake env env "LEAN_PATH=$imports:$lake_import_path")
profile_args=()
while IFS=$'\t' read -r operation report_kind source_file proof_source proof_module policy functional_obligation privacy_obligation allowed_axioms; do
  [[ -n "$operation" ]] || continue
  operation_slug="${operation//./-}"
  report="$scratch/$operation_slug-report.json"
  artifacts="$scratch/$operation_slug-artifacts"
  case "$report_kind" in
    private-claim-source-audit-v1)
      python3 scripts/proofs/check-private-claim-audit.py --report --check-negatives \
        --proof-profile-output-dir "$scratch/private" > "$report"
      ;;
    bounded-scalars-source-audit-v1)
      bounded_report="$report"
      bounded_artifacts="$artifacts"
      operation_olean="$imports/${source_file%.lean}.olean"
      proof_olean="$imports/${proof_source%.lean}.olean"
      mkdir -p "$(dirname "$operation_olean")" "$(dirname "$proof_olean")"
      "${audit_tool[@]}" lean -D Elab.async=false -o "$operation_olean" "$source_file"
      "${audit_tool[@]}" lean -D Elab.async=false -o "$proof_olean" "$proof_source"
      read -r -a axioms <<< "$allowed_axioms"
      "${audit_tool[@]}" leanexport "$proof_module" -- \
        "$functional_obligation" "$privacy_obligation" "$policy" \
        "${axioms[@]}" > "$scratch/$operation_slug-model.ndjson"
      python3 scripts/proofs/check-bounded-scalars-audit.py \
        --trusted-model-export "$scratch/$operation_slug-model.ndjson" > "$report"
      ;;
    *)
      printf 'Unsupported source replay adapter for %s: %s\n' "$operation" "$report_kind" >&2
      exit 2
      ;;
  esac
  lake env lean --run NoctiumMain.lean compile "$source_file" \
    --target "$target" --emit ledger --output "$artifacts"
  python3 -B scripts/proofs/check-foundation-elaboration.py "$operation" > "$scratch/$operation_slug-elaboration.json"
  if [[ "$operation" == BoundedScalars.apply ]]; then
    python3 -B scripts/run_identity.py --repeated "$scratch/$operation_slug-elaboration.json" docs/development/bounded-scalars-elaboration.json
    python3 -B scripts/proofs/check-bounded-observed-history.py --artifacts "$artifacts"
  else
    python3 -B scripts/run_identity.py --repeated "$scratch/$operation_slug-elaboration.json" docs/development/private-claim-elaboration.json
  fi
  profile_args+=(--report "$operation=$report" --artifacts "$operation=$artifacts")
done < <(printf '%s\n' "$profile_data" | sed -n '3,$p')

# Both policies must render the same fresh evidence. Keep the strict result
# through offline verification, including when strict review blocks release.
ledger_pin=$(python3 -B -c 'import runpy; print(runpy.run_path("tests/check-private-claim-current.py")["LEDGER_PIN"])')
check=(python3 scripts/proofs/check-foundation-source-profile.py "${profile_args[@]}" --format text
  --private-claim-ledger-record docs/development/private-claim-ledger-review-2026-12-18.json
  --private-claim-ledger-sha256 "$ledger_pin")
if [[ -n "$completeness_output" ]]; then
  "${check[@]}" --policy source-v1 --json-output "$scratch/source.json" \
    --bounded-completeness-output "$scratch/source-completeness.json" | tee "$scratch/source.txt"
  strict_status=0
  "${check[@]}" --policy strict-v1 --json-output "$scratch/strict.json" \
    --bounded-completeness-output "$scratch/strict-completeness.json" \
    > "$scratch/strict.txt" 2> "$scratch/strict.stderr" || strict_status=$?
else
  "${check[@]}" --policy source-v1 --json-output "$scratch/source.json" | tee "$scratch/source.txt"
  strict_status=0
  "${check[@]}" --policy strict-v1 --json-output "$scratch/strict.json" \
    > "$scratch/strict.txt" 2> "$scratch/strict.stderr" || strict_status=$?
fi
if [[ $review_policy == strict-v1 || $strict_status != 1 ]]; then
  cat "$scratch/strict.stderr" >&2
fi
if (( strict_status > 1 )); then
  exit "$strict_status"
fi
cmp "$scratch/source.json" "$scratch/strict.json"
cmp "$scratch/source.txt" "$scratch/strict.txt"
python3 -B scripts/proofs/check-foundation-opcode-matrix.py --foundation "$scratch/source.json" \
  --private-claim-artifacts "$scratch/PrivateClaim-claim-artifacts" \
  --bounded-scalars-artifacts "$scratch/BoundedScalars-apply-artifacts" > "$scratch/opcodes.json"

# Reuse the checked source report and freshly emitted artifacts. The shared
# BoundedScalars report also requires a separate pinned Lean operation replay.
python3 - "$scratch" "$bounded_report" "$bounded_artifacts" "$target" <<'PY'
import json
from pathlib import Path
import runpy
import subprocess
import sys

scratch, source_path, artifacts, target = map(Path, sys.argv[1:])
report = runpy.run_path("scripts/proofs/report-bounded-scalars.py")
identity = report["bind"](artifacts, target)
checker = [sys.executable, "scripts/proofs/check-bounded-scalars-operation.py"]
model = scratch / "operation-model"
audit = scratch / "operation-audit"
subprocess.run([*checker, "--export-model-only", "--output-dir", model],
               check=True, stdout=subprocess.DEVNULL)
subprocess.run([*checker, "--trusted-model-export", model / "baseline-model.ndjson",
                "--trusted-model-sha256", report["OPERATION_PIN"], "--output-dir", audit],
               check=True, stdout=subprocess.DEVNULL)
source = json.loads(source_path.read_bytes())
operation = json.loads((audit / "summary.json").read_bytes())
report["assemble"](source, operation, identity)
profile = report["proof_profile"](source, operation, identity)
directory = scratch / "bounded"
directory.mkdir()
for extension, render in (("json", "render_json"), ("md", "render_markdown")):
    (directory / f"proof-profile.{extension}").write_text(report["PROFILE_V1"][render](profile))
PY

if [[ -n "$completeness_output" ]]; then
  cmp "$scratch/source-completeness.json" "$scratch/strict-completeness.json"
  if [[ -n "${NOCTIUM_FOUNDATION_WORK:-}" ]]; then
    [[ "${NOCTIUM_RECORD_STEP:-}" == R6-a && "$completeness_output" == "$NOCTIUM_FOUNDATION_WORK/completeness" ]]
    python3 -B scripts/review_foundation_profiles.py "$NOCTIUM_FOUNDATION_WORK" "$scratch"
  fi
  python3 tests/check-retained-proof-profiles.py --private "$scratch/private" \
    --bounded "$scratch/bounded" --fresh-strict-stderr "$scratch/strict.stderr" \
    --bounded-completeness-record "$scratch/strict-completeness.json"
  # Preserve the candidate for separate provenance review. Its digest receives
  # no approval from this replay.
  python3 - "$scratch/strict-completeness.json" "$completeness_output" <<'PY_COPY'
import shutil
import sys

with open(sys.argv[1], "rb") as source, open(sys.argv[2], "xb") as output:
    shutil.copyfileobj(source, output)
PY_COPY
else
  python3 tests/check-retained-proof-profiles.py --private "$scratch/private" \
    --bounded "$scratch/bounded" --fresh-strict-stderr "$scratch/strict.stderr"
fi
if [[ $review_policy == strict-v1 ]]; then
  exit "$strict_status"
fi
