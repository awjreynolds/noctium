#!/usr/bin/env bash
set -euo pipefail

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$repo_root"
export PYTHONDONTWRITEBYTECODE=1

if [[ $# -gt 1 || ( ${1-source-v1} != source-v1 && ${1-source-v1} != strict-v1 ) ]]; then
  echo "usage: $0 [source-v1|strict-v1]" >&2
  exit 1
fi
readonly review_policy=${1-source-v1}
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
  Noctium.Verification.SourceEffects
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
      python3 scripts/proofs/check-private-claim-audit.py --report --check-negatives > "$report"
      ;;
    bounded-scalars-source-audit-v1)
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
  profile_args+=(--report "$operation=$report" --artifacts "$operation=$artifacts")
done < <(printf '%s\n' "$profile_data" | sed -n '3,$p')

python3 scripts/proofs/check-foundation-source-profile.py "${profile_args[@]}" \
  --policy "$review_policy" --json-output "$scratch/$profile_name.json" \
  --format text | tee "$scratch/$profile_name.txt"
