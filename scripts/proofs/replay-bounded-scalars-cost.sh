#!/usr/bin/env bash
# Offline replay. Supply the output directory from scripts/zkir/bootstrap-native.mjs.
# The local tool build and its manifest are trusted inputs, outside the Lean certificate.
set -euo pipefail
if [[ $# != 1 ]]; then
  echo "usage: $0 <zkir-build-directory>" >&2
  exit 2
fi
tool=$(cd "$1" && pwd)
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
source scripts/noctium-dev-env.sh
python3 -B scripts/cargo_target.py
: "${NOCTIUM_BOUNDED_SCALARS_PROOF_SRS:?Supply the official local K9 SRS file}"
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/bounded-scalars-cost.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
profile=profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json
profile_sha=3fbf0838a7af4a60eed2ec47f8148c789ab5d3ab76f281a688ac38abe54be871
source_file=examples/BoundedScalars.lean

# Compile proof dependencies and rebuild the example and operation proofs
# outside the library search path used by ordinary compiler invocations.
unset LEAN_PATH LEAN_SRC_PATH
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend Noctium.Verification \
  Noctium.Verification.RangeDedupAcceptedEntrypoint Noctium.Verification.SourceEffects \
  Noctium.Verification.BoundedScalarsRelation Noctium.Verification.BoundedScalarsImpact \
  Noctium.Verification.ArtifactCertificate Noctium.Verification.ImpactScheduleComparison >&2
export LEAN_PATH="$scratch/imports:$(lake env printenv LEAN_PATH)"
lean -D Elab.async=false -D warningAsError=true proofs/RangeDedupDecision.lean >&2
mkdir -p "$scratch/imports"/{examples,proofs}
for module in examples/BoundedScalars proofs/BoundedScalars{Verification,Identity,Operation}; do
  lean -D Elab.async=false -o "$scratch/imports/$module.olean" "$module.lean" >&2
done

emit() {
  local name=$1
  shift
  lean --run NoctiumMain.lean compile "$source_file" --target "$profile" --emit ledger \
    "$@" --output "$scratch/$name" >&2
  python3 scripts/proofs/check-source-operation-artifacts.py \
    --artifacts "$scratch/$name" --profile "$profile" --profile-sha256 "$profile_sha" \
    --contract BoundedScalars --entrypoint apply > "$scratch/$name.json"
}
emit baseline
emit optimized --dedup-range-checks
lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/BoundedScalarsCost.lean \
  "$scratch/baseline" "$scratch/optimized" >&2

native_test() {
  cargo +1.100.0 test --offline --locked --manifest-path runtime/Cargo.toml \
    --test "$1" \
    -- --ignored "${@:2}" --show-output --color never --format pretty
}
for name in baseline optimized; do
  NOCTIUM_BOUNDED_SCALARS_REPLAY_DIR="$scratch/$name" \
    native_test bounded_scalars_replay --skip bounded_scalars_history_matches_the_lean_model > "$scratch/$name.log"
  for case_name in bounded_scalar_255_plus_255_is_checked_and_wrong_public_sum_is_rejected \
      zero_sum_replay_then_positive_write_and_state_rejection_match_native_321; do
    grep -Fxq "test $case_name ... ok" "$scratch/$name.log"
  done
done
NOCTIUM_BOUNDED_SCALARS_PROOF_DIR="$scratch/baseline" \
NOCTIUM_BOUNDED_SCALARS_COMPARISON_DIR="$scratch/optimized" \
  native_test bounded_scalars_proof_binding --exact each_bounded_scalars_relation_rejects_the_proof_of_the_other \
  > "$scratch/proofs.log"
grep -Fxq 'test each_bounded_scalars_relation_rejects_the_proof_of_the_other ... ok' "$scratch/proofs.log"

grep -Fxq 'Both exchanged verifier keys rejected' "$scratch/proofs.log"

python3 - "$tool" "$scratch" "$profile" "$source_file" <<'PY'
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

tool, scratch, profile_file, source = map(Path, sys.argv[1:])
profile = json.loads(profile_file.read_bytes())
native = profile["nativeSource"]
manifest = json.loads((tool / "build-manifest.json").read_bytes())
binary = tool / "bin/zkir"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


if (manifest["repository"] != native["repository"] or manifest["revision"] != native["revision"]
        or manifest["requestedVersion"] != profile["zkir"]
        or manifest["binarySha256"] != digest(binary)):
    raise SystemExit("native ZKIR build does not match the profile or local manifest")
version = subprocess.check_output([binary, "--version"], text=True).strip()
if version != native["reportedCliVersion"] or version != manifest["version"]:
    raise SystemExit("unexpected native ZKIR CLI version")


proofs = [json.loads(line) for line in (scratch / "proofs.log").read_text().splitlines()
          if line.startswith("{")]
if len(proofs) != 2 or proofs[0]["statementSha256"] != proofs[1]["statementSha256"]:
    raise SystemExit("expected two proofs with the same public statement")


def measure(name, proof):
    files = json.loads((scratch / f"{name}.json").read_bytes())
    roles = {record["role"]: record for record in files["artifacts"]}
    zkir = scratch / name / roles["zkir"]["file"]
    if digest(zkir) != roles["zkir"]["sha256"] or zkir.with_suffix(".bzkir").exists():
        raise SystemExit("measurement needs the checked fresh JSON relation")
    instructions = json.loads(zkir.read_bytes())["instructions"]
    result = subprocess.run([binary, "mock-compile", zkir], check=True, capture_output=True, text=True)
    sizes = re.findall(r"\(k=(\d+), rows=(\d+)\)", result.stderr)
    if len(sizes) != 1 or digest(zkir) != roles["zkir"]["sha256"]:
        raise SystemExit("unexpected sizing output or changed relation")
    k, rows = map(int, sizes[0])
    if (proof["zkirSha256"] != roles["zkir"]["sha256"] or proof["rowPowerK"] != k
            or proof["impactSha256"] != roles["impact"]["sha256"]
            or proof["sourceSha256"] != digest(source) or proof["zkirRevision"] != native["revision"]
            or proof["profileSha256"] != digest(profile_file)):
        raise SystemExit("native proof and measured artifact identities differ")
    return {
        "verifierKeySha256": proof["verifierKeySha256"],
        "k": k, "rows": rows, "instructions": len(instructions),
        "lessThan": sum(row["op"] == "less_than" for row in instructions),
        "copies": sum(row["op"] == "copy" for row in instructions),
        "bytes": roles["zkir"]["bytes"], "sha256": roles["zkir"]["sha256"],
        "impact": roles["impact"], "manifest": files["manifest"],
    }


baseline = measure("baseline", proofs[0])
optimized = measure("optimized", proofs[1])
if baseline["impact"] != optimized["impact"] or optimized["copies"] <= baseline["copies"]:
    raise SystemExit("expected unchanged Impact bytes and comparison reuse")
print(json.dumps({
    "operation": "BoundedScalars.apply", "sourceSha256": digest(source),
    "profile": profile["name"], "profileSha256": digest(profile_file),
    "tool": {"revision": native["revision"], "version": version, "sha256": digest(binary)},
    "method": "zkir mock-compile (IR model.k and model.rows)",
    "statementSha256": proofs[0]["statementSha256"], "srsSha256": proofs[0]["srsSha256"],
    "ledgerRevision": proofs[0]["ledgerRevision"],
    "exchangedVerifierKeysRejected": True, "verifiedTotal": proofs[0]["verifiedTotal"],
    "alteredExpectedRejected": proofs[0]["alteredExpectedRejected"],
    "sizingExcludes": ["key generation", "proof generation", "verification", "timing", "peak memory"],
    "certificate": "Noctium.BoundedScalarsCost.check_sound",
    "baselineMode": "rangeAndAssertions", "optimizedMode": "includingComparisons",
    "baseline": baseline, "optimized": optimized,
    "optimizedMinusBaseline": {k: optimized[k] - baseline[k] for k in
                               ("k", "rows", "instructions", "bytes", "lessThan", "copies")},
}, indent=2))
PY
