#!/usr/bin/env bash
set -euo pipefail
if (( $# > 1 )); then
  echo "usage: $0 [zkir-build-directory]" >&2
  exit 2
fi
tool=
if (( $# )); then tool="$(cd "$1" && pwd)"; fi
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
tool=${tool:-"$NOCTIUM_CHECKOUT/build/zkir"}
mkdir -p build/experiments
scratch="$(mktemp -d "$PWD/build/experiments/private-claim-comparison.XXXXXX")"
trap 'rm -rf -- "$scratch"' EXIT
unset LEAN_PATH LEAN_SRC_PATH PYTHONOPTIMIZE
export TMPDIR="$scratch" CARGO_NET_OFFLINE=true PYTHONDONTWRITEBYTECODE=1

python3 scripts/proofs/check-private-claim-audit.py --report > "$scratch/report.json"
lake build Noctium.Claim >&2
python3 - "$scratch" "$tool" <<'PY'
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys

root, tool = map(Path, sys.argv[1:])
gate = runpy.run_path("scripts/proofs/check-foundation-source-profile.py")
replay = runpy.run_path("scripts/proofs/check-private-claim-replay.py")
require = gate["ARTIFACT_CHECKER"]["require"]
sha = replay["sha"]
profile, profile_bytes, target = gate["profile_data"]()
name = "PrivateClaim.claim"
operation = next(item for item in profile["operations"] if item["operation"] == name)
report, report_bytes = gate["strict_object"](root / "report.json", "source_report")
pins = gate["ARTIFACT_PINS"][name]


def validate(directory):
    require({p.name for p in directory.iterdir()} == set(pins), "unexpected compiler outputs")
    return gate["validate_report"](operation, report, report_bytes, directory, target,
                                   profile, sha(profile_bytes))


cases = replay["check"](root)
work = root / "baseline"
baseline = work / "emitted"
native_trace = cases["cases"]["baseline"]["matchedTrace"]
evidence = validate(baseline)

# Use the same pinned native source and CLI reported by the target profile.
native = json.loads(replay["PROFILE"].read_bytes())["nativeSource"]
build = json.loads((tool / "build-manifest.json").read_bytes())
binary = tool / "bin/zkir"
require(build["repository"] == native["repository"] and build["revision"] == native["revision"]
        and build["requestedVersion"] == target["zkir"]
        and build["binarySha256"] == sha(binary.read_bytes()), "mismatched ZKIR build")
version = subprocess.check_output([binary, "--version"], text=True).strip()
require(version == build["version"] == native["reportedCliVersion"], "unexpected ZKIR version")


def measure(directory):
    path = directory / evidence["operationArtifacts"]["operation"]["circuitFile"]
    relation = path.read_bytes()
    rows = json.loads(relation)["instructions"]
    # mock-compile writes a .bzkir sidecar. Size only fresh, audited inputs.
    require(not path.with_suffix(".bzkir").exists(), "unexpected cached binary relation")
    result = subprocess.run([binary, "mock-compile", path], check=True, text=True, capture_output=True)
    sizes = re.findall(r"\(k=(\d+), rows=(\d+)\)", result.stderr)
    require(len(sizes) == 1 and relation == path.read_bytes() and sha(relation) == pins[path.name],
            "unexpected size or relation change")
    k, count = map(int, sizes[0])
    return {"instructions": len(rows), "bytes": len(relation), "k": k, "rows": count,
            "lessThan": sum(row["op"] == "less_than" for row in rows),
            "assertions": sum(row["op"] == "assert" for row in rows)}


sizes = measure(baseline)
print(json.dumps({
    "operation": name,
    "default": {**sizes, "sha256": pins, "matchedTrace": native_trace},
    "audit": {key: evidence[key] for key in ("sourceFiles", "sourceReportSha256", "modelSha256",
                                             "proofExportSha256", "compiledContractVerified")},
    "sourceStatus": report["status"], "profileSha256": target["sha256"],
    "fixtureSha256": cases["fixtureSha256"], "scope": cases["scope"],
    "baselineControls": {key: result["firstPolicyDifference"] for key, result in cases["cases"].items()
                         if key != "baseline"},
    "tool": {"revision": native["revision"], "version": version, "sha256": build["binarySha256"]},
    "method": "zkir mock-compile", "proofsGenerated": False, "finalized": cases["finalized"],
}, sort_keys=True, indent=2))
PY
