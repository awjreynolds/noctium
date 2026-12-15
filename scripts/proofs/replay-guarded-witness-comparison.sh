#!/usr/bin/env bash
# Local #93 replay. The pinned compiler toolchain and native sizer are trusted.
set -euo pipefail
if (( $# > 1 )); then
  echo "usage: $0 [zkir-3.2.1-build-directory]" >&2
  exit 2
fi
tool=
if (( $# )); then tool="$(cd "$1" && pwd)"; fi
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
tool=${tool:-"$NOCTIUM_CHECKOUT/build/experiments/1608-zkir"}
mkdir -p build/experiments
scratch="$(mktemp -d "$PWD/build/experiments/guarded-comparison.XXXXXX")"
trap 'rm -rf -- "$scratch"' EXIT
source_file=tests/GuardedWitness.lean
profile=profiles/midnight-ledger-9-zkir-3.2.1-target.json
certificate=scripts/proofs/GuardedWitnessComparison.lean
unset LEAN_PATH LEAN_SRC_PATH
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend >&2
LEAN_PATH="$scratch/imports:$(lake env printenv LEAN_PATH)"
export LEAN_PATH
mkdir -p "$scratch/imports/tests"
module="$scratch/imports/tests/GuardedWitness.olean"
lean -D Elab.async=false -o "$module" "$source_file" >&2
lean --deps "$certificate" | grep -Fx "$module" >&2

emit() {
  local mode=$1
  shift
  lean --run NoctiumMain.lean compile "$source_file" --target "$profile" \
    --emit ledger --emit witness "$@" --output "$scratch/$mode" >&2
}
emit baseline
emit optimized --dedup-range-checks
lean -D Elab.async=false -D warningAsError=true --run "$certificate" "$scratch" >&2

case_name=guarded_witness_comparison_replays_both_modes
NOCTIUM_GUARDED_COMPARISON_DIR="$scratch" \
  cargo +1.100.0 test --locked --offline --manifest-path runtime/Cargo.toml \
    --no-default-features --features zkir-321 --test guarded_witness "$case_name" \
    -- --exact --ignored --color never --format pretty | tee "$scratch/native.log" >&2
grep -Fxq "test $case_name ... ok" "$scratch/native.log"

python3 -B - "$tool" "$scratch" "$profile" "$source_file" <<'PY'
from pathlib import Path
import json
import re
import runpy
import subprocess
import sys

tool, root, profile_path, source = map(Path, sys.argv[1:])
helpers = runpy.run_path("scripts/proofs/check-source-operation-artifacts.py")
require, sha256 = helpers["require"], helpers["sha256"]
profile_pin = "02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093"
source_pin = "595102efbe6e2f940c91d44786c1f8d3237b8a01ee1b914d6274757e5b4cb1ee"
require(sha256(source.read_bytes()) == source_pin, "changed GuardedWitness source")
require(sha256(profile_path.read_bytes()) == profile_pin, "changed target profile")
profile = json.loads(profile_path.read_bytes())
native = profile["nativeSource"]
build = json.loads((tool / "build-manifest.json").read_bytes())
binary = tool / "bin/zkir"
require(build["repository"] == native["repository"] and build["revision"] == native["revision"]
        and build["requestedVersion"] == profile["zkir"]
        and build["binarySha256"] == sha256(binary.read_bytes()), "mismatched ZKIR build")
version = subprocess.check_output([binary, "--version"], text=True).strip()
require(version == build["version"] == native["reportedCliVersion"], "unexpected ZKIR version")


def measure(mode):
    directory = root / mode
    bound = helpers["bind_operation"](directory, profile_path, profile_pin, "GuardedWitness", "claim")
    operation = bound["operation"]
    require(operation["circuit"] == "guardedWitnessValues", "wrong witness circuit")
    path = directory / operation["circuitFile"]
    relation = path.read_bytes()
    rows = json.loads(relation)["instructions"]
    require(not path.with_suffix(".bzkir").exists(), "unexpected cached binary relation")
    # mock-compile writes a .bzkir sidecar. Only inventory the compiler outputs.
    files = {p.name: sha256(p.read_bytes()) for p in directory.iterdir()}
    result = subprocess.run([binary, "mock-compile", path], check=True, text=True, capture_output=True)
    sizes = re.findall(r"\(k=(\d+), rows=(\d+)\)", result.stderr)
    require(len(sizes) == 1 and path.read_bytes() == relation, "unexpected size or relation change")
    k, count = map(int, sizes[0])
    return {"sha256": files, "instructions": len(rows), "bytes": len(relation),
            "lessThan": sum(row["op"] == "less_than" for row in rows),
            "assertions": sum(row["op"] == "assert" for row in rows), "k": k, "rows": count}


baseline, optimized = measure("baseline"), measure("optimized")
require(baseline == optimized, "GuardedWitness emission or sizing changed between modes")
print(json.dumps({
    "operation": "GuardedWitness.claim", "sourceSha256": source_pin, "profileSha256": profile_pin,
    "tool": {"revision": native["revision"], "version": version, "sha256": build["binarySha256"]},
    "certificate": "Noctium.GuardedWitnessComparison.check_sound",
    "modes": ["rangeAndAssertions", "includingComparisons"], "both": baseline,
    "method": "zkir mock-compile", "proofsGenerated": False,
}, sort_keys=True, indent=2))
PY
