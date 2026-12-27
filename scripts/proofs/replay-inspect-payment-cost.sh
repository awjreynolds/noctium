#!/usr/bin/env bash
# Local #93 benchmark. No network, ledger, wallets, or retained keys and proofs.
set -euo pipefail
if (( $# > 1 )) || [[ $# == 1 && $1 != --smoke ]]; then
  echo "usage: $0 [--smoke]" >&2
  exit 2
fi
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
python3 -B scripts/cargo_target.py
tool=${NOCTIUM_ZKIR_BUILD_DIR:-"$NOCTIUM_CHECKOUT/build/zkir"}
srs=${NOCTIUM_AGGREGATE_WIRE_SRS_DIR:-"$NOCTIUM_CHECKOUT/build/verified-params"}
for file in "$tool"/{build-manifest.json,bin/zkir} "$srs"/bls_midnight_2p{9,10}; do
  [[ -r "$file" ]] || { echo "missing local benchmark input: $file" >&2; exit 1; }
done
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/inspect-payment-cost.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
export TMPDIR="$scratch" CARGO_NET_OFFLINE=true CARGO_PROFILE_TEST_DEBUG=0 CARGO_INCREMENTAL=0
export NOCTIUM_AGGREGATE_WIRE_SRS_DIR="$srs"
unset LEAN_PATH LEAN_SRC_PATH
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend >&2
LEAN_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_PATH
source_file=examples/AggregateSerialization.lean
profile=profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json
emit() {
  local mode=$1
  shift
  lean --run NoctiumMain.lean compile "$source_file" --target "$profile" --emit ledger \
    --emit witness "$@" --output "$scratch/$mode" >&2
}
emit default
emit comparison --dedup-range-checks

# Run the same binary directly for every trial, outside Cargo and its build lock.
cargo +1.100.0 test --offline --locked --manifest-path runtime/Cargo.toml \
  --test aggregate_serialization \
  --no-run --message-format=json-render-diagnostics > "$scratch/build.jsonl"

python3 -B - "$scratch" "$tool" "$source_file" "$profile" "${1:-}" <<'PY'
import json
import os
from pathlib import Path
import platform
import re
import runpy
import subprocess
import sys
import tempfile

root, tool, source, profile_path = map(Path, sys.argv[1:5])
smoke = sys.argv[5] == "--smoke"
modes = ("default", "comparison")
operation = "AggregateSerialization.Codec.inspectPayment"
helpers = runpy.run_path("scripts/proofs/check-source-operation-artifacts.py")
require, sha = helpers["require"], helpers["sha256"]
profile_pin = json.loads(Path("profiles/foundation-source-v1.json").read_bytes())["targetProfile"]
require(profile_pin["path"] == str(profile_path) and sha(profile_path.read_bytes()) == profile_pin["sha256"],
        "unexpected target profile")
profile = json.loads(profile_path.read_bytes())
native = profile["nativeSource"]
build = json.loads((tool / "build-manifest.json").read_bytes())
binary = tool / "bin/zkir"
require(build["repository"] == native["repository"] and build["revision"] == native["revision"]
        and build["requestedVersion"] == profile["zkir"]
        and build["binarySha256"] == sha(binary.read_bytes()), "mismatched ZKIR build")
version = subprocess.check_output([binary, "--version"], text=True).strip()
require(version == build["version"] == native["reportedCliVersion"], "unexpected ZKIR version")

with (root / "build.jsonl").open() as log:
    executable, = [item["executable"] for item in map(json.loads, log)
                   if item.get("executable") and item["target"]["name"] == "aggregate_serialization"]


def run_test(test, artifacts, task=""):
    env = dict(os.environ, NOCTIUM_AGGREGATE_WIRE_ARTIFACTS=str(artifacts), NOCTIUM_PAYMENT_COST_TASK=task)
    args = [executable, "--ignored", "--exact", test, "--show-output", "--test-threads=1", "--color=never"]
    # wait4 gives the peak for this one fresh child, independent of previous trials.
    with tempfile.TemporaryFile(dir=root) as output:
        actions = [(os.POSIX_SPAWN_DUP2, output.fileno(), fd) for fd in (1, 2)]
        pid = os.posix_spawn(executable, args, env, file_actions=actions)
        _, status, usage = os.wait4(pid, 0)
        output.seek(0)
        log = output.read().decode()
    if status or "test result: ok. 1 passed" not in log or log.splitlines().count(f"test {test} ... ok") != 1:
        raise SystemExit(f"failed {test} {task}: {log}")
    return log, usage.ru_maxrss


def measure_size(mode):
    directory = root / mode
    bound = helpers["bind_operation"](directory, profile_path, profile_pin["sha256"],
                                      "AggregateSerialization.Codec", "inspectPayment")
    path = directory / bound["operation"]["circuitFile"]
    relation = path.read_bytes()
    instructions = json.loads(relation)["instructions"]
    require(not path.with_suffix(".bzkir").exists(), "unexpected cached binary relation")
    result = subprocess.run([binary, "mock-compile", path], check=True, text=True, capture_output=True)
    sizes = re.findall(r"\(k=(\d+), rows=(\d+)\)", result.stderr)
    require(len(sizes) == 1 and path.read_bytes() == relation, "unexpected size or relation change")
    k, rows = map(int, sizes[0])
    run_test("mixed_payment_returns_keep_their_own_fields", directory)
    return {"k": k, "rows": rows, "bytes": len(relation), "instructions": len(instructions),
            "lessThan": sum(i["op"] == "less_than" for i in instructions),
            "copies": sum(i["op"] == "copy" for i in instructions), "relationSha256": sha(relation),
            "manifestSha256": bound["manifest"]["sha256"],
            "srsSha256": sha((Path(os.environ["NOCTIUM_AGGREGATE_WIRE_SRS_DIR"]) /
                              f"bls_midnight_2p{k}").read_bytes())}


sizes = {mode: measure_size(mode) for mode in modes}
impact = (root / "default" / f"{operation}.impact.json").read_bytes()
require(impact == (root / "comparison" / f"{operation}.impact.json").read_bytes(), "changed Impact plan")
worker = "inspect_payment_cost_worker"
run_test(worker, root, "keygen")
for mode in modes:
    sizes[mode]["verifierKeySha256"] = sha((root / mode / "payment.vk").read_bytes())

trials = []
statements = set()
for pair in range(2 if smoke else 21):
    for mode in modes if pair % 2 == 0 else reversed(modes):
        log, peak = run_test(worker, root, mode)
        result, = [json.loads(line.split("PAYMENT_COST ", 1)[1]) for line in log.splitlines()
                   if "PAYMENT_COST " in line]
        require(result["mode"] == mode and result["proveNanoseconds"] > 0 and peak > 0
                and all(result[key] == sizes[mode][key] for key in ("relationSha256", "srsSha256")),
                "worker did not measure the selected artifacts")
        statements.add(result["statementSha256"])
        trials.append({"mode": mode, "pair": pair, "warmup": pair == 0,
                       "proveNanoseconds": result["proveNanoseconds"], "peakRss": peak})
require(len(statements) == 1, "different ordered public statements")
print(json.dumps({
    "operation": operation, "smokeOnly": smoke, "sourceSha256": sha(source.read_bytes()),
    "targetSha256": profile_pin["sha256"], "impactSha256": sha(impact),
    "tool": {"revision": native["revision"], "version": version, "sha256": build["binarySha256"]},
    "testBinarySha256": sha(Path(executable).read_bytes()), "host": platform.platform(),
    "modes": sizes, "statementSha256": statements.pop(),
    "checks": ["named payment outputs", "changed private frame rejected",
               "proof verified", "changed public commitment rejected"],
    "measurement": "Instant around native prove only. Fresh child per trial. Key generation excluded.",
    "peakRssScope": "whole child including input, SRS, key loading, proof generation and verification",
    "peakRssUnit": "bytes" if sys.platform == "darwin" else "KiB",
    "trials": trials,
}, sort_keys=True, indent=2))
PY
