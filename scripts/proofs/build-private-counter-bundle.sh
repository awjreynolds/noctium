#!/usr/bin/env bash
# Build the private counter operation bundle with the pinned offline SRS.
set -euo pipefail

if [[ $# -lt 1 || $# -gt 2 || $1 != /* || -e $1 || -L $1 || ( $# == 2 && $2 != --map ) ]]; then
  echo "usage: $0 /absolute/path/to/new-bundle-directory [--map]" >&2
  exit 2
fi
destination=$1
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh

cli="$CARGO_TARGET_DIR/debug/noctium-bundle"
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/private-counter-bundle.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT

unset LEAN_PATH LEAN_SRC_PATH
lake build noctium >&2
cargo +1.100.0 build --locked --offline --manifest-path runtime/Cargo.toml \
  --no-default-features --features zkir-321 --bin noctium-bundle >&2

python3 -B - "$destination" "$scratch" "$NOCTIUM_CHECKOUT" "$cli" "${2:-}" <<'PY'
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys

destination, scratch, cache, cli = map(Path, sys.argv[1:5])
map_variant = sys.argv[5] == "--map"
destination = destination.parent.resolve(strict=True) / destination.name
scratch = scratch.resolve(strict=True)
helpers = runpy.run_path("scripts/proofs/check-source-operation-artifacts.py")
require, sha256 = helpers["require"], helpers["sha256"]
profile_path = Path("profiles/midnight-ledger-9-zkir-3.2.1-target.json")
ledger = Path("tests/deployment57-public/ledger.params")
tool = cache / "build/experiments/1608-zkir"
profile_pin = "02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093"
ledger_pin = "6b7cd98fb0b10d884db5b357877c7c26bf17f28a726918321a619913e90f7679"
if map_variant:
    source = Path("tests/MapCounter.lean")
    source_pin = "dafbf8fbee7d6d1b1c10bd8f5232c5687d018783d3e0258185a2f00b33288361"
    plan_pin = "8041c469903979e6e945952a5777f699419b5c5e6091f11bc4b9bfee484f2fe7"
    parameter_pin = "909b707551eaaea79828e883cde6fc46ab15986c3b1d791bed462c9e2805c933"
    verifier_pin = "19ba8f8d76310f632c55746f60bfbef45b3a4a15f2ed90173fd3d8a01dfd9362"
    expected_k = 8
else:
    source = Path("examples/PrivateStateCounter.lean")
    source_pin = "6096e8fcb019a624f77b287ba94837da2a26055b45ca86216fc81f55855b79c2"
    parameter_pin = "e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d"
    verifier_pin = "1b91e48458884264ba440d3d1d6d88a85ba76d0472dd0b38677d712443d310d6"
    expected_k = 7
require(not os.path.lexists(destination), "bundle destination already exists")
require(sha256(source.read_bytes()) == source_pin, f"changed {source.stem} source")
require(sha256(ledger.read_bytes()) == ledger_pin, "changed ledger parameters")
profile_bytes = profile_path.read_bytes()
require(sha256(profile_bytes) == profile_pin, "changed target profile")
profile = json.loads(profile_bytes)
native = profile["nativeSource"]
build_path = tool / "build-manifest.json"
build = helpers["strict_json"](build_path.read_bytes(), build_path.name)
binary = tool / "bin/zkir"
require(build["repository"] == native["repository"] and build["revision"] == native["revision"]
        and build["requestedVersion"] == profile["zkir"]
        and build["binarySha256"] == sha256(binary.read_bytes()), "mismatched ZKIR build")
version = subprocess.check_output([binary, "--version"], text=True).strip()
require(version == build["version"] == native["reportedCliVersion"], "unexpected ZKIR version")

emitted = scratch / "emitted"
subprocess.run(["lake", "env", ".lake/build/bin/noctium", "compile", source, "--target", profile_path,
                "--emit", "ledger", "--emit", "witness", "--output", emitted],
               stdout=sys.stderr, check=True)
contract, entrypoint = "NoctiumExamples.PrivateStateCounter", "advance"
operation = helpers["bind_operation"](emitted, profile_path, profile_pin, contract, entrypoint)["operation"]
require(operation["circuit"] == "NoctiumExamples.advance", "unexpected counter witness circuit")
if map_variant:
    require(sha256((emitted / operation["planFile"]).read_bytes()) == plan_pin, "changed map counter plan")
relation_path = emitted / operation["circuitFile"]
relation = relation_path.read_bytes()
# Keep the sizer's binary sidecar away from key generation.
sizing = scratch / "sizing.zkir"
sizing.write_bytes(relation)
result = subprocess.run([binary, "mock-compile", sizing], check=True, text=True, capture_output=True)
sizes = re.findall(r"\(k=(\d+), rows=(\d+)\)", result.stderr)
require(len(sizes) == 1, "expected one native circuit size")
k, rows = map(int, sizes[0])
require(k == expected_k, f"counter circuit does not use the pinned K{expected_k} parameters")

isolated = scratch / "params"
isolated.mkdir()
srs = isolated / f"bls_midnight_2p{k}"
shutil.copyfile(cache / "build/verified-params/ledger-9-zkir-321" / srs.name, srs)
require(sha256(srs.read_bytes()) == parameter_pin, "changed counter proof parameters")
prover = scratch / "entrypoint.prover"
verifier = scratch / "entrypoint.verifier"
subprocess.run([binary, "compile", relation_path, prover, verifier],
               env={**os.environ, "MIDNIGHT_PP": str(isolated)}, stdout=sys.stderr, check=True)
require(relation_path.read_bytes() == relation, "key generation changed the counter relation")
require(sha256(verifier.read_bytes()) == verifier_pin, "changed counter verifier key")

parts = [
    ("source", str(source), source), ("profile", "target.json", profile_path),
    ("metadata", "noctium.json", emitted / "noctium.json"),
    ("abi", "noctium_runtime.h", Path("runtime/include/noctium_runtime.h")),
    ("ledgerParameters", "ledger.params", ledger),
    ("toolchain", "native-zkir.json", build_path),
    ("proverKey", prover.name, prover), ("verifierKey", verifier.name, verifier),
]
qualified_entrypoint = f"{contract}.{entrypoint}"
for role, suffix in (("circuit", "zkir"), ("plan", "impact.json"), ("witnessBinding", "witness.json"),
                     ("witnessControl", "witness.control.json")):
    name = f"{qualified_entrypoint}.{suffix}"
    parts.append((role, name, emitted / name))

recipe = scratch / "recipe.json"
recipe.write_text(json.dumps({"schemaVersion": 1,
    "compilerRevision": subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
    "files": [{"role": role, "name": name, "input": str(path.resolve())} for role, name, path in parts]}))
pin = json.loads(subprocess.check_output([cli, "assemble", recipe, destination]))["manifestSha256"]
subprocess.run([cli, "verify", destination, pin], stdout=sys.stderr, check=True)
require(sha256((destination / "manifest.json").read_bytes()) == pin, "bundle manifest mismatch")
print(json.dumps({"entrypoint": qualified_entrypoint, "manifestSha256": pin, "k": k, "rows": rows,
                  "parametersSha256": parameter_pin, "verifierSha256": verifier_pin}, sort_keys=True))
PY
