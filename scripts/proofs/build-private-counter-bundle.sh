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
  --bin noctium-bundle >&2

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
parameters = runpy.run_path("scripts/proving_parameters.py")
require, sha256 = helpers["require"], helpers["sha256"]
committed_compiler = runpy.run_path("scripts/compiler_identity.py")["committed_compiler"]
profile_path = Path("profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json")
tool = cache / "build/zkir"
profile_pin = "3fbf0838a7af4a60eed2ec47f8148c789ab5d3ab76f281a688ac38abe54be871"
if map_variant:
    source = Path("contracts/MapCounter.lean")
    source_pin = "97b9294cf37e03249dc2989e6166cd117a3ca6c6cd095294de6255e4962428d4"
    plan_pin = "2fb52c64a53d5f64220b5f3632f037530c2a7da3c5400bd64575469ae03ad6c2"
    verifier_pin = "2a4a89f2a9cbd740c334e782358effc9023d95e57008305234b661b9e573e8af"
else:
    source = Path("examples/PrivateStateCounter.lean")
    source_pin = "b585a561d9e04697abdba547f050c524c96ca7e40fa678a0ece698248a0cf651"
    verifier_pin = "d004515a54711ca412e88d6b93d95414455c3e57c88d3d9ef22d645492b01711"
require(not os.path.lexists(destination), "bundle destination already exists")
require(sha256(source.read_bytes()) == source_pin, f"changed {source.stem} source")
profile_bytes = profile_path.read_bytes()
require(sha256(profile_bytes) == profile_pin, "changed target profile")
profile = json.loads(profile_bytes)
compiler = committed_compiler(Path.cwd(), source, profile_path)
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
circuit_k, rows = map(int, sizes[0])
k = parameters["key_degree"](circuit_k)
parameter_pin = parameters["SRS"][k]

isolated = scratch / "params"
isolated.mkdir()
srs = isolated / f"bls_midnight_2p{k}"
shutil.copyfile(cache / "build/verified-params" / srs.name, srs)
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
    ("abi", "noctium_native.h", compiler.header),
    ("toolchain", "native-zkir.json", build_path),
]
qualified_entrypoint = f"{contract}.{entrypoint}"
for role, suffix in (("circuit", "zkir"), ("plan", "impact.json"), ("witnessBinding", "witness.json"),
                     ("witnessControl", "witness.control.json")):
    name = f"{qualified_entrypoint}.{suffix}"
    parts.append((role, name, emitted / name))

recipe = scratch / "recipe.json"
recipe.write_text(json.dumps({"schemaVersion": 2, "compilerDigest": compiler.digest,
    "files": [{"role": role, "name": name, "input": str(path.resolve())} for role, name, path in parts]}))
bundler_env = {**os.environ, "MIDNIGHT_PP": str(isolated)}
pin = json.loads(subprocess.check_output([cli, "assemble", recipe, destination],
                                         env=bundler_env))["manifestSha256"]
subprocess.run([cli, "verify", destination, pin], env=bundler_env, stdout=sys.stderr, check=True)
require(sha256((destination / "manifest.json").read_bytes()) == pin, "bundle manifest mismatch")
print(json.dumps({"entrypoint": qualified_entrypoint, "manifestSha256": pin, "k": k, "rows": rows,
                  "parametersSha256": parameter_pin, "verifierSha256": verifier_pin}, sort_keys=True))
PY
