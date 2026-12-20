#!/usr/bin/env python3
"""Rebuild the recorded K6 maintenance bundles in a new local directory."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(*args, env=None):
    result = subprocess.run(args, env=env, text=True, capture_output=True)
    if result.returncode:
        raise SystemExit(f"{' '.join(map(str, args))}: {result.stderr.strip()}")
    return result


def main():
    destination = Path(sys.argv[1])
    require(destination.is_absolute() and not destination.exists() and not destination.is_symlink(),
            "destination must be a new absolute path")
    require(destination.parent.is_dir(), "destination parent does not exist")
    cache = Path(os.environ["NOCTIUM_CHECKOUT"])
    profile = Path("profiles/midnight-ledger-9-zkir-3.2.1-target.json")
    ledger = Path("tests/deployment57-public/ledger.params")
    build = cache / "build/experiments/1608-zkir/build-manifest.json"
    zkir = cache / "build/experiments/1608-zkir/bin/zkir"
    assembler = Path(os.environ["CARGO_TARGET_DIR"]) / "debug/noctium-bundle"
    noctium = Path(".lake/build/bin/noctium")
    record = json.loads(Path("docs/compatibility/native-observations.json").read_text())["suites"]["maintenance"]
    profile_data = json.loads(profile.read_text())
    build_data = json.loads(build.read_text())
    require(build_data["binarySha256"] == digest(zkir)
            and build_data["revision"] == profile_data["nativeSource"]["revision"]
            and build_data["repository"] == profile_data["nativeSource"]["repository"]
            and build_data["requestedVersion"] == profile_data["zkir"], "ZKIR toolchain changed")
    require(run(str(zkir), "--version").stdout.strip() == build_data["version"], "ZKIR version changed")
    common = {"profile": profile, "ledgerParameters": ledger,
              "toolchain": Path("tests/fixtures/caller-artifact/native-zkir.json")}
    for role, path in common.items():
        require(digest(path) == record["bundles"]["prior"]["roleHashes"][role], f"changed {role}")
    k6 = cache / "build/verified-params/ledger-9-zkir-321/bls_midnight_2p6"
    require(digest(k6) == record["parametersSha256"]["bls_midnight_2p6"], "changed K6 parameters")
    require(noctium.is_file() and assembler.is_file(), "build noctium and noctium-bundle first")
    scratch_root = Path("build/experiments/bb11/maintenance-bundles")
    scratch_root.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="run-", dir=scratch_root) as temp:
        scratch = Path(temp).resolve()
        abi = scratch / "noctium_runtime.h"
        abi.write_bytes(subprocess.check_output(["git", "show", record["investigationBase"] + ":runtime/include/noctium_runtime.h"]))
        require(digest(abi) == record["bundles"]["prior"]["roleHashes"]["abi"], "changed historical ABI")
        common["abi"] = abi
        params = scratch / "params"
        params.mkdir()
        shutil.copyfile(k6, params / k6.name)
        staged = scratch / "bundles"
        staged.mkdir()
        pins = {}
        for name, source_side, entrypoint in (("prior", "prior", "updateValue"),
                                               ("replacement", "replacement", "updateValue"),
                                               ("sibling", "replacement", "readValue")):
            expected = record["bundles"][name]
            source = Path("tests/verifier-maintenance") / source_side / "VerifierMaintenance.lean"
            require(digest(source) == expected["roleHashes"]["source"], f"changed {name} source")
            emitted = scratch / (name + "-emitted")
            result = run("lake", "env", str(noctium), "compile", str(source), "--target", str(profile),
                         "--emit", "ledger", "--output", str(emitted))
            if result.stderr:
                print(result.stderr, file=sys.stderr)
            base = "VerifierMaintenance." + entrypoint
            circuit = emitted / (base + ".zkir")
            plan = emitted / (base + ".impact.json")
            metadata = emitted / "noctium.json"
            for role, path in (("circuit", circuit), ("plan", plan), ("metadata", metadata)):
                require(digest(path) == expected["roleHashes"][role], f"changed {name} {role}")
            prover = scratch / (name + ".prover")
            verifier = scratch / (name + ".verifier")
            run(str(zkir), "compile", str(circuit), str(prover), str(verifier),
                env={**os.environ, "MIDNIGHT_PP": str(params)})
            require(digest(prover) == expected["roleHashes"]["proverKey"], f"changed {name} prover")
            require(digest(verifier) == expected["roleHashes"]["verifierKey"], f"changed {name} verifier")
            parts = {**common, "source": source, "metadata": metadata, "circuit": circuit,
                     "plan": plan, "proverKey": prover, "verifierKey": verifier}
            names = {"source": str(source), "profile": "target.json", "ledgerParameters": "ledger.params",
                     "toolchain": "native-zkir.json", "proverKey": "entrypoint.prover",
                     "verifierKey": "entrypoint.verifier"}
            recipe = scratch / (name + "-recipe.json")
            recipe.write_text(json.dumps({"schemaVersion": 1, "compilerRevision": record["investigationBase"],
                                          "files": [{"role": role, "name": names.get(role, path.name),
                                                     "input": str(path.resolve())} for role, path in parts.items()]}))
            bundle = staged / name
            pin = json.loads(run(str(assembler), "assemble", str(recipe), str(bundle)).stdout)["manifestSha256"]
            require(pin == expected["currentManifest"], f"changed {name} manifest: {pin}")
            run(str(assembler), "verify", str(bundle), pin)
            pins[name] = pin
        staged.rename(destination)
        print("NOCTIUM_VERIFIER_MAINTENANCE_BUNDLES=" + str(destination))
        print("NOCTIUM_VERIFIER_MAINTENANCE_PINS='" + json.dumps(pins, sort_keys=True) + "'")
        print("MIDNIGHT_PP=" + str((cache / "build/verified-params/ledger-9-zkir-321")))


if __name__ == "__main__":
    main()
