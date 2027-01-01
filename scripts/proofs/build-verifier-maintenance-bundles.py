#!/usr/bin/env python3
"""Rebuild the maintenance bundles in a new local directory.

The bundles must equal the recorded ones, unless --current comes before the directory.
"""
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

SCRIPTS = Path(__file__).resolve().parents[1]
SRS = runpy.run_path(str(SCRIPTS / "proving_parameters.py"))["SRS"]
committed_compiler = runpy.run_path(str(SCRIPTS / "compiler_identity.py"))["committed_compiler"]


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(*args, env=None):
    result = subprocess.run(args, env=env, text=True, capture_output=True)
    if result.returncode:
        reason = (result.stdout + result.stderr).strip()
        raise SystemExit(f"{' '.join(map(str, args))}: {reason}")
    return result


def main():
    current = sys.argv[1:2] == ["--current"]
    directories = sys.argv[2:] if current else sys.argv[1:]
    require(len(directories) == 1 and not directories[0].startswith("-"),
            f"usage: {sys.argv[0]} [--current] /absolute/path/to/new-bundle-parent")
    destination = Path(directories[0])

    def compare(condition, message):
        require(current or condition, message)

    require(destination.is_absolute() and not destination.exists() and not destination.is_symlink(),
            "destination must be a new absolute path")
    require(destination.parent.is_dir(), "destination parent does not exist")
    cache = Path(os.environ["NOCTIUM_CHECKOUT"])
    profile = Path("profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json")
    build = cache / "build/zkir/build-manifest.json"
    zkir = cache / "build/zkir/bin/zkir"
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
    common = {"profile": profile,
              "toolchain": Path("tests/fixtures/caller-artifact/native-zkir.json")}
    for role, path in common.items():
        compare(digest(path) == record["bundles"]["prior"]["roleHashes"][role], f"changed {role}")
    srs = cache / "build/verified-params/bls_midnight_2p9"
    require(digest(srs) == SRS[9], "changed proof parameters")
    require(noctium.is_file() and assembler.is_file(), "build noctium and noctium-bundle first")
    compiler = committed_compiler(Path.cwd(), "tests/verifier-maintenance", *common.values())
    common["abi"] = compiler.header
    compare(digest(compiler.header) == record["bundles"]["prior"]["roleHashes"]["abi"], "changed abi")
    scratch_root = Path("build/experiments/bb11/maintenance-bundles")
    scratch_root.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="run-", dir=scratch_root) as temp:
        scratch = Path(temp).resolve()
        params = scratch / "params"
        params.mkdir()
        shutil.copyfile(srs, params / srs.name)
        staged = scratch / "bundles"
        staged.mkdir()
        pins = {}
        for name, source_side, entrypoint in (("prior", "prior", "updateValue"),
                                               ("replacement", "replacement", "updateValue"),
                                               ("sibling", "replacement", "readValue")):
            expected = record["bundles"][name]
            source = Path("tests/verifier-maintenance") / source_side / "VerifierMaintenance.lean"
            compare(digest(source) == expected["roleHashes"]["source"], f"changed {name} source")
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
                compare(digest(path) == expected["roleHashes"][role], f"changed {name} {role}")
            prover = scratch / (name + ".prover")
            verifier = scratch / (name + ".verifier")
            environment = {**os.environ, "MIDNIGHT_PP": str(params)}
            run(str(zkir), "compile", str(circuit), str(prover), str(verifier), env=environment)
            compare(digest(prover) == expected["roleHashes"]["proverKey"], f"changed {name} prover")
            compare(digest(verifier) == expected["roleHashes"]["verifierKey"], f"changed {name} verifier")
            parts = {**common, "source": source, "metadata": metadata, "circuit": circuit,
                     "plan": plan}
            names = {"source": str(source), "profile": "target.json",
                     "toolchain": "native-zkir.json"}
            recipe = scratch / (name + "-recipe.json")
            recipe.write_text(json.dumps({"schemaVersion": 2, "compilerDigest": compiler.digest,
                                          "files": [{"role": role, "name": names.get(role, path.name),
                                                     "input": str(path.resolve())} for role, path in parts.items()]}))
            bundle = staged / name
            pin = json.loads(run(str(assembler), "assemble", str(recipe), str(bundle),
                                 env=environment).stdout)["manifestSha256"]
            compare(pin == expected["currentManifest"], f"changed {name} manifest: {pin}")
            run(str(assembler), "verify", str(bundle), pin, env=environment)
            pins[name] = pin
        staged.rename(destination)
        print("NOCTIUM_VERIFIER_MAINTENANCE_BUNDLES=" + str(destination))
        print("NOCTIUM_VERIFIER_MAINTENANCE_PINS='" + json.dumps(pins, sort_keys=True) + "'")
        print("MIDNIGHT_PP=" + str((cache / "build/verified-params")))


if __name__ == "__main__":
    main()
