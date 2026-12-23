#!/usr/bin/env python3
"""Compile the two ByteTotal versions and their migration into five pinned bundles.

Three more bundles contain a checkpoint. Only the unit tests use them, to show the refusal.

Each pin is a manifest digest. The manifest binds the source, circuit, plan, metadata, both keys,
the ABI header, the target profile and the ledger parameters.
"""
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

MAINTENANCE = runpy.run_path(str(Path(__file__).with_name("build-verifier-maintenance-bundles.py")))
require, digest, run = (MAINTENANCE[name] for name in ("require", "digest", "run"))

# The compiler has not changed since this revision. It also supplies the retained ABI header.
COMPILER = "048896219c784b31a3c977254c2a53b985372f5f"
PROFILE = Path("profiles/midnight-ledger-9-zkir-3.2.1-target.json")
LEDGER = Path("tests/deployment57-public/ledger.params")
TOOLCHAIN = Path("tests/fixtures/caller-artifact/native-zkir.json")
PARAMETERS = {
    "bls_midnight_2p7": "e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d",
    "bls_midnight_2p9": "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd",
}
VERSIONS = {"prior": ("store", "total"), "migration": ("migrate",), "next": ("increase", "total"),
            "checkpoint-prior": ("store",), "checkpoint-migration": ("migrate",),
            "checkpoint-next": ("increase",)}
PINS = {
    "prior-store": "5619b378360091643b12ba964ba408499123e1f0126ddafeb89281f93552ea91",
    "prior-total": "09c555cade3c8da8c2f00bd674499f4962c69af57a34237bee2e90e9e4d7184e",
    "migration-migrate": "a24536e654ab29b68ba1756117d946b52a7dc854ca081d1f3f1192080e749ced",
    "next-increase": "4f5dc401c19aed0f8d5df6f2d990eb6822ed9f9f7aeb8a9b7481eaa22352f931",
    "next-total": "53c7f28a7bf36665d7223741f5e27edbbd391a6d79398540cde2b083286f565a",
}

CHECKPOINT_PINS = {
    "checkpoint-prior-store": "837775dcc3b9fad450a764fc8b19a32dceeb004a72fde9dee7cfae06e5308b99",
    "checkpoint-migration-migrate": "1e7ee3b2ffc835e8e3b5516373071bcf057f98eb2e635c44a61854a603f5db46",
    "checkpoint-next-increase": "36b682d2d55251aebc65daa75e7abc7b9f8bdc848982960c023c7db5af9c8509",
}
ALL_PINS = PINS | CHECKPOINT_PINS


def check_toolchain(cache):
    """Refuse a ZKIR compiler other than the one the target profile names."""
    build = json.loads((cache / "build/experiments/1608-zkir/build-manifest.json").read_text())
    zkir = cache / "build/experiments/1608-zkir/bin/zkir"
    profile = json.loads(PROFILE.read_text())
    require(build["binarySha256"] == digest(zkir)
            and build["revision"] == profile["nativeSource"]["revision"]
            and build["repository"] == profile["nativeSource"]["repository"]
            and build["requestedVersion"] == profile["zkir"], "ZKIR toolchain changed")
    require(run(str(zkir), "--version").stdout.strip() == build["version"], "ZKIR version changed")
    return zkir


def copy_parameters(cache, scratch):
    parameters = scratch / "params"
    parameters.mkdir()
    for name, pin in PARAMETERS.items():
        source = cache / "build/verified-params/ledger-9-zkir-321" / name
        require(digest(source) == pin, f"changed {name}")
        shutil.copyfile(source, parameters / name)
    return parameters


def compile_version(version, scratch, noctium):
    source = Path("tests/layout-migration") / version / "ByteTotal.lean"
    emitted = scratch / (version + "-emitted")
    result = run("lake", "env", str(noctium), "compile", str(source), "--target", str(PROFILE),
                 "--emit", "ledger", "--output", str(emitted))
    if result.stderr:
        print(result.stderr, file=sys.stderr)
    return source, emitted


def assemble(name, parts, scratch, staged, assembler):
    names = {"source": str(parts["source"]), "profile": "target.json",
             "ledgerParameters": "ledger.params", "toolchain": "native-zkir.json",
             "proverKey": "entrypoint.prover", "verifierKey": "entrypoint.verifier"}
    files = [{"role": role, "name": names.get(role, path.name), "input": str(path.resolve())}
             for role, path in parts.items()]
    recipe = scratch / (name + "-recipe.json")
    recipe.write_text(json.dumps(
        {"schemaVersion": 1, "compilerRevision": COMPILER, "files": files}))
    bundle = staged / name
    result = run(str(assembler), "assemble", str(recipe), str(bundle))
    pin = json.loads(result.stdout)["manifestSha256"]
    require(pin == ALL_PINS.get(name), f"changed {name} manifest: {pin}")
    run(str(assembler), "verify", str(bundle), pin)


def main():
    destination = Path(sys.argv[1])
    require(destination.is_absolute() and not destination.exists() and not destination.is_symlink(),
            "destination must be a new absolute path")
    require(destination.parent.is_dir(), "destination parent does not exist")
    cache = Path(os.environ["NOCTIUM_CHECKOUT"])
    zkir = check_toolchain(cache)
    assembler = Path(os.environ["CARGO_TARGET_DIR"]) / "debug/noctium-bundle"
    noctium = Path(".lake/build/bin/noctium")
    require(noctium.is_file() and assembler.is_file(), "build noctium and noctium-bundle first")
    scratch_root = Path("build/experiments")
    scratch_root.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="layout-bundles.", dir=scratch_root) as temp:
        scratch = Path(temp).resolve()
        abi = scratch / "noctium_runtime.h"
        abi.write_bytes(subprocess.check_output(
            ["git", "show", COMPILER + ":runtime/include/noctium_runtime.h"]))
        environment = {**os.environ, "MIDNIGHT_PP": str(copy_parameters(cache, scratch))}
        staged = scratch / "bundles"
        staged.mkdir()
        for version, entrypoints in VERSIONS.items():
            source, emitted = compile_version(version, scratch, noctium)
            for entrypoint in entrypoints:
                name = f"{version}-{entrypoint}"
                circuit = emitted / f"ByteTotal.{entrypoint}.zkir"
                prover, verifier = scratch / (name + ".prover"), scratch / (name + ".verifier")
                run(str(zkir), "compile", str(circuit), str(prover), str(verifier), env=environment)
                parts = {"profile": PROFILE, "ledgerParameters": LEDGER, "toolchain": TOOLCHAIN,
                         "abi": abi, "source": source, "metadata": emitted / "noctium.json",
                         "circuit": circuit, "plan": emitted / f"ByteTotal.{entrypoint}.impact.json",
                         "proverKey": prover, "verifierKey": verifier}
                assemble(name, parts, scratch, staged, assembler)
        staged.rename(destination)
    print("NOCTIUM_LAYOUT_MIGRATION_BUNDLES=" + str(destination))
    print("NOCTIUM_LAYOUT_MIGRATION_PINS='" + json.dumps(ALL_PINS, sort_keys=True) + "'")
    print("MIDNIGHT_PP=" + str(cache / "build/verified-params/ledger-9-zkir-321"))


if __name__ == "__main__":
    main()
