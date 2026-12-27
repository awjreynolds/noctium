#!/usr/bin/env python3
"""Compile three contracts, each with two versions and a migration, into pinned bundles.

The live run uses the five ByteTotal bundles in PINS. Only the unit tests use the others: three
Badge bundles for cells of other kinds, three Wide bundles for a contract of 17 cells, two
versions with a checkpoint to show the refusal, a version 2 sealed to another number, and a
migration that changes no stored form.

Each pin is a manifest digest. The manifest binds the source, circuit, plan, metadata, both keys,
the ABI header, the target profile and the compiler's content digest.
"""
import json
import os
from pathlib import Path
import runpy
import shutil
import sys
import tempfile

MAINTENANCE = runpy.run_path(str(Path(__file__).with_name("build-verifier-maintenance-bundles.py")))
require, digest, run = (MAINTENANCE[name] for name in ("require", "digest", "run"))
PROFILE = Path("profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json")
TOOLCHAIN = Path("tests/fixtures/caller-artifact/native-zkir.json")
ROOT = Path(__file__).resolve().parents[2]
PARAMETERS = {"bls_midnight_2p9": MAINTENANCE["SRS"][9]}
VERSIONS = {"prior": ("store", "total"), "migration": ("migrate",), "next": ("increase", "total"),
            "checkpoint-prior": ("store",), "checkpoint-next": ("increase",),
            "kinds-prior": ("store",), "kinds-migration": ("migrate",), "kinds-next": ("cells",),
            "resealed-next": ("total",), "literal-migration": ("migrate",),
            "wide-prior": ("store",), "wide-migration": ("migrate",), "wide-next": ("cells",)}
PINS = {
    "prior-store": "e9f6d555b4df2ad646caf6d5999f2b9fb6c6817650096f054bdafaa38b7172cf",
    "prior-total": "337019422e6a08a310844e8232b5fed0f69663ba2ace0578ac88b6a72d58a6a0",
    "migration-migrate": "778abb7724f3b0f25f861e0ca573a88a9a73035816dfe7ba51e53881d948c8d9",
    "next-increase": "27880642ecb82f344228f1ef5290baf473e2ad5c6c345d1aa02cdf27b0e7964e",
    "next-total": "2f733a88876ae69f4be9019da8330fe75e26225143d5a7360ad7427589eb5079",
}
UNIT_TEST_PINS = {
    "checkpoint-prior-store": "8171ffbe23948a8d498e8f6f3e0ca18f58ee7dde1cd31cfc5797a928d2d3e362",
    "checkpoint-next-increase": "22dd79fb603e3992e4cda44396bcbab25de4a46fb5620d66c789a88720bdc14a",
    "kinds-prior-store": "9b406acbfcdcb6732e0f065176813ffff57b3a3e2b80ef524e18737c1880ea46",
    "kinds-migration-migrate": "f82c1a0edffb7ac71b38626339cda6c9518d98970a7748ee3b420f567dca9bae",
    "kinds-next-cells": "54f93ae1b404a79794651325def2871f045aa4d65d3146fcb41843748240ca5c",
    "resealed-next-total": "09363c1bcfedb2912e663a66f3b72740fdeeb83ad037842132cd23f93879f2b1",
    "literal-migration-migrate": "ea2d4e5ad4a44db33377023ec5b56a778f463fcdc962d7d87954c0abc0eff31b",
    "wide-prior-store": "b68bfa882ccfe8459bfa7034f585c3c3f45e97f713a11b32c9629cc40a207d50",
    "wide-migration-migrate": "670c064689538e854a06c708e62acda46c07c3c9c30386f4fba63ffc767df93f",
    "wide-next-cells": "9293555a474626f0fc7833e97a1ac1f570ef86126d68f162c13d1a0311f754f3",
}
ALL_PINS = PINS | UNIT_TEST_PINS


def check_toolchain(cache):
    """Refuse a ZKIR compiler other than the one the target profile names."""
    build = json.loads((cache / "build/zkir/build-manifest.json").read_text())
    zkir = cache / "build/zkir/bin/zkir"
    profile = json.loads(PROFILE.read_text())
    require(build["binarySha256"] == digest(zkir)
            and build["revision"] == profile["nativeSource"]["revision"]
            and build["repository"] == profile["nativeSource"]["repository"]
            and build["requestedVersion"] == profile["zkir"], "ZKIR toolchain changed")
    require(run(str(zkir), "--version").stdout.strip() == build["version"], "ZKIR version changed")


def copy_parameters(cache, scratch):
    parameters = scratch / "params"
    parameters.mkdir()
    for name, pin in PARAMETERS.items():
        source = cache / "build/verified-params" / name
        require(digest(source) == pin, f"changed {name}")
        shutil.copyfile(source, parameters / name)
    return parameters


def contract(version):
    family = version.split("-")[0]
    return {"kinds": "Badge", "wide": "Wide"}.get(family, "ByteTotal")


def compile_version(version, scratch, noctium):
    source = Path("tests/layout-migration") / version / (contract(version) + ".lean")
    emitted = scratch / (version + "-emitted")
    result = run("lake", "env", str(noctium), "compile", str(source), "--target", str(PROFILE),
                 "--emit", "ledger", "--output", str(emitted))
    if result.stderr:
        print(result.stderr, file=sys.stderr)
    return source, emitted


def assemble(name, parts, compiler_digest, scratch, assembler, environment):
    names = {"source": str(parts["source"]), "profile": "target.json",
             "toolchain": "native-zkir.json"}
    files = [{"role": role, "name": names.get(role, path.name), "input": str(path.resolve())}
             for role, path in parts.items()]
    recipe = scratch / (name + "-recipe.json")
    recipe.write_text(json.dumps(
        {"schemaVersion": 2, "compilerDigest": compiler_digest, "files": files}))
    bundle = scratch / "bundles" / name
    result = run(str(assembler), "assemble", str(recipe), str(bundle), env=environment)
    pin = json.loads(result.stdout)["manifestSha256"]
    if pin != ALL_PINS.get(name):
        runpy.run_path(str(Path(__file__).with_name("pin_review.py")))["review"](name, ALL_PINS[name], pin, after=(bundle / "manifest.json").read_bytes(),
            sources=("tests/layout-migration", "Noctium", "runtime/include/noctium_native.h"))
    require(pin == ALL_PINS.get(name), f"changed {name} manifest: {pin}")
    run(str(assembler), "verify", str(bundle), pin, env=environment)


def main():
    destination = Path(sys.argv[1])
    require(destination.is_absolute() and not destination.exists() and not destination.is_symlink(),
            "destination must be a new absolute path")
    require(destination.parent.is_dir(), "destination parent does not exist")
    cache = Path(os.environ["NOCTIUM_CHECKOUT"])
    check_toolchain(cache)
    assembler = Path(os.environ["CARGO_TARGET_DIR"]) / "debug/noctium-bundle"
    noctium = Path(".lake/build/bin/noctium")
    require(noctium.is_file() and assembler.is_file(), "build noctium and noctium-bundle first")
    compiler = MAINTENANCE["committed_compiler"](
        ROOT, "tests/layout-migration", PROFILE, TOOLCHAIN)
    scratch_root = Path("build/experiments")
    scratch_root.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="layout-bundles.", dir=scratch_root) as temp:
        scratch = Path(temp).resolve()
        environment = {**os.environ, "MIDNIGHT_PP": str(copy_parameters(cache, scratch))}
        staged = scratch / "bundles"
        staged.mkdir()
        for version, entrypoints in VERSIONS.items():
            source, emitted = compile_version(version, scratch, noctium)
            for entrypoint in entrypoints:
                name = f"{version}-{entrypoint}"
                circuit = emitted / f"{contract(version)}.{entrypoint}.zkir"
                parts = {"profile": PROFILE, "toolchain": TOOLCHAIN,
                         "abi": compiler.header, "source": source,
                         "metadata": emitted / "noctium.json", "circuit": circuit,
                         "plan": circuit.with_suffix(".impact.json")}
                assemble(name, parts, compiler.digest, scratch, assembler, environment)
        staged.rename(destination)
    print("NOCTIUM_LAYOUT_MIGRATION_BUNDLES=" + str(destination))
    print("NOCTIUM_LAYOUT_MIGRATION_PINS='" + json.dumps(ALL_PINS, sort_keys=True) + "'")
    print("MIDNIGHT_PP=" + str(cache / "build/verified-params"))


if __name__ == "__main__":
    main()
