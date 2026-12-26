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
    "prior-store": "18bf0a26f252972f1d095957c805edd3f365fdc8e963f42a9ddc9adb32d5eaf8",
    "prior-total": "0b46ff8cb58c8d805d049dca49a16eee964a74a7a668086e230138fbc3d6e117",
    "migration-migrate": "434d3dd1ce2687898d07974b297ca42d2d58302a1bdcb17033bb464b7461f886",
    "next-increase": "b4c84db4b5decfdcbaa687bfa6047f8249412a4cf7759ce6e825dbbedbebc9bf",
    "next-total": "71d40ccd10b789d32094059358a1cc8b4a71d3e8ff15c39e5dbeae319244e629",
}
UNIT_TEST_PINS = {
    "checkpoint-prior-store": "2e340d47620130a331768461120e70fd33845c894d9b6002e041c7aff4fd823b",
    "checkpoint-next-increase": "404f2bdcbab1e70c6d2550d7eb2afd03044876f876cf2458b873437b4937bdf3",
    "kinds-prior-store": "1608858b26c2a3d7f479a40d8140bfa8c1d08b5bffbf31d2955e6e06f2e9221e",
    "kinds-migration-migrate": "d085301d8d6b01bb6b45c3234a639c19b6b7a90ead7cbcca6432b88f5c519d34",
    "kinds-next-cells": "c4e08ff6dac5b7dc1a37a158dee6d31cab2f02bbcfbaec89acaf253ae4b71f9e",
    "resealed-next-total": "4b4ee7ed1d647f41ade4c21ed90d0c23cf4d07c2d8fcf2eb9a0b89ddc9a515b5",
    "literal-migration-migrate": "632ab3616e17b9d8986a98cc4feda132d504edc1a956490e046b4fb469a38326",
    "wide-prior-store": "4091444b00c0dd5817ccb7c64688221ae8a904a8057510345ec2352f27ba1e98",
    "wide-migration-migrate": "0e0c89f56a7893e88975f32779afd992fcaf703a2b69dec0a9132b4f6cab96e7",
    "wide-next-cells": "df6e9b34dbf6a86d8a6ca464466025406a16060f46a99198438c69ea284ac332",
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
