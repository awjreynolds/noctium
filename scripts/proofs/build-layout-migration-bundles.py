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
    "prior-store": "ea4c05f1ae58cfcf89aad9889a3c1cc343239e4ac9ceccbdbfc1de6805e80c7c",
    "prior-total": "014e04927b8c09412d3946c7befe1d74771a619fddbdf031d3e77f4a770601fe",
    "migration-migrate": "e2603a7d69fb875f1173ff9e3815812369b90db2df3cf76e8c56e9e3c6203ff4",
    "next-increase": "89f85a4aa70d3d1247fce15711905314c5250799f4c5ac59fcf01e183aa13988",
    "next-total": "fec8c765f40bb0398ce103db0e2c78c735c10fb91ad800e36a49a03c10a5bf15",
}
UNIT_TEST_PINS = {
    "checkpoint-prior-store": "f9211f62b89ebfc2138e340c24376f0d86801a50d4e91e80efc9934dc1ea87fb",
    "checkpoint-next-increase": "c05d641c05646104ae3097073c1b9aa8e47e5e7e55e6118ceb6a81e0c989c639",
    "kinds-prior-store": "839480d893080bb12eca615fa1daeac49031458620e4ec134c66afbb965cb101",
    "kinds-migration-migrate": "c6311520fc3062e32c1d0bc4d15de4692792243ee6e439b30ad78038e91ab1e6",
    "kinds-next-cells": "57bf041b9e5ada31c350e798cbd6888eb16f87bb9734351a62190ecdf1786ee3",
    "resealed-next-total": "df13f4264a71afacb4ea52ad1817bdf0154abd6c80ee928797a2bf9710cbed78",
    "literal-migration-migrate": "b1357f5619fe6ac4cd029598b15bfbbc986e56b06950156042c4b51edafdf2f2",
    "wide-prior-store": "df8e62f27060b2fc02247be9ef38c1a710ebff0ac11b4a8b0874fb0e4d157c5b",
    "wide-migration-migrate": "e3d7313834554b3305ea195df5206208fc4debe40d3a78beecc0608727f2a2d7",
    "wide-next-cells": "6ab4b502099dbe8246ff190c1153573ff6186822f5c5cfddfcc3e113cf786414",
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
