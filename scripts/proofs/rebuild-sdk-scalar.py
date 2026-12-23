#!/usr/bin/env python3
"""Rebuild the reviewed SDK fixture from one immutable tree with empty build directories.

The caller supplies an earlier replay for comparison. The verifier uses its
own pins. Compiler binaries, object files and randomized proofs are outside
the equality check. A local repeat does not establish independent custody.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUILD = runpy.run_path(str(HERE / "check-private-claim-artifacts.py"))
VERIFY = runpy.run_path(str(HERE / "verify-proof-profile.py"))
SDK = runpy.run_path(str(HERE / "check-sdk-operation-registry.py"))
require, digest = SDK["require"], SDK["digest"]
COMMIT = "4b26e704f0298ea78a02f9d75b78d4d86a7ed8c3"
TREE = "29aad848ac8864411604376c0d847633397b3541"
# The default source and report also anchor the separate Linux key comparison.
QUOTATION_COMMIT = "02f45ebacab0b34c047d0dbb9dd7859859e22f75"
QUOTATION_TREE = "db2902d3c56519674f23f6c47579577f5b002a03"
QUOTATION_INVENTORY = "16fa613c6fe017042666b9237e9793a2000391f9e3d2f00b1432f380a5ecd7f1"
QUOTATION_RESULT = (
    b"ModuleLedger checked 0/8, 6/8, then 8/8 source roles. ModuleLedgerFixture.concrete checked 8/8. "
    b"ModuleLedgerQuote.ScopedLedger has 0/8. Matched 4 operations and all ledger files. "
    b"Rejected 4 mutations per covered declaration. No native or deployment claim."
)
LEAN = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
OP = "TypedWitness.ScalarWitness.claim"
SRS = "e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d"
TARGET = "profiles/midnight-ledger-9-zkir-3.2.1-target.json"
REPORTS = ("proof-profile.json", "proof-profile.md")


def reviewed_reports(directory):
    return {name: VERIFY["checked"](directory / name, pin)
            for name, pin in zip(REPORTS, VERIFY["PINS"][OP], strict=True)}


def verify_inventory(registry: bytes, witness: Path, constructor: Path) -> dict[str, str]:
    """Require each emitted tree to contain exactly its reviewed files and directories."""
    require(digest(registry) == SDK["registry_pin"], "unreviewed registry")
    rows = SDK["inventory"](json.loads(registry)["sources"], "source", "SDK source")
    measured = {}
    for name, root in (("WitnessSource", witness), ("ConstructorPreflight", constructor)):
        require(root.is_dir() and not root.is_symlink(), f"{name}: invalid output root")
        row = rows[name]
        pins = {**row["files"], "noctium.json": row["manifestSha256"]}
        expected = set(pins)
        for file in pins:
            expected.update(str(p) for p in Path(file).parents if p != Path("."))
        actual = set()
        for directory, folders, files in os.walk(root, onerror=raise_error):
            for part in folders + files:
                path = Path(directory) / part
                relative = path.relative_to(root).as_posix()
                require(not path.is_symlink() and relative in expected, f"{name}: unexpected path {relative}")
                actual.add(relative)
                if relative in pins:
                    raw = VERIFY["checked"](path, pins[relative])
                    measured[f"{name}/{relative}"] = digest(raw)
                else:
                    require(path.is_dir(), f"{name}: expected directory {relative}")
        require(actual == expected, f"{name}: incomplete inventory")
    require(len(measured) == 27, "incomplete SDK emission")
    return measured


def raise_error(error):
    raise error


def command(args, cwd, env):
    result = subprocess.run(args, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                            capture_output=True, timeout=1800)
    if result.returncode:
        details = (result.stdout + result.stderr)[-3000:].decode(errors="replace")
        raise ValueError(f"{args[0]} failed with exit {result.returncode}\n{details}")
    return result.stdout


def environment(work):
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True, cwd=ROOT).strip()).resolve()
    env = {
        "PATH": os.pathsep.join([str(prefix / "bin"), str(Path(sys.executable).parent), os.defpath,
                                "/usr/sbin", "/sbin"]),
        "HOME": str(work / "home"), "TMPDIR": str(work / "tmp"),
        "LC_ALL": "C", "TZ": "UTC", "LAKE_CACHE_DIR": str(work / "lake-cache"),
        "LAKE_ARTIFACT_CACHE": "false", "LAKE_RESTORE_ARTIFACTS": "false",
        "PYTHONDONTWRITEBYTECODE": "1",
    }
    require(command(["lean", "--githash"], ROOT, env).decode().strip() == LEAN, "unexpected Lean revision")
    return env


def check_source(identity, *, module_quotation):
    commit, tree = (QUOTATION_COMMIT, QUOTATION_TREE) if module_quotation else (COMMIT, TREE)
    require(identity["commit"] == commit and identity["tree"] == tree, "different SDK commit or tree")
    if module_quotation:
        require(not identity.get("symlinks") and identity["sha256"] == QUOTATION_INVENTORY
                and digest(BUILD["canonical"](identity["files"])) == QUOTATION_INVENTORY,
                "different module quotation source inventory")


def emit_fixtures(work, env):
    """Build the compiler in work/source and emit both SDK fixtures with their registry."""
    source = work / "source"
    command(["lake", "build", "noctium", "Noctium.Verification.ExportAudit",
             "Noctium.Verification.GenericStateExportAudit", "Noctium.Verification.NativeRelationJson",
             "Noctium.Verification.ImpactScheduleComparison", "Noctium.Verification.ScalarCircuit",
             "Noctium.Verification.SourceEffects"], source, env)
    command([".lake/build/bin/noctium", "compile", "tests/WitnessSource.lean", "--target", TARGET,
             "--emit", "ledger", "--emit", "witness", "--emit", "control", "--bindings", "typescript",
             "--output", work / "first"], source, env)
    command(["bash", "scripts/proofs/check-sdk-inventory.sh", work, work / "first"], source, env)


def cold_lean(work, *, module_quotation=False):
    require(__debug__, "run with Python assertions enabled")
    require(not any(work.iterdir()), "cold build requires an empty working directory")
    source = work / "source"
    identity = BUILD["archive"](QUOTATION_COMMIT if module_quotation else COMMIT, source)
    check_source(identity, module_quotation=module_quotation)
    for name in ("home", "tmp"):
        (work / name).mkdir()
    env = environment(work)
    require(not (source / ".lake").exists() and not Path(env["LAKE_CACHE_DIR"]).exists(),
            "cold build requires an empty Lake cache")
    emit_fixtures(work, env)
    verify_inventory((work / "sdk-registry.json").read_bytes(), work / "first", work / "ctor")
    return identity


def cold_key_test(work, srs):
    """Compile the locked key test without sharing any target artifacts."""
    source = work / "source"
    (work / "parameters").write_bytes(VERIFY["checked"](srs, SRS))
    target = work / "cargo-target"
    require(not target.exists(), "expected a new Cargo target")
    cargo = Path(subprocess.check_output(["rustup", "which", "--toolchain", "1.100.0", "cargo"],
                                         cwd=source, text=True).strip()).resolve()
    env = environment(work)
    env.update(CARGO_HOME=os.environ.get("CARGO_HOME") or str(Path.home() / ".cargo"),
               CARGO_NET_OFFLINE="true", CARGO_TARGET_DIR=str(target), CARGO_INCREMENTAL="0",
               CARGO_PROFILE_DEV_DEBUG="0", PATH=os.pathsep.join([str(cargo.parent), os.defpath,
                                                                 "/usr/sbin", "/sbin", "/opt/homebrew/bin"]))
    result = command([cargo, "test", "--locked", "--offline", "--jobs", "4", "--manifest-path",
                      "runtime/Cargo.toml", "--no-default-features", "--features", "zkir-321",
                      "--test", "sdk_scalar_key", "--no-run", "--message-format=json"], source, env)
    outputs = [event["executable"] for event in map(json.loads, result.splitlines())
               if event.get("reason") == "compiler-artifact" and event["target"]["name"] == "sdk_scalar_key"
               and event.get("executable") and event["fresh"] is False]
    require(len(outputs) == 1 and Path(outputs[0]).resolve().is_relative_to(target),
            "expected one newly compiled K7 test")
    return Path(outputs[0])


def check_key(work, binary):
    source = work / "source"
    env = environment(work)
    env.update(NOCTIUM_AGGREGATE_ARGUMENT_ARTIFACTS=str(work / "first"),
               NOCTIUM_PAIR_WITNESS_PROOF_SRS=str(work / "parameters"))
    case = "emitted_scalar_key_matches_both_retained_states"
    result = command([binary, "--ignored", "--exact", case, "--color", "never", "--format", "pretty"],
                     source / "runtime", env).decode().splitlines()
    require(f"test {case} ... ok" in result and any(
        line.startswith("test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured;") for line in result),
        "missing cold verifier regeneration")
    VERIFY["checked"](work / "parameters", SRS)
    test = source / "runtime/tests/sdk_scalar_key.rs"
    pins = re.findall(r'^const VERIFIER_SHA: &str = "([0-9a-f]{64})";$', test.read_text(), re.MULTILINE)
    require(len(pins) == 1, "missing verifier pin in the checked Rust case")
    return {"test": case, "parametersSha256": SRS, "statesReconstructed": 2,
            "verifierKeySha256": pins[0], "testSourceSha256": BUILD["sha"](test),
            "stateSha256": {state: BUILD["sha"](source / f"tests/witness62-public/states/321-{state}.bin")
                            for state in ("deploy", "call")},
            "cargoLockSha256": BUILD["sha"](source / "runtime/Cargo.lock")}


def rebuild_profile(work):
    source = work / "source"
    env = environment(work)
    checker = [sys.executable, "-B", "scripts/proofs/check-sdk-scalar.py"]
    command([*checker, "--snapshot", work / "sources.json"], source, env)
    command(["lake", "build", "Noctium.Witness.Semantics", "Noctium.Verification.ImpactDecimal",
             "Noctium.Verification.NativeState", "Noctium.TypeScriptBinding"], source, env)
    command(["bash", "scripts/proofs/check-sdk-native.sh", work, work / "first"], source, env)
    imports = dict(env, LEAN_PATH=os.pathsep.join([str(work / "imports"),
                                                 str(source / ".lake/build/lib/lean")]))
    lean = ["lean", "-DElab.async=false", "-DwarningAsError=true"]
    for suffix in ("Policy", "Source", "Verification", "Bridge", "Operation",
                   "Reconstruction", "Control", "ABI"):
        module = "proofs/SDKScalar" + suffix
        command([*lean, "-o", work / "imports" / (module + ".olean"), module + ".lean"], source, imports)
    # Recompute the TypeScript directly from the Impact plan and witness control.
    command([*lean, "--run", "scripts/proofs/SDKScalarABI.lean", work / "first"], source, imports)
    prefix = "Noctium.SDKScalarVerification."
    axioms = ["propext", "Classical.choice", "Quot.sound"]
    exports = {
        "model": ("Policy", ["Noctium.Verification.FunctionalObligation", "Noctium.Verification.PrivacyObligation",
                             prefix + "policy", "Noctium.Contract.name", "Noctium.Entrypoint.name", *axioms]),
        "proofs": ("Verification", [prefix + "functional", prefix + "privacy"]),
        "native-model": ("Bridge", [prefix + "Soundness", prefix + "Completeness", *axioms]),
        "native-proofs": ("Operation", [prefix + "soundness", prefix + "completeness"]),
    }
    for name, (module, roots) in exports.items():
        raw = command(["leanexport", "proofs.SDKScalar" + module, "--", *roots], source, imports)
        (work / (name + ".ndjson")).write_bytes(raw)
    command([*checker, work, work / "report"], source, env)


def check_module_quotation(work):
    """Exercise the closed module path separately from the SDK witness fixtures."""
    output = command(["bash", "tests/modules/positive-coverage.sh"], work / "source", environment(work))
    lines = [line for line in output.splitlines() if line.startswith(b"ModuleLedger checked ")]
    require(lines == [QUOTATION_RESULT] and output.endswith(QUOTATION_RESULT + b"\n"),
            "missing or changed ModuleLedger source coverage")
    return {"contract": "ModuleLedger", "sourceRoles": [0, 6, 8], "modelSourceRoles": 8,
            "scopedSourceRoles": 0, "operations": 4, "ledgerFilesCompared": 9,
            "nativeVerification": False, "deployedVerification": False}


def compare(work, earlier, identity, *, module_quotation=False):
    """Recheck earlier and regenerated reports against the verifier's pins."""
    check_source(identity, module_quotation=module_quotation)
    extra = {"moduleQuotation": check_module_quotation(work)} if module_quotation else {}
    source = work / "source"
    for name, pin in identity["files"].items():
        path = source / name
        require(path.is_file() and not path.is_symlink() and BUILD["sha"](path) == pin,
                f"source changed during build: {name}")
    old = VERIFY["checked"](earlier / "sdk-registry.json", SDK["registry_pin"])
    fresh = VERIFY["checked"](work / "sdk-registry.json", SDK["registry_pin"])
    require(fresh == old, "different registry")
    files = verify_inventory(fresh, work / "first", work / "ctor")
    profile = VERIFY["verify"](OP, earlier, source)
    require(profile == VERIFY["verify"](OP, work / "report", source), "different proof profile")
    regenerated = reviewed_reports(work / "report")
    require(regenerated == reviewed_reports(earlier), "different proof report bytes")
    reports = {name: digest(data) for name, data in regenerated.items()}
    # Join only the replayed part of the edition. The separate boundary and
    # processor runs have their own evidence and earn no fresh credit here.
    edition = runpy.run_path(str(HERE / "check-sdk-scalar-edition.py"))
    raw = VERIFY["checked"](source / edition["RECORD"].relative_to(ROOT), edition["RECORD_PIN"])
    record = json.loads(raw)
    require(record["operation"] == OP and record["registrySha256"] == digest(fresh)
            and record["profileSha256"] == reports["proof-profile.json"], "different SDK edition")
    for path, pin in record["sourceSha256"].items():
        VERIFY["checked"](source / path, pin)
    for path, pin in record["artifacts"]["sha256"].items():
        require(files["WitnessSource/" + path] == pin, "different ScalarWitness artifact")
    exports = {name: BUILD["sha"](work / (name + ".ndjson")) for name in
               ("model", "proofs", "native-model", "native-proofs")}
    roles = {role["role"]: role["provenance"] for role in profile["roles"]}
    require(roles.keys() == record["proofs"].keys(), "different SDK roles")
    for role, pins in record["proofs"].items():
        prefix = "native-" if role.startswith("native-") else ""
        require(all(roles[role][name] == value for name, value in pins.items())
                and exports[prefix + "model"] == pins["modelSha256"]
                and exports[prefix + "proofs"] == pins["proofExportSha256"], f"different {role} export")
    return {"schemaVersion": 1, "scope": "local-sdk-cold-rebuild", "releaseApproved": False,
            "operation": OP, "commit": identity["commit"], "tree": identity["tree"], "leanRevision": LEAN,
            "sourceInventorySha256": identity["sha256"], "registrySha256": digest(fresh),
            "editionSha256": digest(raw), "emissionSha256": files, "reportSha256": reports,
            "exportSha256": exports, "proofRoles": list(roles), **extra}


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("report", type=Path, help="earlier SDK replay directory")
    parser.add_argument("--module-quotation", action="store_true",
                        help="rebuild fixed tree 02f45eba and check the generated ModuleLedger source roles")
    parser.add_argument("--srs", type=Path, help="also regenerate K7 key and reconstruct both states offline")
    args = parser.parse_args()
    try:
        reviewed_reports(args.report)
        VERIFY["checked"](args.report / "sdk-registry.json", SDK["registry_pin"])
        if args.srs:
            VERIFY["checked"](args.srs, SRS)
        base = ROOT / "build/experiments"
        base.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=base, prefix="sdk-cold.") as directory:
            work = Path(directory)
            identity = cold_lean(work, module_quotation=args.module_quotation)
            rebuild_profile(work)
            key = check_key(work, cold_key_test(work, args.srs)) if args.srs else None
            result = compare(work, args.report, identity, module_quotation=args.module_quotation)
            result["keyRegeneration"] = key
        print(json.dumps(result, sort_keys=True, indent=2))
    except (AssertionError, OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
