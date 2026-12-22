#!/usr/bin/env python3
"""Compare ScalarWitness outputs measured by a macOS builder and a hosted Linux builder.

Each builder hashes the files it produced and writes its own record. The comparison
requires equal outputs first, then checks them against the reviewed pins. A record is
an unsigned statement by its builder. One owner controls both builders.
"""
import argparse
import json
import os
from pathlib import Path
import platform
import re
import runpy
import subprocess
import sys
import tempfile
import uuid

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
COLD = runpy.run_path(str(HERE / "rebuild-sdk-scalar.py"))
EDITION = runpy.run_path(str(HERE / "check-sdk-scalar-edition.py"))
DEPLOYED = runpy.run_path(str(HERE / "check-sdk-scalar-deployed-identity.py"))
VERIFY, SDK, OP = COLD["VERIFY"], COLD["SDK"], COLD["OP"]
require, digest, strict_json = COLD["require"], COLD["digest"], SDK["ART"]["strict_json"]
SCOPE = "sdk-scalar-builder-record"
LIMIT = 2**20
KEYS_MANIFEST = "tests/witness62-public/bundles/321-scalar.manifest.json"
KEYS_MANIFEST_PIN = "52113e39b976811573b9c5844fbd456ffec5a0866673613b5da960524a7992fe"
ZKIR = "tests/fixtures/checkpoint-artifact/native-zkir.json"
INPUTS = {"source": DEPLOYED["SOURCE"], "targetProfile": COLD["TARGET"], "cargoLock": DEPLOYED["LOCK"]}
# Compiler outputs, then native keys, then audit reports.
COMPILED = {
    "circuit": OP + ".zkir", "impactPlan": OP + ".impact.json", "manifest": "noctium.json",
    "witnessBinding": OP + ".witness.json", "witnessControl": OP + ".witness.control.json",
    "typescriptBinding": f"bindings/typescript/{OP}.ts",
}
KEYS = {"proverKey": "keys/entrypoint.prover", "verifierKey": "keys/entrypoint.verifier"}
REPORTS = {"operationRegistry": "sdk-registry.json", "proofReportJson": "proof-profile.json",
           "proofReportMarkdown": "proof-profile.md"}
OUTPUTS = (*COMPILED, *KEYS, *REPORTS)
RUN_FIELDS = {
    "local": {"provider", "runId"},
    "github-actions": {"provider", "repository", "workflow", "job", "runId", "attempt", "runnerImage"},
}
# Each supported builder and the native host its ZKIR compiler must report.
BUILDERS = {("local", "Darwin", "arm64"): "darwin-arm64",
            ("github-actions", "Linux", "x86_64"): "linux-x64"}
TOOLS = {"lean", "leanRevision", "python", "zkirBinarySha256", "zkirCargoLockSha256",
         "zkirHost", "zkirRevision", "zkirRust"}


def reviewed_pins():
    """Collect reviewed digests from their existing owners in this checkout."""
    edition = json.loads(VERIFY["checked"](EDITION["CURRENT_RECORD"], EDITION["CURRENT_RECORD_PIN"]))
    keys = json.loads(VERIFY["checked"](ROOT / KEYS_MANIFEST, KEYS_MANIFEST_PIN))
    prover = [row["sha256"] for row in keys["entries"] if row["role"] == "proverKey"]
    require(len(prover) == 1, "missing reviewed prover key")
    report, markdown = VERIFY["PINS"][OP]
    inputs = {name: DEPLOYED["PINS"][path] for name, path in INPUTS.items()}
    outputs = {name: edition["artifacts"]["sha256"][path] for name, path in COMPILED.items()}
    return {"inputs": {**inputs, "parameters": COLD["SRS"]},
            "outputs": {**outputs, "proverKey": prover[0], "verifierKey": DEPLOYED["VERIFIER"],
                        "operationRegistry": SDK["registry_pin"], "proofReportJson": report,
                        "proofReportMarkdown": markdown}}


def measure(path):
    require(path.is_file() and not path.is_symlink(), f"expected a regular file at {path}")
    with path.open("rb") as stream:
        data = stream.read(LIMIT + 1)
    require(0 < len(data) <= LIMIT, f"empty or oversized output {path}")
    return {"bytes": len(data), "sha256": digest(data)}


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def checkout():
    require(not git("status", "--porcelain", "--untracked-files=no"),
            "tracked files differ from the commit, record a clean checkout")
    return {"commit": git("rev-parse", "HEAD"), "tree": git("rev-parse", "HEAD^{tree}")}


def run_identity(env, commit):
    if env.get("GITHUB_ACTIONS") != "true":
        return {"provider": "local", "runId": str(uuid.uuid4())}
    require(env["RUNNER_ENVIRONMENT"] == "github-hosted", "expected a GitHub-hosted runner")
    require(env["GITHUB_SHA"] == commit, "checkout differs from the dispatched revision")
    return {"provider": "github-actions", "repository": env["GITHUB_REPOSITORY"],
            "workflow": env["GITHUB_WORKFLOW"], "job": env["GITHUB_JOB"], "runId": env["GITHUB_RUN_ID"],
            "attempt": env["GITHUB_RUN_ATTEMPT"], "runnerImage": f"{env['ImageOS']}-{env['ImageVersion']}"}


def toolchain(zkir):
    build = strict_json((zkir / "build-manifest.json").read_bytes(), "build-manifest.json")
    binary = zkir / "bin/zkir"
    require(digest(binary.read_bytes()) == build["binarySha256"], "ZKIR compiler differs from its build manifest")

    def lean(flag):
        return subprocess.check_output(["lean", flag], cwd=ROOT, text=True).strip()

    return {"lean": lean("--version"), "leanRevision": lean("--githash"), "python": platform.python_version(),
            "zkirBinarySha256": build["binarySha256"], "zkirCargoLockSha256": build["cargoLockSha256"],
            "zkirHost": build["host"], "zkirRevision": build["revision"], "zkirRust": build["rust"]}


def record(args, identity, source=ROOT):
    """Hash this builder's files. Pins are left to the comparison."""
    outputs = {name: measure(root / path) for root, files in (
        (args.compiled, COMPILED), (args.fixture, KEYS), (args.report, REPORTS)) for name, path in files.items()}
    require(measure(args.fixture / "circuit/entrypoint.zkir") == outputs["circuit"],
            "native keys belong to another circuit")
    inputs = {name: measure(source / path)["sha256"] for name, path in INPUTS.items()}
    return {
        "schemaVersion": 1, "scope": SCOPE, "operation": OP, "releaseApproved": False,
        "source": identity,
        "builder": {"run": run_identity(os.environ, identity["commit"]), "toolchain": toolchain(args.zkir),
                    "platform": {"system": platform.system(), "release": platform.release(),
                                 "machine": platform.machine()}},
        "inputs": {**inputs, "parameters": measure(args.srs)["sha256"]}, "outputs": outputs,
    }


def build(args):
    """Build the clean HEAD tree with empty Lake caches, then record its outputs."""
    require(platform.system() == "Darwin" and os.environ.get("GITHUB_ACTIONS") != "true",
            "the local builder runs on macOS")
    revision = checkout()
    zkir = args.zkir.resolve(strict=True)
    srs = VERIFY["checked"](args.srs, COLD["SRS"])
    base = ROOT / "build/experiments"
    base.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=base, prefix="sdk-builder.") as directory:
        work = Path(directory)
        source, fixture, parameters = work / "source", work / "fixture", work / "parameters"
        identity = COLD["BUILD"]["archive"](revision["commit"], source)
        require(identity["tree"] == revision["tree"], "different source tree")
        for path in (work / "home", work / "tmp", parameters, fixture / "circuit", fixture / "keys"):
            path.mkdir(parents=True)
        env = COLD["environment"](work)
        COLD["emit_fixtures"](work, env)
        COLD["rebuild_profile"](work)
        circuit = fixture / "circuit/entrypoint.zkir"
        circuit.write_bytes((work / "first" / COMPILED["circuit"]).read_bytes())
        srs_file = parameters / "bls_midnight_2p7"
        srs_file.write_bytes(srs)
        COLD["command"]([zkir / "bin/zkir", "compile", circuit, *(fixture / path for path in KEYS.values())],
                        source, dict(env, MIDNIGHT_PP=str(parameters), MIDNIGHT_PARAM_SOURCE="file:///unavailable/"))
        (work / "report/sdk-registry.json").write_bytes((work / "sdk-registry.json").read_bytes())
        return record(argparse.Namespace(compiled=work / "first", fixture=fixture, report=work / "report",
                                         zkir=zkir, srs=srs_file), revision, source)


def fields(value, expected, context):
    require(isinstance(value, dict), f"{context}: expected an object")
    missing, extra = sorted(set(expected) - value.keys()), sorted(value.keys() - set(expected))
    require(not missing and not extra, f"{context}: missing {missing}, extra {extra}")


def hexadecimal(value, length, context):
    require(isinstance(value, str) and re.fullmatch(f"[0-9a-f]{{{length}}}", value), f"{context}: invalid digest")


def check_builder(builder, context):
    fields(builder, {"run", "platform", "toolchain"}, context)
    run, host, tools = builder["run"], builder["platform"], builder["toolchain"]
    require(isinstance(run, dict) and run.get("provider") in RUN_FIELDS, f"{context}: unknown run provider")
    fields(run, RUN_FIELDS[run["provider"]], context + " run")
    fields(host, {"system", "release", "machine"}, context + " platform")
    fields(tools, TOOLS, context + " toolchain")
    require(all(isinstance(value, str) and value for part in (run, host, tools) for value in part.values()),
            f"{context}: empty builder identity")
    native = BUILDERS.get((run["provider"], host["system"], host["machine"]))
    require(native is not None and tools["zkirHost"] == native, f"{context}: unsupported builder platform")
    hexadecimal(tools["zkirBinarySha256"], 64, context + " ZKIR compiler")
    reviewed = json.loads((ROOT / ZKIR).read_bytes())
    require(tools["leanRevision"] == COLD["LEAN"] and COLD["LEAN"] in tools["lean"], f"{context}: different Lean")
    require((tools["zkirRevision"], tools["zkirRust"], tools["zkirCargoLockSha256"])
            == (reviewed["revision"], reviewed["rust"], reviewed["cargoLockSha256"]), f"{context}: different ZKIR")


def check_record(value, context):
    fields(value, {"schemaVersion", "scope", "operation", "releaseApproved", "source", "builder",
                   "inputs", "outputs"}, context)
    require(type(value["schemaVersion"]) is int and value["schemaVersion"] == 1 and value["scope"] == SCOPE
            and value["operation"] == OP and value["releaseApproved"] is False, f"{context}: unexpected record")
    fields(value["source"], {"commit", "tree"}, context + " source")
    for name, revision in value["source"].items():
        hexadecimal(revision, 40, f"{context} {name}")
    fields(value["inputs"], {*INPUTS, "parameters"}, context + " inputs")
    fields(value["outputs"], OUTPUTS, context + " outputs")
    for name, pin in value["inputs"].items():
        hexadecimal(pin, 64, f"{context} {name}")
    for name, output in value["outputs"].items():
        fields(output, {"bytes", "sha256"}, f"{context} {name}")
        require(type(output["bytes"]) is int and 0 < output["bytes"] <= LIMIT, f"{context} {name}: invalid size")
        hexadecimal(output["sha256"], 64, f"{context} {name}")
    check_builder(value["builder"], context + " builder")


def compare(left, right, pins):
    """Require two complete records from different builders with equal, reviewed outputs."""
    for value, context in ((left, "first record"), (right, "second record")):
        check_record(value, context)
    providers = {value["builder"]["run"]["provider"] for value in (left, right)}
    require(providers == RUN_FIELDS.keys(), "both records come from the same builder")
    require(left["builder"]["toolchain"]["zkirBinarySha256"] != right["builder"]["toolchain"]["zkirBinarySha256"],
            "both builders used the same native binary")
    require(left["source"] == right["source"], "different source revisions")
    for group in ("inputs", "outputs"):
        changed = sorted(name for name in left[group] if left[group][name] != right[group][name])
        require(not changed, f"builders disagree on {group}: {', '.join(changed)}")
    measured = {"inputs": left["inputs"],
                "outputs": {name: output["sha256"] for name, output in left["outputs"].items()}}
    for group, values in measured.items():
        altered = sorted(name for name in values if values[name] != pins[group][name])
        require(not altered, f"matching {group} differ from reviewed pins: {', '.join(altered)}")
    return {
        "schemaVersion": 1, "scope": "sdk-scalar-builder-comparison", "operation": OP, "releaseApproved": False,
        "source": left["source"], "inputs": left["inputs"], "outputs": left["outputs"],
        "matchedInputs": len(left["inputs"]), "matchedOutputs": len(left["outputs"]),
        "builders": sorted((left["builder"], right["builder"]), key=lambda item: item["run"]["provider"]),
        "independence": {"differentHosts": True, "differentOperatingSystems": True, "sameOwner": True,
                         "recordsSigned": False},
    }


def compare_files(args):
    raw = [path.read_bytes() for path in (args.first, args.second)]
    result = compare(*(strict_json(data, str(path)) for data, path in zip(raw, (args.first, args.second))),
                     reviewed_pins())
    source = result["source"]
    require(git("rev-parse", source["commit"] + "^{tree}") == source["tree"], "tree does not belong to the commit")
    return {**result, "recordSha256": sorted(map(digest, raw))}


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    commands = parser.add_subparsers(dest="command", required=True)
    measured = commands.add_parser("record", help="hash files already produced from this checkout")
    for name in ("compiled", "fixture", "report"):
        measured.add_argument("--" + name, type=Path, required=True)
    local = commands.add_parser("build", help="build HEAD on macOS and hash the result")
    for command in (measured, local):
        command.add_argument("--zkir", type=Path, required=True, help="bootstrap-native.mjs output directory")
        command.add_argument("--srs", type=Path, required=True, help="official K7 parameters")
    joined = commands.add_parser("compare", help="compare one macOS and one hosted Linux record")
    joined.add_argument("first", type=Path)
    joined.add_argument("second", type=Path)
    args = parser.parse_args()
    try:
        require(__debug__, "run with Python assertions enabled")
        if args.command == "compare":
            result = compare_files(args)
        else:
            result = build(args) if args.command == "build" else record(args, checkout())
    except (AssertionError, OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as error:
        print(f"ScalarWitness builder check failed: {error!r}", file=sys.stderr)
        return 1
    print(json.dumps(result, sort_keys=True, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
