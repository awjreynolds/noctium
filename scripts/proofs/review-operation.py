#!/usr/bin/env python3
"""Pack the public evidence for one operation, or review such a bundle offline.

`review` rebuilds the evidence from this checkout and prints what each theorem covers. It
prints only values from the checkout. It never repeats text from a file it refuses.
"""

import argparse
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
EDITS = runpy.run_path(str(ROOT / "tests/operation-policy/edits.py"))
CORPUS, require, sha = EDITS["CORPUS"], EDITS["require"], EDITS["sha"]
MAX_BYTES = 32 * 1024 * 1024
MISSING = "missing. This bundle has no deployment record."
SOURCE = "the Lean source. It says nothing about the compiled files"
NATIVE = "the Lean model of the decoded ZKIR and Impact program"
STATEMENTS = """
open Lean Elab Command in
run_cmd do
  for name in [{names}] do
    let env ← getEnv
    let some index := env.getModuleIdxFor? name | throwError "no module: {{name}}"
    let module := env.header.moduleNames[index]!
    let some ranges ← findDeclarationRanges? name | throwError "no source range: {{name}}"
    let statement ← liftCoreM <| Meta.MetaM.run' <| PrettyPrinter.ppSignature name
    IO.println <| Json.compress <| .mkObj [("declaration", toJson name.toString),
      ("source", toJson (module.toString.replace "." "/" ++ ".lean")),
      ("line", toJson ranges.range.pos.line), ("statement", toJson statement.fmt.pretty)]
"""


def claim_digests(record):
    material = record["material"]
    return material["callCircuitSha256"], material["planSha256"]


def check_claim(record):
    checker = runpy.run_path(str(ROOT / "tests/check-private-claim-current.py"))
    ledger = checker["read"](checker["LEDGER"], checker["LEDGER_PIN"])
    checker["check"](record, ledger, checker["read"](checker["HISTORICAL"]))
    deploy, call = record["audit"]["observations"]
    return [
        f"contract address {record['audit']['address']}",
        f"deployed at height {deploy['height']}, called at height {call['height']}",
        f"verifier key sha256 {record['material']['verifierKeySha256']}",
    ]


def mint_digests(record):
    mint = next(row for row in record["funded"]["operations"] if row["entrypoint"] == "mint")
    return mint["circuitSha256"], mint["impactSha256"]


def check_mint(record):
    checker = runpy.run_path(str(HERE / "check-funded-mint-evidence-join.py"))
    checker["verify"](record)
    deployment = next(row for row in record["funded"]["deployments"] if row["entrypoint"] == "mint")
    return [
        f"contract address {deployment['contractAddress']}",
        f"compiled from revision {record['funded']['compilerRevision']}",
        f"verifier key sha256 {deployment['verifierSha256']}",
    ]


# `digests` names the ZKIR and Impact files a deployment record covers. `check` is its checker.
DEPLOYMENTS = {
    "claim": {
        "record": "tests/private-claim-current.json",
        "digests": claim_digests,
        "check": check_claim,
    },
    "mint": {
        "record": "docs/development/mint-replays-2026-12-18.json",
        "digests": mint_digests,
        "check": check_mint,
    },
}


def committed_record(operation):
    path = ROOT / EDITS["OPERATIONS"][operation]["record"]
    return CORPUS["strict_json"](path.read_bytes(), "record")


def pack(operation, bundle):
    """Compile the operation and collect its public records."""
    policy, record = EDITS["OPERATIONS"][operation], committed_record(operation)
    bundle.mkdir(parents=True)
    emits = [word for kind in policy["emit"] for word in ("--emit", kind)]
    with tempfile.TemporaryDirectory(prefix="review-pack-", dir=scratch_base()) as directory:
        output = Path(directory) / "emitted"
        script = 'source scripts/noctium-dev-env.sh && exec lake exe noctium "$@"'
        command = ["bash", "-c", script, "noctium", "compile", policy["source"], *emits]
        result = subprocess.run(
            [*command, "--target", EDITS["PROFILE"], "--output", str(output)],
            cwd=ROOT,
            capture_output=True,
            text=True,
            timeout=1800,
        )
        require(result.returncode == 0, f"the operation does not compile: {result.stderr[-2000:]}")
        for name in record["artifactSha256"]:
            shutil.copy(output / name, bundle)
    shutil.copy(ROOT / policy["record"], bundle / "policy.json")
    shutil.copy(ROOT / DEPLOYMENTS[operation]["record"], bundle / "deployment.json")
    files = read_bundle(operation, bundle)
    check_bundle(operation, files)
    print(f"packed {len(files)} public files")


def read_bundle(operation, bundle):
    """Read exactly the expected public files. A bundle may omit only the deployment record."""
    required = {"policy.json", *committed_record(operation)["artifactSha256"]}
    paths = {path.name: path for path in bundle.iterdir()}
    require(required <= paths.keys(), f"missing files: {', '.join(sorted(required - set(paths)))}")
    extra = paths.keys() - required - {"deployment.json"}
    require(not extra, f"{len(extra)} unexpected files. Remove everything outside the public set")
    for name, path in paths.items():
        require(path.is_file() and not path.is_symlink(), f"{name} is not a regular file")
        require(path.stat().st_size <= MAX_BYTES, f"{name} is too large")
    return {name: path.read_bytes() for name, path in paths.items()}


def parse(name, data):
    try:
        return CORPUS["strict_json"](data, name)
    except (ValueError, RecursionError):
        raise ValueError(f"{name} is not strict JSON") from None


def check_policy(operation, data):
    """Compare the bundled record with the committed one, and name what differs."""
    committed, bundled = committed_record(operation), parse("policy.json", data)
    shape = "policy.json has fields outside the policy record"
    try:
        unknown = EDITS["indexed"](bundled).keys() - EDITS["indexed"](committed).keys()
    except (KeyError, TypeError, AttributeError):
        raise ValueError(shape) from None
    require(not unknown, shape)
    groups = EDITS["changed_fields"](committed, bundled)
    changed = [name for names in groups.values() for name in names]
    require(not changed, f"policy.json differs from the checkout: {', '.join(changed)}")
    return committed


def check_deployment(operation, data, artifacts):
    """Refuse a receipt for other artifacts, then run the operation's own evidence checker."""
    deployment = DEPLOYMENTS[operation]
    record = parse("deployment.json", data)
    zkir, impact = artifact_names(operation)
    try:
        digests = deployment["digests"](record)
    except (KeyError, TypeError, StopIteration):
        raise ValueError("stale receipt: deployment.json names no current artifacts") from None
    require(
        digests == (artifacts[zkir], artifacts[impact]),
        "stale receipt: deployment.json covers other artifacts",
    )
    try:
        return deployment["check"](record)
    except (LookupError, RuntimeError, TypeError, ValueError):
        reason = "deployment.json fails its evidence check"
    raise ValueError(reason)


def artifact_names(operation):
    prefix = EDITS["OPERATIONS"][operation]["prefix"]
    return f"{prefix}.zkir", f"{prefix}.impact.json"


def check_bundle(operation, files):
    """Check everything which needs no Lean run."""
    record = check_policy(operation, files["policy.json"])
    EDITS["validate"](record, EDITS["OPERATIONS"][operation])
    for name, digest in record["artifactSha256"].items():
        require(sha(files[name]) == digest, f"{name} differs from the policy record")
    if "deployment.json" not in files:
        return record, None
    return record, check_deployment(operation, files["deployment.json"], record["artifactSha256"])


def scratch_base():
    base = ROOT / "build/experiments"
    base.mkdir(parents=True, exist_ok=True)
    return base


def rebuild(operation, record):
    """Recompile the sources, compare every identity, and replay the proofs in an empty kernel."""
    names = EDITS["roots"](record)
    with tempfile.TemporaryDirectory(prefix="review-", dir=scratch_base()) as directory:
        replay = EDITS["Replay"](operation, Path(directory))
        replay.check_record()
        work = Path(directory) / "baseline"
        env = CORPUS["with_path"](work / "oleans", replay.env)
        model = work / "model.ndjson"
        anchors = [CORPUS["anchor"](name) for name in names]
        CORPUS["export"]("FrozenStatements", anchors, model, CORPUS["with_path"](work, env))
        pairs = [(name, name) for name in names]
        rows = CORPUS["replay"](work, model, replay.modules, pairs, env)
        for name, row in zip(names, rows, strict=True):
            require("error" not in row, f"the empty kernel rejected {name}: {row.get('error')}")
        print(f"empty kernel accepted {len(names)} theorems")
        imports = "".join(f"import {module}\n" for module in replay.modules)
        source = imports + STATEMENTS.format(names=", ".join(f"``{name}" for name in names))
        output = CORPUS["compile_module"](work, "Statements", source, env)
    return {row["declaration"]: row for row in map(json.loads, output.splitlines())}


def show(title, items):
    print(f"{title}:")
    for item in items:
        print(f"  - {item}")


def report(operation, record, statements, deployment):
    zkir, impact = (record["artifactSha256"][name] for name in artifact_names(operation))
    print(f"\nOperation {record['operation']}. {record['scope']['intendedBehaviour']}")
    print(f"Compiled from {EDITS['OPERATIONS'][operation]['source']} for {EDITS['PROFILE']}")
    for row in record["evidence"]["roots"]:
        found = statements[row["declaration"]]
        print(f"\nProperty ({row['channel']}, {row['kind']})")
        print(f"  covers {NATIVE if '.native-' in row['channel'] else SOURCE}")
        print(f"  declared in {found['source']}:{found['line']}")
        print("  " + found["statement"].replace("\n", "\n  "))
        print(f"  proposition sha256 {row['propositionSha256']}")
        print(f"  axioms {', '.join(row['axioms']) or 'none'}")
        print(f"  compiled operation: ZKIR sha256 {zkir}")
        print(f"  compiled operation: Impact sha256 {impact}")
        print("  admitted inputs, exclusions and remaining assumptions: listed below")
        print(f"  deployment evidence: {'listed below' if deployment else MISSING}")
    print()
    show("Admitted inputs", record["scope"]["admittedInputs"])
    show("Excluded, not proved by any property", record["scope"]["exclusions"])
    show("Remaining assumptions", record["assumptions"])
    show("Open questions", record["openQuestions"])
    show(
        "Separate checks, not run here",
        [row["command"] for row in record["evidence"]["separateChecks"]],
    )
    show("Deployment evidence, development network only", deployment or [MISSING])
    print("\nThe policy record is an unapproved candidate. No independent person has reviewed it.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=["pack", "review"])
    parser.add_argument("operation", choices=DEPLOYMENTS)
    parser.add_argument("bundle", type=Path)
    args = parser.parse_args()
    try:
        if args.command == "pack":
            require(not args.bundle.exists(), "the bundle directory already exists")
            pack(args.operation, args.bundle)
            return
        record, deployment = check_bundle(args.operation, read_bundle(args.operation, args.bundle))
        report(args.operation, record, rebuild(args.operation, record), deployment)
        print("REVIEW PASSED. This is not a release approval.")
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(f"REVIEW FAILED. {error}")


if __name__ == "__main__":
    main()
