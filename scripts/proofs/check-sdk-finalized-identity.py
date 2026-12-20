#!/usr/bin/env python3
"""Verify the retained ConstructorPreflight deploy and inspect identities offline.

The three reports record separate runs on disposable Ledger 9 nodes. The
pinned deployment report and existing replay validators connect their states
to the fixture deploy actions and verifier. This check does not authenticate
a current chain, regenerate a verifier, or qualify a deployment for release.
"""
import argparse
import json
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FINALITY = runpy.run_path(str(HERE / "replay-sdk-initializer-finality.py"))
BUILDER = FINALITY["BUILDER"]
REGISTRY = BUILDER["REGISTRY"]
ART = BUILDER["ART"]
require, digest = BUILDER["require"], BUILDER["digest"]

INIT_OP = "ConstructorPreflight.constructor"
INSPECT_OP = "ConstructorPreflight.inspect"
DEPLOYMENT_REPORT = "sdk-initializer-deployment.json"
FINALITY_REPORTS = {
    "sdk-initializer-finality.json":
        ("842ed0c95e24887103d156d1ebff17088c054503dd2c50fce668998781d31399", INIT_OP, False),
    "sdk-inspection-finality.json":
        ("3075d31309a7c2c6d7542d5e1bd9b858affa9eb4c8ebd705fd4ea1c3c31f12f4", INSPECT_OP, False),
    "sdk-generated-inspection-finality.json":
        ("b9ebcff443295b5177b694e16b57103686065e8b0bfe02d0da775d5f0321e7cd", INSPECT_OP, True),
}
INSPECT_FILES = {
    "binding": f"bindings/typescript/{INSPECT_OP}.ts",
    "plan": f"{INSPECT_OP}.impact.json",
    "zkir": f"{INSPECT_OP}.zkir",
}


def pinned_json(directory, filename, pin):
    _, raw = ART["safe_artifact"](directory, filename, "finalized_identity")
    measured = digest(raw)
    require(measured == pin, f"changed finalized identity evidence {filename}")
    return ART["strict_json"](raw, filename), measured


def deployment_identity(sample, index, target, registry_sha256):
    init, inspect = index[INIT_OP], index[INSPECT_OP]
    artifacts = sample["artifactSha256"]
    init_artifacts = {name: sha for name, sha in artifacts.items() if name != INSPECT_FILES["zkir"]}
    require(type(sample["schemaVersion"]) is int and sample["schemaVersion"] == 1
            and sample["operation"] == init["operation"] == INIT_OP
            and inspect["operation"] == INSPECT_OP
            and init["declaration"] == inspect["declaration"] == BUILDER["CONTRACT"]
            and init["kind"] == "constructor" and inspect["kind"] == "entrypoint"
            and type(inspect["index"]) is int and inspect["index"] == 0
            and sample["releaseCredit"] is False
            and sample["registrySha256"] == registry_sha256 == REGISTRY["registry_pin"]
            and sample["targetProfile"] == {key: target[key] for key in ("name", "sha256")}
            and target["sha256"] == REGISTRY["target_pin"]
            and sample["constructorSchemaSha256"] == init["schemaSha256"]
            and all(inspect[key] == name for key, name in INSPECT_FILES.items())
            and set(artifacts) == {"noctium.json", *INSPECT_FILES.values()}
            and artifacts == inspect["artifactSha256"]
            and init_artifacts == init["artifactSha256"],
            "wrong finalized constructor or inspection artifact identity")
    require(sample["rustReplay"] == {
        "test": "assembly::tests::constructor_deployment_bytes_match_both_targets",
        "k": 7,
        "srsSha256": BUILDER["K7_SRS"],
        "inspectVerifierSha256": BUILDER["INSPECT_VERIFIER"],
    }, "wrong finalized inspection verifier identity")
    return {INIT_OP: init_artifacts, INSPECT_OP: artifacts}


def action_identity(actions):
    cases = actions["cases"]
    seeds = [str(seed) for seed in BUILDER["SEEDS"]]
    require([case["seedValue"] for case in cases] == seeds, "wrong finalized deploy seeds")
    for case in cases:
        address = case["contractAddress"]
        require(address == case["taggedDeploySha256"]
                and isinstance(address, str) and re.fullmatch(r"[0-9a-f]{64}", address)
                and type(case["taggedDeployBytes"]) is int and case["taggedDeployBytes"] > 0,
                "wrong finalized deploy action identity")
    corpus = digest(b"".join(bytes.fromhex(case["contractAddress"]) for case in cases))
    require(corpus == actions["addressCorpusSha256"] == BUILDER["ADDRESS_CORPUS"],
            "wrong finalized deploy action corpus")
    return cases


def check(index, target, registry_sha256, *, root=ROOT):
    """Join coverage rows to the retained fixture on the pinned development genesis."""
    evidence = root / "docs/development"
    sample, deployment_sha = pinned_json(evidence, DEPLOYMENT_REPORT, FINALITY["DEPLOYMENT_PIN"])
    artifacts = deployment_identity(sample, index, target, registry_sha256)
    cases = action_identity(sample["taggedDeployActions"])
    proofs = {}
    by_operation = {
        op: {"artifactSha256": pins, "finalityReportSha256": {}, "seeds": [row["seedValue"] for row in cases]}
        for op, pins in artifacts.items()
    }
    for filename, (pin, operation, generated) in FINALITY_REPORTS.items():
        report, report_sha = pinned_json(evidence, filename, pin)
        FINALITY["validate"](report, inspect=operation == INSPECT_OP, generated=generated)
        require(report["operation"] == operation and report["deploymentEvidenceSha256"] == deployment_sha,
                "crossed finalized operation or deployment evidence")
        for case, entry in zip(cases, report["deployments"], strict=True):
            require(entry["seedValue"] == case["seedValue"]
                    and entry["receipt"]["contractAddress"] == case["taggedDeploySha256"],
                    "crossed finalized deploy action")
        proofs[filename] = report_sha
        by_operation[operation]["finalityReportSha256"][filename] = report_sha
    require(all(row["finalityReportSha256"] for row in by_operation.values()),
            "missing finalized operation evidence")
    deployments = [{
        **case,
        "deployedStateSha256": FINALITY["STATES"][case["seedValue"]][1],
        "inspectSuccessorSha256": FINALITY["SPENT"][case["seedValue"]][1],
    } for case in cases]
    return {
        "scope": "retained-disposable-ledger-9-finality",
        "genesis": FINALITY["AUDIT"]["GENESIS"],
        "releaseCredit": False,
        "registrySha256": registry_sha256,
        "targetProfile": sample["targetProfile"],
        "deploymentEvidenceSha256": deployment_sha,
        "constructorSchemaSha256": sample["constructorSchemaSha256"],
        "inspectVerifierSha256": sample["rustReplay"]["inspectVerifierSha256"],
        "addressCorpusSha256": sample["taggedDeployActions"]["addressCorpusSha256"],
        "finalityReportSha256": proofs,
        "deployments": deployments,
        "operations": by_operation,
    }


def check_registry(registry):
    document, registry_sha = pinned_json(registry.parent, registry.name, REGISTRY["registry_pin"])
    source = ART["named_inventory"](document["sources"], "source", "source")[BUILDER["CONTRACT"]]
    index = ART["named_inventory"](source["operations"], "operation", "operation")
    selected = index[INSPECT_OP]
    files = {"noctium.json": source["manifestSha256"],
             **{selected[key]: source["files"][selected[key]] for key in INSPECT_FILES}}
    return check({
        INIT_OP: {**index[INIT_OP], "artifactSha256": {k: v for k, v in files.items() if k != selected["zkir"]}},
        INSPECT_OP: {**selected, "artifactSha256": files},
    }, {"name": "midnight-ledger-9-zkir-3.2.1", "sha256": document["targetSha256"]}, registry_sha)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("registry", type=Path, help="pinned SDK registry JSON")
    parser.add_argument("--artifacts", type=Path, help="remeasure the compiler's constructor artifact directory")
    parser.add_argument("--actions", type=Path, help="remeasure the three tagged deploy action files")
    parser.add_argument("--verifier", type=Path, help="remeasure the tagged inspection verifier file")
    args = parser.parse_args()
    try:
        result = check_registry(args.registry)
        if args.artifacts is not None:
            require(not args.artifacts.is_symlink(), "symlinked finalized artifact directory")
            measured = BUILDER["check_artifacts"](args.registry, args.artifacts)
            expected = {field: result[field] for field in ("registrySha256", "constructorSchemaSha256", "targetProfile")}
            expected["artifactSha256"] = result["operations"][INSPECT_OP]["artifactSha256"]
            require(measured == expected, "finalized compiler bytes differ from the measured fixture")
        if args.actions is not None:
            require(not args.actions.is_symlink(), "symlinked finalized action directory")
            require(BUILDER["check_deploy_actions"](args.actions) == FINALITY["pinned_actions"](),
                    "finalized tagged deploy actions differ from the fixture")
        if args.verifier is not None:
            _, raw = ART["safe_artifact"](args.verifier.parent, args.verifier.name, "inspect_verifier")
            require(digest(raw) == result["inspectVerifierSha256"], "wrong inspection verifier bytes")
    except (OSError, ValueError, KeyError, TypeError, IndexError) as error:
        parser.error(str(error))
    print(json.dumps(result, indent=2, sort_keys=True, allow_nan=False))


if __name__ == "__main__":
    main()
