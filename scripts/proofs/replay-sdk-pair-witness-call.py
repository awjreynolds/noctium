#!/usr/bin/env python3
"""Replay a funded PairWitness claim on an isolated Ledger 9 development node."""
import argparse
import json
import os
from pathlib import Path
import runpy
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PAIR = runpy.run_path(str(HERE / "replay-sdk-pair-finality.py"))
COUNTER, AUDIT, SDK = PAIR["COUNTER"], PAIR["AUDIT"], PAIR["SDK"]
FUNDS = COUNTER["FUNDS"]
require, digest = PAIR["require"], PAIR["digest"]
OPERATION = "TypedWitness.PairWitness.claim"
MANIFEST, VERIFIER = PAIR["PINS"][OPERATION]
CASE = "pair::pair_witness_funded_finality"
PREFLIGHT = "pair::pair_witness_preflight"
MARKER = "NOCTIUM_PAIR_WITNESS_FINALITY="
CARGO = [*PAIR["INIT"]["CARGO"][:-2], "--test", "typed_witness_localnet"]
SRS_NAME = "bls_midnight_2p7"


def bundle_inputs(bundle, registry):
    raw = registry.read_bytes()
    require(digest(raw) == SDK["registry_pin"], "unexpected SDK registry")
    data = SDK["ART"]["strict_json"](raw, "SDK registry")
    source = SDK["inventory"](data["sources"], "source", "SDK source")["WitnessSource"]
    require(bundle.is_absolute() and bundle.is_dir() and not bundle.is_symlink(), "wrong bundle path")

    def read(name):
        return SDK["ART"]["safe_artifact"](bundle, name, "PairWitness bundle")[1]

    manifest = read("manifest.json")
    require(digest(manifest) == MANIFEST, "changed PairWitness bundle manifest")
    manifest_data = SDK["ART"]["strict_json"](manifest, "PairWitness bundle")
    entries = SDK["inventory"](manifest_data["entries"], "role", "PairWitness bundle")
    for entry in entries.values():
        content = read(entry["path"])
        require(len(content) == entry["size"] and digest(content) == entry["sha256"],
                f"changed PairWitness bundle {entry['role']}")

    files = source["files"]
    expected = {"source": source["sourceSha256"], "metadata": source["manifestSha256"],
                "plan": files[OPERATION + ".impact.json"], "circuit": files[OPERATION + ".zkir"],
                "witnessBinding": files[OPERATION + ".witness.json"],
                "witnessControl": files[OPERATION + ".witness.control.json"],
                "profile": data["targetSha256"], "verifierKey": VERIFIER}
    require(all(entries[role]["sha256"] == pin for role, pin in expected.items()),
            "PairWitness bundle does not match the SDK artifacts")
    return {**expected, "compilerRevision": manifest_data["compiler"]["sourceRevision"]}


def prepare(work, bundle, env):
    cache = Path(env.get("NOCTIUM_CHECKOUT", ROOT))
    env.setdefault("CARGO_TARGET_DIR", str(cache / "runtime/target"))
    FUNDS["prepare_parameters"](work, cache=cache)
    srs = cache / "build/verified-params/ledger-9-zkir-321" / SRS_NAME
    require(FUNDS["digest"](srs) == AUDIT["SRS"], "wrong PairWitness K7 parameters")
    (work / "params" / SRS_NAME).symlink_to(srs.resolve(strict=True))
    journal = work / "journal"
    journal.mkdir(mode=0o700)
    env.pop("NOCTIUM_TYPED_WITNESS_NODE", None)
    env.update(NOCTIUM_TYPED_WITNESS_BUNDLE=str(bundle), NOCTIUM_TYPED_WITNESS_MANIFEST_SHA256=MANIFEST,
               NOCTIUM_TYPED_WITNESS_PARAMETER_CACHE=str(work / "params"),
               NOCTIUM_TYPED_WITNESS_JOURNAL=str(journal))


def run_case(case, env):
    try:
        result = subprocess.run([*CARGO, case, "--", "--exact", "--ignored", "--nocapture",
                                 "--format", "pretty", "--color", "never"],
                                cwd=ROOT, env=env, capture_output=True, check=True, timeout=1200)
    except (subprocess.CalledProcessError, subprocess.TimeoutExpired):
        raise RuntimeError(f"PairWitness Rust selector failed: {case}") from None
    lines = result.stdout.splitlines()
    require(lines.count(f"test {case} ... ok".encode()) == 1, "wrong PairWitness Rust test selection")
    reports = [line.removeprefix(MARKER.encode()) for line in lines if line.startswith(MARKER.encode())]
    if case == PREFLIGHT:
        require(not reports, "unexpected PairWitness preflight report")
        return
    require(len(reports) == 1 and len(reports[0]) <= 16_384, "unexpected PairWitness report production")
    return SDK["ART"]["strict_json"](reports[0], "PairWitness finality report")


def expected_report(inputs):
    return {
        "entrypoint": OPERATION, "compilerRevision": inputs["compilerRevision"],
        "profile": PAIR["HEADER"]["profile"], "genesis": AUDIT["GENESIS"],
        "runtimeCodeFingerprint": PAIR["HEADER"]["runtimeCodeFingerprint"],
        "runtimeMetadataFingerprint": PAIR["HEADER"]["runtimeMetadataFingerprint"],
        "manifestSha256": MANIFEST, "compilerManifestSha256": inputs["metadata"],
        "sourceSha256": inputs["source"], "circuitSha256": inputs["circuit"], "impactSha256": inputs["plan"],
        "witnessBindingSha256": inputs["witnessBinding"], "witnessControlSha256": inputs["witnessControl"],
        "verifierKeySha256": VERIFIER, "parametersSha256": AUDIT["SRS"], "k": 7,
        "providerCalls": ["pair"], "total": "14", "privateValueMatchesTotal": True,
        "privateCommits": 1, "privateCommitAfterFinality": True,
    }


def validate_report(report, inputs):
    expected = expected_report(inputs)
    require(type(report) is dict and report.keys() == expected.keys() | {"deployment", "receipt", "recovery", "exactState"}
            and all(type(report[key]) is type(value) and report[key] == value for key, value in expected.items()),
            "unexpected PairWitness identity, provider or private commit evidence")


def validate_receipts(report, start):
    deploy, call = report["deployment"], report["receipt"]
    for row, event in ((deploy, "Deploy"), (call, "Call")):
        require(type(row) is dict and row.keys() == AUDIT["FIELDS"] | {"intentId", "contractStateBytes"}
                and COUNTER["digest"](row["intentId"]) and type(row["contractStateBytes"]) is int
                and 0 < row["contractStateBytes"] <= AUDIT["MAX_RPC"], "unexpected PairWitness receipt")
        projection = {field: row[field] for field in AUDIT["FIELDS"]}
        AUDIT["validate_row"](projection, event, row["contractStateSha256"])
    AUDIT["after_start"]({"deployment": deploy, "call": call}, start)
    AUDIT["distinct_receipts"](deploy, call)
    require(deploy["contractAddress"] == call["contractAddress"]
            and AUDIT["number"](deploy["finalizedHeight"]) < AUDIT["number"](call["height"])
            and deploy["intentId"] != call["intentId"], "crossed PairWitness deployment and call")
    require(deploy["contractStateSha256"] != call["contractStateSha256"], "unchanged PairWitness state")
    exact = report["exactState"]
    require(type(exact) is dict and exact == {"bytes": call["contractStateBytes"], "sha256": call["contractStateSha256"]}
            and type(exact["bytes"]) is int, "wrong PairWitness exact state")
    recovery = report["recovery"]
    require(type(recovery) is dict and recovery == {
                "boundary": "clientDroppedBeforeSubmitAck", "broadcasts": 1, "journalReloaded": True,
                "submittedSha256": call["transactionId"], "recoveredSha256": call["transactionId"],
            } and type(recovery["broadcasts"]) is int and recovery["journalReloaded"] is True,
            "wrong PairWitness recovery")
    return [deploy, call]


def run(work, bundle, registry, env, *, preflight=False):
    bundle = bundle.absolute()
    before = bundle_inputs(bundle, registry)
    prepare(work, bundle, env)
    run_case(PREFLIGHT, env)
    if preflight:
        return
    with COUNTER["CHAIN"]["disposable_node"]("noctium-sdk-pair-witness-", separate_relay_bridge=True) as endpoint:
        require(endpoint == AUDIT["ENDPOINT"], "wrong PairWitness endpoint")
        start = AUDIT["capture_start"](endpoint)
        env["NOCTIUM_TYPED_WITNESS_NODE"] = endpoint
        report = run_case(CASE, env)
        validate_report(report, before)
        rows = validate_receipts(report, start)
        COUNTER["check_chain"](rows, start)
        require(bundle_inputs(bundle, registry) == before, "changed PairWitness replay inputs")
    return {**report, "start": start, "registrySha256": SDK["registry_pin"],
            "schemaVersion": 1, "releaseCredit": False}


RETAINED = "docs/development/sdk-pair-witness-call.json"
REPORT_PIN = "75dc64f9571239fad44c905a125e9948683faaaa01f58678b494a5c577e1a95f"


def check_retained(source, *, root=ROOT):
    raw = SDK["ART"]["safe_artifact"](root, RETAINED, "funded claim")[1]
    require(digest(raw) == REPORT_PIN, "unexpected funded PairWitness report")
    report = SDK["ART"]["strict_json"](raw, RETAINED)
    require(type(report["schemaVersion"]) is int and report.pop("schemaVersion") == 1
            and report.pop("releaseCredit") is False and report.pop("registrySha256") == SDK["registry_pin"],
            "wrong retained PairWitness scope")
    start = report.pop("start")
    files = source["files"]
    validate_report(report, {
        "compilerRevision": "6aa2e53fa40eeca70a112cafb236d306c88c4362",
        "source": source["sourceSha256"], "metadata": source["manifestSha256"],
        "plan": files[OPERATION + ".impact.json"], "circuit": files[OPERATION + ".zkir"],
        "witnessBinding": files[OPERATION + ".witness.json"],
        "witnessControl": files[OPERATION + ".witness.control.json"],
    })
    validate_receipts(report, start)
    return report


def main():
    signal.signal(signal.SIGTERM, COUNTER["GUARDED"]["terminate"])
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("bundle", type=Path)
    parser.add_argument("registry", type=Path)
    parser.add_argument("--preflight", action="store_true")
    args = parser.parse_args()
    base = ROOT / "build/experiments"
    base.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=base, prefix="pair-witness-call.") as temporary:
        result = run(Path(temporary), args.bundle, args.registry, dict(os.environ, CARGO_NET_OFFLINE="true"),
                     preflight=args.preflight)
    if result is not None:
        print(json.dumps(result, sort_keys=True, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
