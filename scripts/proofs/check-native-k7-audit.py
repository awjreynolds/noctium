#!/usr/bin/env python3
"""Check the public audits of the native ScalarWitness hosts offline.

An audit counts as evidence only when the run part of the ScalarWitness review signs it.
No offline check replays a node, verifies inclusion, or observes private commits.
"""
import argparse
import json
from pathlib import Path
import re
import runpy
import sys

HERE = Path(__file__).resolve().parent
TESTS = HERE.parents[1] / "sdk/typescript/test"
sys.path.insert(0, str(TESTS))
try:
    import scalar_review
finally:
    sys.path.remove(str(TESTS))

FINALITY = runpy.run_path(str(HERE / "check-sdk-scalar-finality.py"))
OP = scalar_review.OPERATION
PROFILE = "midnight-ledger-10-zkir-4.0.0-rc.2"
BASE = {"rust", "cpp"}
MOBILE = {"swift": "macOS arm64", "android": "AOSP Android 35 ARM64 emulator"}
HOSTS = BASE | MOBILE.keys()
BINARIES = {"auditor", "rust", "runtime", "cpp"}
PACKAGES = {
    "native": {"swiftRuntime", "swiftTests", "androidAar", "androidApk"},
    "native-loss": {"swiftLossRuntime", "swiftLossTests", "androidLossAar", "androidLossApk"},
}


def require(ok, context):
    if not ok:
        raise ValueError(f"invalid native ScalarWitness audit: {context}")


def exact(record, fixed, others=(), context="fields"):
    require(type(record) is dict and record.keys() == fixed.keys() | set(others), context)
    require(all(type(record[k]) is type(v) and record[k] == v for k, v in fixed.items()), context)


def subject(edition):
    """Return the identity that a native audit of this edition must name."""
    artifacts = edition["artifacts"]["sha256"]
    require(edition["releaseApproved"] is False and edition["operation"] == OP
            and edition["target"]["name"] == PROFILE, "another edition")
    return dict(profile=PROFILE, entrypoint=OP, k=edition["processorComparison"]["k"],
                genesis=FINALITY["GENESIS"], parametersSha256=edition["bundle"]["parametersSha256"],
                manifestSha256=edition["bundle"]["manifestSha256"], impactSha256=artifacts[OP + ".impact.json"],
                circuitSha256=artifacts[OP + ".zkir"],
                witnessControlSha256=artifacts[OP + ".witness.control.json"])


def recovery(run):
    """Name the recovery that each host must report in this run."""
    lost = run == "native-loss"
    expected = {host: dict(boundary="lostSubmitAcknowledgement", callbacks=5) for host in BASE}
    for host, platform in MOBILE.items():
        expected[host] = dict(boundary="acknowledgedSubmit", platform=platform, seedless=True)
        if lost:
            expected[host].update(boundary="lostSubmitAcknowledgement", callSubmitDispatches=1)
    return expected


def check_binaries(binaries, run):
    exact(binaries, {}, BINARIES | PACKAGES[run], "binaries")
    require(all(type(v) is str and re.fullmatch("[0-9a-f]{64}", v) and v != "0" * 64
                for v in binaries.values()), "binary digest")
    require(len(set(binaries.values())) == len(binaries), "one binary under two names")


def pairs(record, run, identity):
    """Check one audit and return the receipts of every host."""
    exact(record, dict(identity, sourceReviewSha256=scalar_review.PINS["source"], preflightOnly=False, privateValueMatchedAfterFinality=True,
                       recoveredSameTransaction=True), {"starts", "receipts", "binaries", "recovery"})
    for key in ("starts", "receipts", "recovery"):
        exact(record[key], {}, HOSTS, f"{key} coverage")
    for host, expected in recovery(run).items():
        exact(record["recovery"][host], expected, context=f"{host} recovery")
    check_binaries(record["binaries"], run)
    checked = {}
    for host in sorted(HOSTS):
        checked[host] = FINALITY["validate"](record["receipts"][host])
        FINALITY["after_start"](checked[host], record["starts"][host])
    return checked


def distinct(chains):
    """Require that no deployment, transaction or extrinsic occurs twice."""
    chains = list(chains)
    receipts = [row for chain in chains for row in chain.values()]
    require(all(len({row["contractAddress"] for row in chain.values()}) == 1 for chain in chains),
            "one chain names two contracts")
    require(len({chain["deployment"]["contractAddress"] for chain in chains}) == len(chains), "reused contract")
    for key in ("transactionId", "extrinsicHash"):
        require(len({row[key] for row in receipts}) == len(receipts), f"reused {key}")
    return {"deployments": len(chains), "receipts": len(receipts)}


def review(raw, run, identity):
    """Return the receipts of one native run of the named program after every offline check."""
    require(run in PACKAGES, "unknown run")
    try:
        record = json.loads(raw.decode("utf-8"), object_pairs_hook=FINALITY["unique"])
        checked = pairs(record, run, identity)
        distinct(checked.values())
    except json.JSONDecodeError:
        raise ValueError("invalid native ScalarWitness audit: report JSON") from None
    except UnicodeDecodeError:
        raise ValueError("invalid native ScalarWitness audit: report UTF-8") from None
    except (TypeError, KeyError, IndexError, AttributeError, RecursionError) as error:
        raise ValueError("invalid native ScalarWitness audit: malformed record") from error
    return checked


def current_subject():
    edition = runpy.run_path(str(HERE / "check-sdk-scalar-edition.py"))
    return subject(json.loads(edition["checked"](edition["CURRENT_RECORD"], edition["CURRENT_RECORD_PIN"])))


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("run", choices=sorted(PACKAGES))
    parser.add_argument("--candidate", type=Path, metavar="FILE",
                        help="check a new audit before its review, then fail: it is no evidence yet")
    args = parser.parse_args()
    try:
        raw = args.candidate.read_bytes() if args.candidate else scalar_review.signed_run(args.run)
        counts = distinct(review(raw, args.run, current_subject()).values())
    except (OSError, ValueError, KeyError) as error:
        sys.exit(str(error))
    print(json.dumps(dict(counts, run=args.run, sha256=scalar_review.sha(raw), releaseApproved=False),
                     sort_keys=True))
    if args.candidate:
        sys.exit("run part not signed: this audit is no evidence")


if __name__ == "__main__":
    main()
