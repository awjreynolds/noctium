#!/usr/bin/env python3
"""Compare SDK host conformance reports for one shared operation.

replay-sdk-host-conformance.py writes one report per host after running it. This
command reads those reports. It fails on a missing host or case, on any difference
between hosts, on a reused transaction, and on a report whose host source has
changed since the run. A host named with --pending is listed as pending and the
result says complete: false. Reports are records of runs on a development ledger.
They do not approve a release.
"""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from paused_hosts import paused_host

FIXTURE = runpy.run_path(str(Path(__file__).with_name("stage_scalar_fixture.py")))
FINALITY = runpy.run_path(str(Path(__file__).with_name("check-sdk-scalar-finality.py")))
IDENTITY = runpy.run_path(str(ROOT / "scripts/compiler_identity.py"))
FORMAT = "noctium-sdk-host-conformance"
CORPUS = "tests/fixtures/k7-rust-swift-corpus.json"
# Every advertised SDK host and the kind of machine its evidence comes from.
# An emulator or simulator report never counts as physical-device evidence.
HOSTS = {
    "rust": "desktop",
    "cpp": "desktop",
    "node": "desktop",
    "browser": "browser",
    "swift-macos": "desktop",
    "swift-ios-simulator": "simulator",
    "android-emulator": "emulator",
}
PAUSED = {name for name in HOSTS if paused_host(name)}
COMMON_SOURCE = (
    "midnight-releases.json",
    "runtime/src",
    "runtime/include",
    "runtime/Cargo.toml",
    "runtime/Cargo.lock",
    "runtime/rust-toolchain.toml",
    "runtime/tests/sdk_host_conformance.rs",
    "runtime/examples/sdk_scalar_receipt_audit.rs",
    "runtime/tests/fixtures/ledger-parameters/development.params",
    CORPUS,
    "scripts/cargo_target.py",
    "scripts/compiler_identity.py",
    "scripts/development_chain.py",
    "scripts/proving_parameters.py",
    "scripts/proofs/sdk_host_conformance.py",
    "scripts/proofs/pin_review.py",
    "scripts/proofs/replay-sdk-host-conformance.py",
    "scripts/proofs/check-sdk-scalar-finality.py",
    "scripts/proofs/replay-native-k7-audit.py",
    "scripts/proofs/replay-bounded-scalars-finality.py",
    "scripts/proofs/replay-cpp-scalar-recovery.py",
    "scripts/proofs/replay-eligibility-escrow-funded.py",
    "scripts/proofs/stage_scalar_fixture.py",
    "tests/fixtures/scalar-witness",
    "runtime/tests/common/refusal.rs",
    "runtime/tests/common/scalar_states.rs",
    "runtime/tests/guarded_witness/impact.rs",
    "sdk/typescript/test/prepare-qualification.py",
)
TYPESCRIPT_SOURCE = (
    "sdk/typescript/src",
    "sdk/typescript/pack.mjs",
    "sdk/typescript/package.json",
    "sdk/typescript/package-lock.json",
    "sdk/typescript/tsconfig.json",
    "sdk/typescript/test/proof",
    "sdk/typescript/test/check-replay-package.py",
    "sdk/typescript/test/replay_evidence.py",
    "sdk/typescript/test/replay_graph.py",
    "sdk/typescript/test/replay_host.py",
    "sdk/typescript/test/installed",
    "scripts/proofs/replay-typescript-rust-k7.py",
)
LOCALNET_SOURCE = (
    "scripts/localnet/check-host-recovery.py",
    "scripts/localnet/read-recovery-record.py",
    "scripts/midnight_targets.py",
    "scripts/proofs/check-sdk-scalar-edition.py",
    "scripts/proofs/check-sdk-supplement.py",
    "sdk/typescript/test/check-scalar-profile.py",
    "sdk/typescript/test/localnet.py",
    "sdk/typescript/test/pair_builds.py",
    "sdk/typescript/test/replay_build.py",
    "sdk/typescript/test/replay_corpus.py",
    "sdk/typescript/test/replay_qualification.py",
    "sdk/typescript/test/replay_versions.py",
)
PACKAGE_SOURCE = ("scripts/cargo-target.sh", "scripts/noctium-dev-env.sh")
SWIFT_SOURCE = ("sdk/swift", "scripts/proofs/native_k7_swift.py", *PACKAGE_SOURCE)
HOST_SOURCE = {
    "rust": (
        "runtime/tests/typed_witness_localnet.rs",
        "runtime/tests/typed_witness_localnet",
        "runtime/tests/fixtures/private-authoring/321",
        "runtime/tests/fixtures/witness/321/TypedWitness.PairWitness.claim.impact.json",
    ),
    "cpp": (
        "runtime/tests/witness_public_cpp_smoke.cpp",
        "runtime/tests/witness_cpp_smoke.cpp",
    ),
    "node": ("sdk/node", *TYPESCRIPT_SOURCE),
    "browser": (
        "sdk/web",
        "runtime/web",
        *TYPESCRIPT_SOURCE,
        *LOCALNET_SOURCE,
        *PACKAGE_SOURCE,
    ),
    "swift-macos": SWIFT_SOURCE,
    "swift-ios-simulator": SWIFT_SOURCE,
    "android-emulator": (
        "sdk/android",
        "scripts/proofs/native_k7_android.py",
        "runtime/tests/fixtures/witness/321/TypedWitness.scalarHost.control.json",
        *PACKAGE_SOURCE,
    ),
}
# Every library, app or program whose build decides what a report shows. A run
# builds them itself and requires the same digests after its last step.
ARTIFACTS = {
    "rust": {"offline", "live"},
    "cpp": {"offline", "live", "runtime"},
    "node": {"archive", "addon", "runtime"},
    "browser": {"archive", "wasm"},
    "swift-macos": {"swiftLossRuntime", "swiftLossTests"},
    "swift-ios-simulator": {"runtime", "tests"},
    "android-emulator": {"androidLossAar", "androidLossApk", "runtime", "witnessApk"},
}
# The verifier writes each statement, encoding and call data. The auditor checks the receipts.
for names in ARTIFACTS.values():
    names.update(("verifier", "auditor"))
OPERATION = {
    "entrypoint": "TypedWitness.ScalarWitness.claim",
    "profile": "midnight-ledger-10-zkir-4.0.0-rc.2",
    "k": 9,
    "manifestSha256": FIXTURE["MANIFEST"],
    "parametersSha256": FIXTURE["PARAMETERS"],
    "corpusSha256": "8785e2106e7a952af9accd5094ac3617f7b433edb15850676504f4f20d220da0",
}
CALLBACKS = ["cache", "cache", "lookup", "cache", "lookup"]
FIELD_COUNT = 22
STATE_BYTES = FINALITY["STATE_BYTES"]
STATES = {"deployment": FINALITY["STATES"]["Deploy"], "call": FINALITY["STATES"]["Call"]}
REFUSALS = ("wrongArtifact", "staleRequest", "crossedRequest", "cancellation")
RECEIPT = {
    "transactionId",
    "contractAddress",
    "blockHash",
    "finalizedHash",
    "extrinsicHash",
    "contractStateSha256",
    "event",
    "height",
    "finalizedHeight",
    "extrinsicIndex",
}
REPORT = {
    "format",
    "schemaVersion",
    "host",
    "evidence",
    "platform",
    "source",
    "compilerDigest",
    "artifacts",
    "operation",
    "statement",
    "encoding",
    "callData",
    "finalizedState",
    "refusals",
    "submission",
}


class ConformanceError(ValueError):
    """A report is malformed, stale, incomplete or different from another host's."""


def require(condition, message):
    if not condition:
        raise ConformanceError(message)


def unique(pairs):
    row = dict(pairs)
    require(len(row) == len(pairs), "duplicate JSON key")
    return row


def keys(row, expected, where):
    require(type(row) is dict, f"{where}: expected an object")
    missing, extra = expected - row.keys(), row.keys() - expected
    require(not missing, f"{where}: missing {', '.join(sorted(missing))}")
    require(not extra, f"{where}: unexpected {', '.join(sorted(extra))}")


def equal(actual, expected, where):
    # JSON distinguishes true from 1. Python equality does not.
    require(
        json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True),
        f"{where}: expected {expected!r}, got {actual!r}",
    )


def sha(value, where):
    require(
        type(value) is str and re.fullmatch("[0-9a-f]{64}", value) is not None,
        f"{where}: expected a SHA-256 digest",
    )
    return value


def source_digest(host, root=ROOT):
    """Digest the runtime, host adapter and harness that a report depends on."""
    listed = subprocess.run(
        [
            "git",
            "ls-files",
            "-z",
            "--cached",
            "--others",
            "--exclude-standard",
            "--",
            *COMMON_SOURCE,
            *HOST_SOURCE[host],
        ],
        cwd=root,
        check=True,
        capture_output=True,
    ).stdout.decode()
    names = sorted({name for name in listed.split("\0") if name and (root / name).is_file()})
    for path in (*COMMON_SOURCE, *HOST_SOURCE[host]):
        require(
            any(name == path or name.startswith(path + "/") for name in names),
            f"{host}: missing source {path}",
        )
    total = hashlib.sha256()
    for name in names:
        digest = hashlib.sha256((root / name).read_bytes()).hexdigest()
        total.update(f"{digest}  {name}\n".encode())
    return {"files": len(names), "sha256": total.hexdigest()}


def check_statement(report, where):
    statement = report["statement"]
    keys(
        statement,
        {"proofVerified", "fieldCount", "alteredFieldsRejected", "sharedFields", "callbacks"},
        f"{where} statement",
    )
    equal(statement["proofVerified"], True, f"{where} statement proofVerified")
    equal(statement["fieldCount"], FIELD_COUNT, f"{where} statement fieldCount")
    equal(
        statement["alteredFieldsRejected"], FIELD_COUNT, f"{where} statement alteredFieldsRejected"
    )
    fields = statement["sharedFields"]
    require(
        type(fields) is list and len(fields) == FIELD_COUNT - 2, f"{where} statement sharedFields"
    )
    for field in fields:
        sha(field, f"{where} statement field")
    equal(statement["callbacks"], CALLBACKS, f"{where} statement callbacks")

    encoding = report["encoding"]
    keys(encoding, {"canonical", "bytes", "publicIntentSha256"}, f"{where} encoding")
    equal(encoding["canonical"], True, f"{where} encoding canonical")
    require(type(encoding["bytes"]) is int and encoding["bytes"] > 0, f"{where} encoding bytes")
    sha(encoding["publicIntentSha256"], f"{where} encoding publicIntentSha256")

    call = report["callData"]
    keys(
        call,
        {"entrypoint", "guaranteedTranscriptSha256", "fallibleTranscript"},
        f"{where} callData",
    )
    equal(call["entrypoint"], "claim", f"{where} callData entrypoint")
    sha(call["guaranteedTranscriptSha256"], f"{where} callData guaranteedTranscriptSha256")
    equal(call["fallibleTranscript"], False, f"{where} callData fallibleTranscript")


def check_state(report, where):
    state = report["finalizedState"]
    keys(state, {"stateBytes", "receiptAudit", "deployment", "call"}, f"{where} finalizedState")
    equal(state["stateBytes"], STATE_BYTES, f"{where} finalizedState stateBytes")
    equal(state["receiptAudit"], "rust", f"{where} finalizedState receiptAudit")
    for role, event in (("deployment", "Deploy"), ("call", "Call")):
        row, label = state[role], f"{where} finalizedState {role}"
        keys(row, RECEIPT, label)
        equal(row["event"], event, f"{label} event")
        for name in (
            "transactionId",
            "contractAddress",
            "blockHash",
            "finalizedHash",
            "extrinsicHash",
        ):
            sha(row[name], f"{label} {name}")
        equal(row["contractStateSha256"], STATES[role], f"{label} contractStateSha256")
        for name in ("height", "finalizedHeight"):
            require(
                type(row[name]) is str and re.fullmatch("[1-9][0-9]{0,19}", row[name]) is not None,
                f"{label} {name}",
            )
        require(int(row["height"]) <= int(row["finalizedHeight"]), f"{label}: not finalized")
        require(type(row["extrinsicIndex"]) is int, f"{label} extrinsicIndex")
    deployment, call = state["deployment"], state["call"]
    equal(
        call["contractAddress"], deployment["contractAddress"], f"{where} finalizedState contract"
    )
    require(
        int(deployment["finalizedHeight"]) < int(call["height"]),
        f"{where}: call precedes deployment",
    )


def check_refusals(report, where):
    refusals = report["refusals"]
    keys(refusals, set(REFUSALS), f"{where} refusals")
    for name in REFUSALS:
        row = refusals[name]
        keys(row, {"refused", "check"}, f"{where} {name}")
        equal(row["refused"], True, f"{where} {name} refused")
        require(type(row["check"]) is str and row["check"], f"{where} {name}: unnamed check")
    submission = report["submission"]
    keys(
        submission,
        {"outcome", "broadcasts", "recoveredTransactionId", "check"},
        f"{where} submission",
    )
    equal(submission["outcome"], "uncertain", f"{where} submission outcome")
    equal(submission["broadcasts"], 1, f"{where} submission broadcasts")
    equal(
        submission["recoveredTransactionId"],
        report["finalizedState"]["call"]["transactionId"],
        f"{where} submission recoveredTransactionId",
    )
    require(
        type(submission["check"]) is str and submission["check"],
        f"{where} submission: unnamed check",
    )


def check_contents(report):
    """Check the recorded fields before comparing them with this checkout."""
    keys(report, REPORT, str(report.get("host", "report")) if type(report) is dict else "report")
    host = report["host"]
    require(type(host) is str and host in HOSTS, f"unknown host {host!r}")
    equal(report["format"], FORMAT, f"{host} format")
    equal(report["schemaVersion"], 1, f"{host} schemaVersion")
    equal(report["evidence"], HOSTS[host], f"{host} evidence")
    require(type(report["platform"]) is str and report["platform"], f"{host} platform")
    sha(report["compilerDigest"], f"{host} compilerDigest")
    equal(report["operation"], OPERATION, f"{host} operation")
    keys(report["artifacts"], ARTIFACTS[host], f"{host} artifacts")
    for name, value in report["artifacts"].items():
        sha(value, f"{host} artifact {name}")
    check_statement(report, host)
    check_state(report, host)
    check_refusals(report, host)
    keys(report["source"], {"files", "sha256"}, f"{host} source")
    return host


def check_report(report, *, root=ROOT):
    """Validate one report and require that its host source is unchanged."""
    host = check_contents(report)
    require(
        json.dumps(report["source"], sort_keys=True)
        == json.dumps(source_digest(host, root), sort_keys=True),
        f"{host}: host source changed after this report. Run the host again.",
    )
    return host


def shared(report):
    """The parts that must be byte-for-byte equal on every host."""
    return {
        "statement fields": report["statement"]["sharedFields"],
        "guaranteed transcript": report["callData"]["guaranteedTranscriptSha256"],
    }


def same_compiler(report, first):
    require(
        report["compilerDigest"] == first["compilerDigest"],
        f"{report['host']} compilerDigest differs from {first['host']}",
    )


def compare(reports, pending=(), *, root=ROOT):
    """Return the comparison, or raise on the first difference or missing case."""
    require(set(pending) <= HOSTS.keys(), "unknown pending host")
    rows = {}
    for report in reports:
        host = check_report(report, root=root)
        require(host not in rows, f"{host}: more than one report")
        rows[host] = report
    return compare_checked(rows, pending)


def compare_checked(rows, pending):
    """Compare validated host observations, including their independent transaction identities."""
    require(not rows.keys() & set(pending), "a reported host cannot also be pending")
    missing = HOSTS.keys() - rows.keys() - set(pending)
    require(not missing, f"missing host reports: {', '.join(sorted(missing))}")
    require(len(rows) >= 2, "a comparison needs at least two host reports")
    names = [host for host in HOSTS if host in rows]
    first = names[0]
    reference = shared(rows[first])
    for host in names[1:]:
        same_compiler(rows[host], rows[first])
        for name, value in shared(rows[host]).items():
            require(value == reference[name], f"{host}: {name} differ from {first}")
    seen = {}
    for host in names:
        state = rows[host]["finalizedState"]
        for value in (
            rows[host]["encoding"]["publicIntentSha256"],
            state["call"]["contractAddress"],
            *(
                state[role][name]
                for role in ("deployment", "call")
                for name in ("transactionId", "extrinsicHash")
            ),
        ):
            require(value not in seen, f"{host}: reuses evidence from {seen.get(value)}")
            seen[value] = host
    return {
        "format": FORMAT + "-comparison",
        "schemaVersion": 1,
        "complete": not pending,
        "compared": {host: rows[host]["evidence"] for host in names},
        "pending": sorted(pending),
        "physicalDevices": [],
        "releaseApproved": False,
        "statementFields": len(reference["statement fields"]),
        "stateSha256": STATES["call"],
    }


def table(result, reports):
    """Render the reviewed reports as one Markdown table."""
    rows = {report["host"]: report for report in reports}
    lines = [
        "| Host | Evidence | Statement and call data | Finalized state | "
        "Artifact, stale, crossed, cancelled | Submission |",
        "| --- | --- | --- | --- | --- | --- |",
    ]
    for host, evidence in HOSTS.items():
        if host in result.get("paused", []):
            lines.append(f"| {host} | paused | | | | |")
            continue
        if host in result["pending"]:
            lines.append(
                f"| {host} | {evidence}, pending | Pending | Pending | Pending | Pending |"
            )
            continue
        call = rows[host]["finalizedState"]["call"]
        lines.append(
            f"| {host} | {evidence}, {rows[host]['platform']} | Equal | "
            f"Equal, block {call['height']} | Refused | Uncertain, then recovered |"
        )
    return "\n".join(lines) + "\n"


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("reports", nargs="+", type=Path)
    parser.add_argument(
        "--pending",
        action="append",
        default=[],
        choices=HOSTS,
        help="list a host without a report. The result is then incomplete",
    )
    parser.add_argument("--table", action="store_true", help="print a Markdown table")
    args = parser.parse_args(argv)
    try:
        reports = [json.loads(path.read_bytes(), object_pairs_hook=unique) for path in args.reports]
        result = compare(reports, set(args.pending) | PAUSED)
        result["paused"] = sorted(PAUSED)
        result["pending"] = sorted(set(args.pending) - PAUSED)
    except (
        ConformanceError,
        OSError,
        ValueError,
        KeyError,
        TypeError,
        subprocess.SubprocessError,
    ) as error:
        print(f"SDK host conformance failed: {error}", file=sys.stderr)
        return 1
    sys.stdout.write(table(result, reports) if args.table else json.dumps(result, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
