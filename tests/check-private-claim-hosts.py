#!/usr/bin/env python3
"""Read a public offline K9 report. This checks the reviewed identities, fields
and scope. Fresh executable and intent digests are observations. Supply --sha256
to match all bytes to an independently retained report.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
RECORD = "7e5f46b35f56e2f5d16b0a7b288ac32e30d12b1826345c9176539fc680a40fe7"
INPUTS = "b88e5f53c9f28e734661ea4aa91a3029aefb55d37e59e2e5279d8c503ca6de20"
PROFILE = "midnight-ledger-10-zkir-4.0.0-rc.2"
MODES = {"swift": ("swift",), "both": ("swift", "android"), "rust-cpp": ("rust", "cpp"),
         "all": ("swift", "android", "cpp", "rust")}
PLATFORMS = {
    "swift": ("macOS arm64", ("swiftRuntime", "swiftTests")),
    "android": ("AOSP Android 35 ARM64 emulator", ("androidAar", "androidApk")),
    "cpp": ("macOS arm64", ("cppRuntime", "cppTests")),
    "rust": ("macOS arm64", ("rustRuntime", "rustTests")),
}


def require(condition):
    if not condition:
        raise ValueError("invalid PrivateClaim host evidence")


def digest(value):
    require(type(value) is str and re.fullmatch(r"[a-f0-9]{64}", value) and value != "0" * 64)
    return value


def unique(pairs):
    result = dict(pairs)
    require(len(result) == len(pairs))
    return result


def invalid_number(_):
    raise ValueError("noninteger number")


def parse(raw):
    return json.loads(raw.decode("utf-8"), object_pairs_hook=unique, parse_constant=invalid_number,
                      parse_float=invalid_number)


def canonical(data):
    return json.dumps(data, sort_keys=True, allow_nan=False, separators=(",", ":"))


def check(raw, *, mode="both", android_aar_sha256=None, cpp_library_sha256=None, report_sha256=None):
    require(mode in MODES)
    if report_sha256 is not None:
        require(sha256(raw).hexdigest() == digest(report_sha256))
    if android_aar_sha256 is not None:
        require("android" in MODES[mode])
        digest(android_aar_sha256)
    if cpp_library_sha256 is not None:
        require("cpp" in MODES[mode])
        digest(cpp_library_sha256)
    prior = (HERE / "private-claim-current.json").read_bytes()
    require(sha256(prior).hexdigest() == RECORD)
    record = parse(prior)
    material = record["material"]
    audit = record["audit"]
    deploy, call = audit["observations"]
    require(deploy["event"] == "Deploy" and call["event"] == "Call")
    observed = parse(raw)
    require(type(observed) is dict and type(observed.get("stateReplay")) is dict and
            type(observed.get("hosts")) is dict and set(observed["hosts"]) == set(MODES[mode]))
    expected_hosts = {}
    intents = set()
    for host in MODES[mode]:
        platform, keys = PLATFORMS[host]
        row = observed["hosts"][host]
        require(type(row) is dict and type(row.get("binaries")) is dict and set(row["binaries"]) == set(keys))
        intent = digest(row.get("publicIntentSha256"))
        require(intent not in intents)
        intents.add(intent)
        binaries = {key: digest(row["binaries"][key]) for key in keys}
        require(len(set(binaries.values())) == len(keys))
        expected_hosts[host] = dict(
            platform=platform, operation="PrivateClaim.claim", profile=PROFILE, k=9, status="proved",
            manifestSha256=material["manifestSha256"], proofParametersSha256=material["srsSha256"],
            binaries=binaries, publicIntentSha256=intent, deployment="fresh local SDK deployment",
            verification="SDK self-verification", proofVerified=True, wrongSecretRejected=True,
            alteredVerifierRefused=True, alteredPlanRefused=True, funded=False, submitted=False,
            transactionSubmitted=False)
        if host == "cpp" and cpp_library_sha256 is not None:
            require(binaries["cppRuntime"] == cpp_library_sha256)
        if host == "android":
            if android_aar_sha256 is not None:
                require(binaries["androidAar"] == android_aar_sha256)
                expected_hosts[host]["aarSource"] = "caller-supplied with SHA-256"
            else:
                expected_hosts[host]["aarSource"] = "built from checkout"
    replay = dict(
        checkerSha256=digest(observed["stateReplay"].get("checkerSha256")),
        initialStateSha256=deploy["contractStateSha256"], finalStateSha256=call["contractStateSha256"],
        deployment="retained audited address", initialAccepted=True, exactStateTransition=True,
        negativeCases=["secret", "path", "direction", "root", "nullifier"], negativeControls=5,
        counts=dict(operations=21, guaranteedOperations=21, fallibleOperations=0, activityGroups=21,
                    privateInputCount=5, publicTranscriptInputCount=75, publicTranscriptOutputCount=6),
        replayRejected=True, stateUnchangedOnRejection=True, trailingBytesRefused=True, nodeInvoked=False)
    expected = dict(
        scope="offline PrivateClaim development proofs and retained state replay",
        operation="PrivateClaim.claim", profile=PROFILE, k=9, reviewedRecordSha256=RECORD,
        compilerDigest=digest(record["specification"]["compilerDigest"]),
        auditedSourceCommit=audit["sourceAudit"]["sourceCommit"], deploymentSha256=record["deploymentSha256"],
        syntheticInputsSha256=INPUTS, nativeManifestSha256=material["manifestSha256"],
        proverKeySha256=material["proverKeySha256"], verifierKeySha256=material["verifierKeySha256"],
        planSha256=material["planSha256"], circuitSha256=material["callCircuitSha256"],
        hosts=expected_hosts, stateReplay=replay, alteredPayloadScope="bundle digest rejection before proving",
        statementEquivalenceChecked=False, independentProofRevalidation=False, newFinalityVerified=False,
        releaseApproved=False)
    # Canonical JSON equality also distinguishes false from 0 and true from 1.
    require(canonical(observed) == canonical(expected))
    return sha256(raw).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("report", type=Path)
    parser.add_argument("--mode", choices=MODES, default="both")
    parser.add_argument("--android-aar-sha256", help="required for a caller-supplied AAR")
    parser.add_argument("--cpp-library-sha256", help="compare the C++ runtime to a known library digest")
    parser.add_argument("--sha256", help="independent digest of the entire retained report")
    args = parser.parse_args()
    try:
        pin = check(args.report.read_bytes(), mode=args.mode, android_aar_sha256=args.android_aar_sha256,
                    cpp_library_sha256=args.cpp_library_sha256, report_sha256=args.sha256)
    except (OSError, ValueError, IndexError, KeyError, TypeError, RecursionError):
        sys.exit("Invalid offline PrivateClaim public host report")
    print(json.dumps({"hosts": list(MODES[args.mode]), "reportSha256": pin, "matchedReportPin": bool(args.sha256),
                      "scope": "public fields and reviewed artifact identities"}, sort_keys=True))


if __name__ == "__main__":
    main()
