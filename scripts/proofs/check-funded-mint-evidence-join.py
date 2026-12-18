#!/usr/bin/env python3
"""Compare independently pinned public records from two same-revision mint replays."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
RECORD = HERE.parents[1] / "docs/development/mint-replays-2026-12-18.json"
SOURCE_PIN = "0eedd494b0c173cccbd13a01a25d4b073395e823f81140b0ab165b157ba9e46c"
NONFUNDED_PIN = "f8edac1f49825c7568904cf4e6c802939554ab57e304376db3bc5466c62cbe3d"
FUNDED_PIN = "43d3720f0063a3d332d335d01fffbdcc1f243052b4dc4ec0da3ed00aaac4fe1d"
DUST = runpy.run_path(str(HERE / "check-funded-mint-dust.py"))
CHECKER = runpy.run_path(str(HERE / "check-confidential-token-mint-case.py"))
PROFILE = "profiles/midnight-ledger-9-zkir-3.2.1-target.json"
MINT = "OpenZeppelinPort.ConfidentialToken.mint"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_funded_report(report, adapter, revision, profile_sha256, artifacts):
    require(report["compilerRevision"] == revision, "different replay revisions")
    operations = report["operations"]
    roles = adapter["OPERATION_ORDER"]
    require(isinstance(operations, list) and len(operations) == len(roles),
            "unexpected funded operations")
    expected = {}
    for role, operation in zip(roles, operations, strict=True):
        spec = adapter["PINS"][role]
        # The reviewed capture supplies the revision-specific manifest digest.
        expected[role] = {
            "entrypoint": spec["entrypoint"],
            "compilerRevision": revision,
            "manifestSha256": operation["manifestSha256"],
            "circuitSha256": spec["circuitSha256"],
            "impactSha256": spec["impactSha256"],
            "profileSha256": profile_sha256,
            "verifierSha256": spec["verifierSha256"],
            "k": spec["k"],
            "srsSha256": adapter["FUND_SRS"][spec["k"]],
        }
    mint = expected["mint"]
    require(mint["circuitSha256"] == artifacts[MINT + ".zkir"]
            and mint["impactSha256"] == artifacts[MINT + ".impact.json"],
            "funded mint differs from the nonfunded artifacts")

    # Reconstruct the adapter's validation input from the retained public fields.
    clean = adapter["validate_report"]({
        "version": report["schemaVersion"],
        "runtimeCode": report["runtimeCodeHash"],
        "metadataFingerprint": report["metadataFingerprintSha256"],
        "operations": operations,
        "deployments": report["deployments"],
        "receipts": report["receipts"],
    }, expected, revision)
    for receipt in clean["receipts"].values():
        require((receipt["inclusionHeight"] == receipt["finalizedHeight"]) ==
                (receipt["inclusionHash"] == receipt["finalizedHash"]),
                "inconsistent finality heights and hashes")
    require(adapter["canonical_bytes"](clean) == adapter["canonical_bytes"](report),
            "funded report differs from the reviewed public schema")


def verify(record, artifacts=None):
    """Recover exact producer bytes and bind the shared revision to its Git objects."""
    require(set(record) == {"schemaVersion", "nonfunded", "funded", "dust", "sourceSha256"} and
            type(record["schemaVersion"]) is int and record["schemaVersion"] == 1, "wrong evidence schema")
    encode = DUST["canonical_bytes"]
    nonfunded = encode(record["nonfunded"]) + b"\n"
    funded = (b"NOCTIUM_MINT_DUST_PUBLIC=" + encode(record["dust"]) + b"\n" +
              b"NOCTIUM_MINT_FUNDED_PUBLIC=" + encode(record["funded"]) + b"\n")
    require(hashlib.sha256(nonfunded).hexdigest() == NONFUNDED_PIN, "nonfunded evidence changed")
    report, dust = DUST["read_capture"](funded, FUNDED_PIN)
    evidence = CHECKER["child_runner_evidence"](nonfunded.decode("utf-8"))
    reviewed = CHECKER["validate_nonfunded_record"](evidence)
    sources = record["sourceSha256"]
    require(hashlib.sha256(encode(sources)).hexdigest() == SOURCE_PIN,
            "historical source or tool pins changed")
    profile_sha256 = sources[PROFILE]
    check_funded_report(report, DUST["ADAPTER"], reviewed["revision"], profile_sha256,
                        reviewed["freshArtifactSha256"])
    checkout = HERE.parents[1]
    # The reviewed historical case was pending. Later live-tree pins belong
    # to the live validator and must not invalidate a historical observation.
    for path, digest in sources.items():
        require(CHECKER["git_blob_sha"](str(checkout), reviewed["revision"], path) == digest,
                f"different source or tool at recorded revision: {path}")
    if artifacts is not None:
        for name, digest in reviewed["freshArtifactSha256"].items():
            data = CHECKER["checked_file"](artifacts, name)
            CHECKER["require"](hashlib.sha256(data).hexdigest() == digest,
                               f"stale_emitted_artifact:{name}")
    return {
        "schemaVersion": 1,
        "status": "matched",
        "scope": "offline comparison of two separately retained development replays",
        "caseStatus": reviewed["caseStatus"],
        "releaseApproved": False,
        "revision": reviewed["revision"],
        "profile": report["profile"],
        "profileSha256": profile_sha256,
        "nonfundedRecordSha256": NONFUNDED_PIN,
        "fundedCaptureSha256": FUNDED_PIN,
        "fundedReportSha256": report["canonicalReportSha256"],
        "freshArtifactSha256": reviewed["freshArtifactSha256"],
        "emittedArtifactPayloadChecked": artifacts is not None,
        "operations": report["operations"],
        "dust": dust,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--artifacts", type=Path, help="also verify fresh public compiler output bytes")
    args = parser.parse_args()
    try:
        result = verify(CHECKER["load_report"](RECORD), args.artifacts)
    except (OSError, ValueError, RuntimeError, TypeError, LookupError) as error:
        parser.error(str(error))
    print(json.dumps(result, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
