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
PROFILE = "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
MINT = "OpenZeppelinPort.ConfidentialToken.mint"
PINS = {
    "caller": {
        "contract": "OpenZeppelinPort.TokenMinter",
        "entrypoint": "claimMint",
        "circuitSha256": "691e5991898bad78ae14d28bc1d27b849d6e21f6a94d0d8d90ed50682d701688",
        "impactSha256": "3d5b6095c1ebf074d89a51ed1e147ce766d15f9c0625820ee0a00e8a75dd11d9",
        "proverSha256": "03a351c7c4229d601ef359c3e6a615dd640d8488d88ed0a96a88c93d212fe662",
        "verifierSha256": "e67f174ac9602d3f74104255ec2870be5c8ee81cc77977169736866f3b72e5d1",
        "k": 9,
    },
    "register": {
        "contract": "OpenZeppelinPort.ConfidentialToken",
        "entrypoint": "registerWithKey",
        "circuitSha256": "ed0680c06ad9fb30b978c5555fe5bc4e148a7aea97613b5c0f54c2c76d2780c9",
        "impactSha256": "bebfd3ea0e48530a682a0ecc1dcd15c19381f66cc2b475bf3901c6ed2e628e60",
        "proverSha256": "3129eb99296fc5744dfec3dd213634dc5f33ef445f6b689b8c9b2d4b3b5d2eca",
        "verifierSha256": "c9f16d5a0bddb4253db0a5135235f286ad7e0e32b4efa83fb7ea747956a48cf4",
        "k": 13,
    },
    "mint": {
        "contract": "OpenZeppelinPort.ConfidentialToken",
        "entrypoint": "mint",
        "circuitSha256": "e883e2521fbf62afc304cc820ad823adde4e98e4de59e051b6687374c1980ea5",
        "impactSha256": "d064281e5d7e2085246351c85379a8190086e481725df30442055bdb9fa1385b",
        "proverSha256": "b52e0fc3af18f2975e6a31970c34ae6ce63fb3e4a075b0d4aa6e64192a9204cb",
        "verifierSha256": "0e22dd3e1b8a3168dfa9ce294ef5ce342c97d21877f6773df28a9549b9fc1633",
        "k": 15,
    },
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_funded_report(report, adapter, revision, compiler, profile_sha256, artifacts):
    require(report["compilerRevision"] == revision, "different replay revisions")
    operations = report["operations"]
    roles = adapter["OPERATION_ORDER"]
    require(isinstance(operations, list) and len(operations) == len(roles),
            "unexpected funded operations")
    expected = {}
    for role, operation in zip(roles, operations, strict=True):
        spec = PINS[role]
        # The reviewed capture supplies the revision-specific manifest digest.
        expected[role] = {
            "entrypoint": spec["entrypoint"],
            "compilerDigest": compiler,
            "manifestSha256": operation["manifestSha256"],
            "circuitSha256": spec["circuitSha256"],
            "impactSha256": spec["impactSha256"],
            "profileSha256": profile_sha256,
            "verifierSha256": spec["verifierSha256"],
            "k": spec["k"],
            "srsSha256": adapter["SRS"][spec["k"]],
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


def recorded_capture(record):
    """Return the funded report and its DUST observation when their joint pin holds."""
    encode = DUST["canonical_bytes"]
    capture = (b"NOCTIUM_MINT_DUST_PUBLIC=" + encode(record["dust"]) + b"\n" +
               b"NOCTIUM_MINT_FUNDED_PUBLIC=" + encode(record["funded"]) + b"\n")
    return DUST["read_capture"](capture, FUNDED_PIN)


def write_funded_report(record, path):
    """Write the checked funded report for the Lean comparison and return its digest."""
    report, _ = recorded_capture(record)
    data = DUST["canonical_bytes"](report)
    path.write_bytes(data)
    return hashlib.sha256(data).hexdigest()


def verify(record, artifacts=None):
    """Recover exact producer bytes and bind the shared revision to its Git objects."""
    require(set(record) == {"schemaVersion", "nonfunded", "funded", "dust", "sourceSha256"} and
            type(record["schemaVersion"]) is int and record["schemaVersion"] == 1, "wrong evidence schema")
    encode = DUST["canonical_bytes"]
    nonfunded = encode(record["nonfunded"]) + b"\n"
    require(hashlib.sha256(nonfunded).hexdigest() == NONFUNDED_PIN, "nonfunded evidence changed")
    report, dust = recorded_capture(record)
    evidence = CHECKER["child_runner_evidence"](nonfunded.decode("utf-8"))
    reviewed = CHECKER["validate_nonfunded_record"](evidence)
    sources = record["sourceSha256"]
    require(hashlib.sha256(encode(sources)).hexdigest() == SOURCE_PIN,
            "historical source or tool pins changed")
    profile_sha256 = sources[PROFILE]
    checkout = HERE.parents[1]
    compiler = CHECKER["compiler_digest"](checkout, reviewed["revision"])
    check_funded_report(report, DUST["ADAPTER"], reviewed["revision"], compiler, profile_sha256,
                        reviewed["freshArtifactSha256"])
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
    parser.add_argument("--funded-report", type=Path, metavar="FILE",
                        help="only write the checked funded report to FILE and print its digest")
    args = parser.parse_args()
    try:
        record = CHECKER["load_report"](RECORD)
        if args.funded_report is not None:
            print(write_funded_report(record, args.funded_report))
            return
        result = verify(record, args.artifacts)
    except (OSError, ValueError, RuntimeError, TypeError, LookupError) as error:
        parser.error(str(error))
    print(json.dumps(result, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
