#!/usr/bin/env python3
"""Compare independently pinned public records from two same-revision mint replays."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
RECORD = HERE.parents[1] / "docs/development/mint-replays-2026-12-26.json"
RECORD_PINS = runpy.run_path(str(HERE.parent / "record_pins.py"))
PINS_OF_RECORD = RECORD_PINS["load"]("mint-replays", RECORD_PINS["MINT"])
SOURCE_PIN = PINS_OF_RECORD["source"]
NONFUNDED_PIN = PINS_OF_RECORD["nonfunded"]
FUNDED_PIN = PINS_OF_RECORD["funded"]
DUST = runpy.run_path(str(HERE / "check-funded-mint-dust.py"))
CHECKER = runpy.run_path(str(HERE / "check-confidential-token-mint-case.py"))
PROFILE = "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
MINT = "OpenZeppelinPort.ConfidentialToken.mint"
PINS = {
    "caller": {
        "contract": "OpenZeppelinPort.TokenMinter",
        "entrypoint": "claimMint",
        "circuitSha256": "9bd9c7e3418e11db2a486705438f505da8f0e5d44fa81551964580aab8172e23",
        "impactSha256": "20fdef88be3ca791d94648bda3d593be70c0b7165d382dc0eb0123d29fc96b55",
        "proverSha256": "79bafcae613e732c1049f471a3644f0cb4b702075846785daba1e9b972da5e61",
        "verifierSha256": "0d3f540f456585849c9f5869c78d9821a96444906c0b5269a05cfdc726f855cc",
        "k": 9,
    },
    "register": {
        "contract": "OpenZeppelinPort.ConfidentialToken",
        "entrypoint": "registerWithKey",
        "circuitSha256": "587537acc38d5e48362b0444c397cfd17d4e498fff60ff7b09a41293a1000977",
        "impactSha256": "f982c32819b69b3234a618cda378b50ea74f2afbce5bf73e9a304acb64d6edee",
        "proverSha256": "3c2bfeb95fad61b8b4526cdd52dc00ec9ab60d096dc7f4584293d4d11de76d30",
        "verifierSha256": "a6cb7949a73503a01c71d78260fcf37a4435e125515369173c81dba608c3cdd7",
        "k": 13,
    },
    "mint": {
        "contract": "OpenZeppelinPort.ConfidentialToken",
        "entrypoint": "mint",
        "circuitSha256": "e883e2521fbf62afc304cc820ad823adde4e98e4de59e051b6687374c1980ea5",
        "impactSha256": "d064281e5d7e2085246351c85379a8190086e481725df30442055bdb9fa1385b",
        "proverSha256": "e58a888b622d5d954f86459765429f129d40bfb47e0a60aa50eee31bd767fc58",
        "verifierSha256": "1554ffa150762a2cb616184a5f014af4cba965457776a7a1d0dc2ea834dee1a6",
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


def recorded_capture(record, pin=None):
    """Return the funded report and its DUST observation when their joint pin holds."""
    encode = DUST["canonical_bytes"]
    capture = (b"NOCTIUM_MINT_DUST_PUBLIC=" + encode(record["dust"]) + b"\n" +
               b"NOCTIUM_MINT_FUNDED_PUBLIC=" + encode(record["funded"]) + b"\n")
    return DUST["read_capture"](capture, pin or FUNDED_PIN)


def write_funded_report(record, path):
    """Write the checked funded report for the Lean comparison and return its digest."""
    report, _ = recorded_capture(record)
    data = DUST["canonical_bytes"](report)
    path.write_bytes(data)
    return hashlib.sha256(data).hexdigest()


def verify(record, artifacts=None, *, pins=None):
    """Recover exact producer bytes and bind the shared revision to its Git objects."""
    pins = pins or {"source": SOURCE_PIN, "nonfunded": NONFUNDED_PIN, "funded": FUNDED_PIN}
    require(set(record) == {"schemaVersion", "nonfunded", "funded", "dust", "sourceSha256"} and
            type(record["schemaVersion"]) is int and record["schemaVersion"] == 1, "wrong evidence schema")
    encode = DUST["canonical_bytes"]
    nonfunded = encode(record["nonfunded"]) + b"\n"
    require(hashlib.sha256(nonfunded).hexdigest() == pins["nonfunded"], "nonfunded evidence changed")
    report, dust = recorded_capture(record, pins["funded"])
    evidence = CHECKER["child_runner_evidence"](nonfunded.decode("utf-8"))
    reviewed = CHECKER["validate_nonfunded_record"](evidence)
    sources = record["sourceSha256"]
    require(hashlib.sha256(encode(sources)).hexdigest() == pins["source"],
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
        "nonfundedRecordSha256": pins["nonfunded"],
        "fundedCaptureSha256": pins["funded"],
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
