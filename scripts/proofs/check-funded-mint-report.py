#!/usr/bin/env python3
"""Audit public funded-mint evidence against three retained operation bundles."""
import argparse
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
REPORT = ROOT / "docs/development/funded-mint-receipts.json"
REPORT_PIN = "45fc4247e524808bbbc35f1e60f161c5abef5c7877e483ee21ffd63150141cca"
ROLES = (("caller", "claimMint"), ("register", "registerWithKey"), ("mint", "mint"))
MANIFEST_PINS = (
    "892b140f3f6ddcd6cd2e8130e8e5579ac52305fd5e581e466dc239d5431dbac9",
    "39c8615816571d27dc1e33b824112a15f4444fab5c631688b105ac96b91f9810",
    "a501c7c89b57c37765b610b4d839df56b711d2504ae1f14b05a5edc65d445570",
)
SRS_PINS = (
    "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd",
    "d3324910969c4cc54143b8045b649e5c3a4bd5fb7b8f85fe1b770f640ce1c803",
    "724c7c3d779148bb113c7ee9c034b2f27db16e6bdf315fde90105a9bad00b1de",
)
GENESIS = "823383ec0302be8417cfcbcc62f21df08f4047bca37aaea89e3f54b550ebae1d"
PROFILE = "midnight-ledger-9-zkir-3.2.1"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def audit(report_path, bundles, enforce_pin=True):
    raw_report = report_path.read_bytes()
    if enforce_pin:
        require(digest(raw_report) == REPORT_PIN, "report pin")
    report = json.loads(raw_report)
    require(report.get("version") == 1 and len(report.get("operations", [])) == 3,
            "report schema or operation count")
    require(set(report.get("receipts", {})) == {
        "deployCaller", "deployToken", "registerWithKey", "claimMintAndMint"},
        "receipt set")
    for index, ((role, operation), directory) in enumerate(zip(ROLES, bundles)):
        record = report["operations"][index]
        raw = (directory / "manifest.json").read_bytes()
        manifest = json.loads(raw)
        require(digest(raw) == MANIFEST_PINS[index] == record["manifestSha256"],
                role + " manifest pin")
        require(manifest["profile"] == PROFILE and
                manifest["compiler"]["sourceRevision"] == record["compilerRevision"] and
                record["entrypoint"] == operation, role + " identity")
        require(manifest["ledgerRevision"] == "a2b30128ca4b660b73a068e29b56b48ede8c9a74" and
                manifest["zkirRevision"] == "7a51b3385bbf4bce3604df87a7c70867c9ab43c0",
                role + " upstream revisions")
        members = {entry["role"]: entry for entry in manifest["entries"]}
        for entry in manifest["entries"]:
            member = (directory / entry["path"]).resolve()
            require(member.is_relative_to(directory.resolve()), role + " member path")
            data = member.read_bytes()
            require(len(data) == entry["size"] and digest(data) == entry["sha256"],
                    role + " member digest")
        for field, member_role in (("circuitSha256", "circuit"),
                                   ("impactSha256", "plan"),
                                   ("profileSha256", "profile"),
                                   ("verifierSha256", "verifierKey")):
            require(record[field] == members[member_role]["sha256"], role + " " + field)
        require(record["srsSha256"] == SRS_PINS[index] and
                record["k"] == (9, 13, 15)[index], role + " parameters")
        srs = directory.parent / "params" / f"bls_midnight_2p{record['k']}"
        require(digest(srs.read_bytes()) == SRS_PINS[index], role + " SRS bytes")
    receipts = report["receipts"]
    token = receipts["deployToken"]["contractAddress"]
    caller = receipts["deployCaller"]["contractAddress"]
    require(token != caller and len(token) == len(caller) == 64, "contract addresses")
    order = ("deployToken", "deployCaller", "registerWithKey", "claimMintAndMint")
    require([receipts[name]["event"] for name in order] == ["Deploy", "Deploy", "Call", "Call"],
            "receipt events")
    require([receipts[name]["contractAddress"] for name in order] ==
            [token, caller, token, caller], "receipt address order")
    heights = [receipts[name]["inclusionHeight"] for name in order]
    require(heights == sorted(set(heights)), "receipt inclusion order")
    require(set(receipts["claimMintAndMint"]["secondaryStateSha256"]) == {token},
            "composed token state")
    for name in order:
        receipt = receipts[name]
        chain = receipt["chain"]
        require(chain["genesis"] == GENESIS and chain["profile"] == PROFILE and
                chain["specVersion"] == 2_001_100 and chain["transactionVersion"] == 4,
                name + " chain")
        require(receipt["finalizedHeight"] >= receipt["inclusionHeight"], name + " finality")
        for field in ("inclusionHash", "finalizedHash", "extrinsicBlake2b256",
                      "transactionId", "intentId", "stateSha256", "ledgerParametersSha256"):
            value = receipt[field]
            require(isinstance(value, str) and len(value) == 64 and
                    all(c in "0123456789abcdef" for c in value), name + " " + field)
    require(len({receipts[name]["transactionId"] for name in order}) == 4,
            "transaction identity reuse")
    return {"status": "passed", "reportSha256": digest(raw_report),
            "bundleManifests": list(MANIFEST_PINS), "inclusionHeights": heights,
            "scope": "public report and retained bundle integrity; no independent chain observation"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundles", type=Path, help="directory with caller, register and mint bundles")
    parser.add_argument("--report", type=Path, default=REPORT)
    args = parser.parse_args()
    try:
        result = audit(args.report, [args.bundles / (role + "-bundle") for role, _ in ROLES])
    except (OSError, ValueError, KeyError, TypeError) as error:
        result = {"status": "failed", "reason": str(error)}
    print(json.dumps(result, sort_keys=True))
    raise SystemExit(result["status"] != "passed")
