#!/usr/bin/env python3
"""Project the retained four-host K9 report onto SDK qualification requirements."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import runpy
import tomllib

ROOT = Path(__file__).resolve().parents[2]
REPORT_PATH = "docs/development/private-claim-hosts-all-2026-12-26.json"
REPORT_PIN = "1acb184d2a938ee383b9c5a7829dd00248c3e7932ccf5567bf4af4cdbb3da895"
TARGET_PATH = "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
# The comparison describes the checkout and supplies no binary build attestation.
PUBLICATION_PINS = {
    TARGET_PATH: "3fbf0838a7af4a60eed2ec47f8148c789ab5d3ab76f281a688ac38abe54be871",
    "runtime/Cargo.toml": "45acdf103fc10aa41b4a32a36aa2b3e5733f0bc11a69dcfe49000240197db12c",
    "runtime/Cargo.lock": "f69f2fc71880e48b207c21ae90de6d0b5568a73a793c458f915d35571d8db59f",
    "scripts/zkir/package-lock.json": "d3e8aa8918bbff2e10f81fac2005ba640b2d989e05c2405e9ebd954d475637a8",
}
HOST = runpy.run_path(str(ROOT / "tests/check-private-claim-hosts.py"))
AUDIT = runpy.run_path(str(ROOT / "tests/check-private-claim-current.py"))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def checkout_dependencies(files, material):
    target = HOST["parse"](files[TARGET_PATH])
    require(sha256(files[TARGET_PATH]).hexdigest() == PUBLICATION_PINS[TARGET_PATH],
            "changed K9 target profile")
    manifest = tomllib.loads(files["runtime/Cargo.toml"].decode())
    lock = tomllib.loads(files["runtime/Cargo.lock"].decode())
    selected = {}
    for alias, revision in (("zkir", material["nativeSourceRevision"]),
                            ("ledger", material["ledgerRevision"])):
        dep = manifest["dependencies"][alias]
        source = f"git+{dep['git']}?tag={dep['tag']}#{revision}"
        matches = [p for p in lock["package"] if p["name"] == dep["package"] and p.get("source") == source]
        require(len(matches) == 1, f"wrong {alias} lock source")
        selected[alias] = {"source": source, "crateVersion": matches[0]["version"]}
    require(target["name"] == HOST["PROFILE"]
            and target["nativeSource"]["revision"] == material["nativeSourceRevision"]
            and target["nativeSource"]["declaredCrateVersion"] == selected["zkir"]["crateVersion"],
            "target profile does not match reviewed fixture")
    npm = HOST["parse"](files["scripts/zkir/package-lock.json"])["packages"]
    ledger = npm["node_modules/@midnightntwrk/ledger-v10"]
    require(npm[""]["dependencies"]["@midnightntwrk/ledger-v10"] == ledger["version"] == "1.0.0-rc.2",
            "wrong Node fixture ledger version")
    return {"native": selected, "nodeFixtureLedgerVersion": ledger["version"]}


def project(raw, files):
    require(sha256(raw).hexdigest() == REPORT_PIN, "changed four-host K9 report")
    report = HOST["parse"](raw)
    HOST["check"](raw, mode="all", report_sha256=REPORT_PIN,
                  android_aar_sha256=report["hosts"]["android"]["binaries"]["androidAar"],
                  cpp_library_sha256=report["hosts"]["cpp"]["binaries"]["cppRuntime"])
    record = AUDIT["read"](AUDIT["CURRENT"], HOST["RECORD"])
    AUDIT["check"](record, AUDIT["read"](AUDIT["LEDGER"], AUDIT["LEDGER_PIN"]))
    source = record["audit"]["sourceAudit"]
    return {
        "subject": {key: report[key] for key in ("operation", "profile", "k")},
        "reportSha256": REPORT_PIN,
        "fixtureAuthority": {key: source[key] for key in ("sourceCommit", "sourceTree")},
        "hostPlatforms": {host: row["platform"] for host, row in report["hosts"].items()},
        "proofVerification": "Four SDK self-verifications on separate fresh local deployments.",
        "stateReplay": "Rust reproduced the retained audited states without Node.",
        "checkoutDependencies": checkout_dependencies(files, record["material"]),
        "publicationInputMatches": {path: sha256(files[path]).hexdigest() == pin
                                    for path, pin in PUBLICATION_PINS.items()},
        "hostBinaryProvenanceChecked": False,
        "openRequirements": {
            "hostBinaryProvenance": "Bind the observed binaries to exact source, dependency and toolchain inputs.",
            "crossHostABI": "Check ordered values, common statements, and wrong-profile and malformed inputs.",
            "independentProofVerification": "Verify cross-host proofs with a separately pinned verifier.",
            "witnessToReceipt": "Check approval, funding, submission, finalized observation and interrupted recovery.",
            "embedded": "Check physical device budgets, measured peaks, p95 latency, receipt refusal and recovery.",
            "releaseProfile": "Select supported host and target pairs and apply their ABI, receipt and review gates.",
        },
        "releaseApproved": False,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.parse_args()
    try:
        files = {path: (ROOT / path).read_bytes() for path in PUBLICATION_PINS}
        print(json.dumps(project((ROOT / REPORT_PATH).read_bytes(), files), indent=2, sort_keys=True))
    except (OSError, ValueError, KeyError, TypeError, IndexError):
        parser.exit(2, "Invalid retained K9 host conformance input\n")


if __name__ == "__main__":
    main()
