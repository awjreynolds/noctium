#!/usr/bin/env python3
"""Project the retained four-host K9 report onto SDK qualification requirements."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import runpy
import tomllib

ROOT = Path(__file__).resolve().parents[2]
REPORT_PATH = "docs/development/private-claim-hosts-all-2026-12-18.json"
REPORT_PIN = "6fcebf5e64fd12e75855998c9c132c8deca5a6d995f31f879af3aad9bd819fe0"
TARGET_PATH = "profiles/midnight-ledger-9-zkir-3.2.1-target.json"
# File identities at report publication c0b6a29b73750e629163e9a139d3daf202bbe773.
# The comparison describes the checkout and supplies no binary build attestation.
PUBLICATION_PINS = {
    TARGET_PATH: "02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093",
    "runtime/Cargo.toml": "419107aaaa0ae685ce6d4e08e58dcb909aa4b03c2b5ad2b05934e01284e67267",
    "runtime/Cargo.lock": "4bc3c5b2ecef7ff69d5d600a310601ef19ca257bc077d1b5aa1bde9b75a2cd90",
    "scripts/zkir/package-lock.json": "7853ba146e5690b9200f84fdccb2bb439be6a2c9a337562f6e7d857254af6aed",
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
    for alias, revision in (("zkir-321", material["nativeSourceRevision"]),
                            ("ledger", material["ledgerRevision"])):
        dep = manifest["dependencies"][alias]
        require(dep["rev"] == revision, f"wrong {alias} manifest revision")
        source = f"git+{dep['git']}?rev={revision}#{revision}"
        matches = [p for p in lock["package"] if p["name"] == dep["package"] and p.get("source") == source]
        require(len(matches) == 1, f"wrong {alias} lock source")
        selected[alias] = {"source": source, "crateVersion": matches[0]["version"]}
    require(target["name"] == HOST["PROFILE"]
            and target["nativeSource"]["revision"] == material["nativeSourceRevision"]
            and target["nativeSource"]["declaredCrateVersion"] == selected["zkir-321"]["crateVersion"],
            "target profile does not match reviewed fixture")
    npm = HOST["parse"](files["scripts/zkir/package-lock.json"])["packages"]
    ledger = npm["node_modules/@midnight-ntwrk/ledger-v9"]
    require(npm[""]["dependencies"]["@midnight-ntwrk/ledger-v9"] == ledger["version"] == "1.0.2",
            "wrong Node fixture ledger version")
    return {"native": selected, "nodeFixtureLedgerVersion": ledger["version"]}


def project(raw, files):
    require(sha256(raw).hexdigest() == REPORT_PIN, "changed four-host K9 report")
    report = HOST["parse"](raw)
    HOST["check"](raw, mode="all", report_sha256=REPORT_PIN,
                  android_aar_sha256=report["hosts"]["android"]["binaries"]["androidAar"],
                  cpp_library_sha256=report["hosts"]["cpp"]["binaries"]["cppRuntime"])
    record = AUDIT["read"](AUDIT["CURRENT"], HOST["RECORD"])
    AUDIT["check"](record, AUDIT["read"](AUDIT["LEDGER"], AUDIT["LEDGER_PIN"]),
                   AUDIT["read"](AUDIT["HISTORICAL"]))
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
