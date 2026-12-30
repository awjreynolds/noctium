#!/usr/bin/env python3
"""Write the digests of one finished PrivateClaim run, read from its own files, not from its records."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parents[2]
PINS = runpy.run_path(str(ROOT / "scripts/record_pins.py"))
FILES = {
    "private-claim-current": "records/private-claim-current.json",
    "private-claim-restored": "records/private-claim-restored.json",
    "specification": "public/specification.json",
    "helper": "helper/audit_claim_deployment",
    "helperProvenance": "public/helper-provenance.json",
    "sourceProvenance": "public/helper-source-commit.json",
    "archiveReport": "public/database-archive.json",
    "materialManifest": "material/manifest.json",
    "keygenInvocation": "material/keygen-invocation.json",
    "nativeManifest": "material/native-bundle/manifest.json",
    "proverKey": "material/keygen/claim.prover",
    "verifierKey": "material/keygen/claim.verifier",
    "deployment": "execution/deployment.json",
    "audit": "audit/audit.json",
    "restoredAudit": "restored-audit/audit.json",
    "reconstructedAudit": "reconstructed-audit/audit.json",
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def pins_of_run(run, ledger):
    pins = {name: digest((run / path).read_bytes()) for name, path in FILES.items()}
    pins["ledgerReview"] = digest(ledger)
    deployment = json.loads((run / FILES["deployment"]).read_bytes())["deployment"]
    pins["initialState"] = digest(bytes(deployment["receipt"]["contractState"]))
    source = json.loads((run / FILES["sourceProvenance"]).read_bytes())
    archive = json.loads((run / FILES["archiveReport"]).read_bytes())
    return pins | {"runtimeSourceCommit": source["runtimeSourceCommit"], "runtimeSourceTree": source["runtimeSourceTree"],
                   "archive": archive["archiveSha256"], "archiveBytes": archive["archiveBytes"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path)
    try:
        pins = pins_of_run(parser.parse_args().run, (ROOT / "docs/development/private-claim-ledger-review-2026-12-18.json").read_bytes())
        PINS["save"]("private-claim", pins, names=PINS["CLAIM"])
        (ROOT / PINS["PINS"] / "private-claim-manifest.sha256").write_text(pins["nativeManifest"])
    except (OSError, ValueError, KeyError, TypeError) as error:
        sys.exit(f"no pins written for this claim run: {error}")
    print(f"record pins of private-claim: {len(pins)} values of this run")


if __name__ == "__main__":
    main()
