#!/usr/bin/env python3
"""Replay the fixed ScalarWitness elaboration theorem against a trusted model."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

KERNEL = Path(__file__).resolve().with_name("AuditSDKScalarRegistration.lean")
MAX_EXPORT_BYTES = 256 * 1024 * 1024


def snapshot(source, target):
    if source.is_symlink() or not source.is_file():
        raise ValueError("expected a regular export file")
    digest = hashlib.sha256()
    size = 0
    with source.open("rb") as incoming, target.open("xb") as outgoing:
        while block := incoming.read(1024 * 1024):
            size += len(block)
            if size > MAX_EXPORT_BYTES:
                raise ValueError("export_limit")
            digest.update(block)
            outgoing.write(block)
    return digest.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--model-export", required=True, type=Path)
    parser.add_argument("--trusted-model-sha256", required=True)
    parser.add_argument("--proof-export", required=True, type=Path)
    args = parser.parse_args()
    if not re.fullmatch(r"[0-9a-f]{64}", args.trusted_model_sha256):
        parser.error("expected a lowercase SHA-256 digest")
    try:
        # Replay the exact private snapshots whose bytes were hashed.
        with tempfile.TemporaryDirectory(prefix="sdk-scalar-registration.") as tmp:
            model, proof = Path(tmp) / "model.ndjson", Path(tmp) / "proof.ndjson"
            model_pin = snapshot(args.model_export, model)
            if model_pin != args.trusted_model_sha256:
                raise ValueError("wrong trusted model digest")
            proof_pin = snapshot(args.proof_export, proof)
            result = subprocess.run(["lean", "--run", KERNEL, model, proof],
                                    stdout=subprocess.PIPE, check=True, timeout=600)
            record = json.loads(result.stdout)
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        parser.exit(1, f"ScalarWitness elaboration audit rejected: {error}\n")
    print(json.dumps({
        "operation": "TypedWitness.ScalarWitness.claim", "entrypointIndex": 0,
        "trustedModelSha256": model_pin, "proofExportSha256": proof_pin, "roleRecord": record,
    }, sort_keys=True))


if __name__ == "__main__":
    main()
