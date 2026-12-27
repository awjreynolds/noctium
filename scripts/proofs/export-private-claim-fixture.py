#!/usr/bin/env python3
"""Check or stage the reviewed public K9 receipt inputs without running a ledger."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil

import private_claim_handoff as handoff


EXPERIMENTS = handoff.ROOT / "build/experiments"
BUNDLE = "material/native-bundle"
INPUT_COUNT = 24
SOURCE_PROVENANCE_PIN = "68f8b3c58022779bd5ef0928abc8ff844a7e2973a3993b6e0a05f58b03301b47"


def raw_pins(raw, record):
    material = record["material"]
    manifest_path = raw / BUNDLE / "manifest.json"
    handoff.require(handoff.file_pin(manifest_path) == material["manifestSha256"], "export manifest digest")
    manifest = handoff.K9["read"](manifest_path, material["manifestSha256"])
    pins = {
        "public/specification.json": record["specificationSha256"],
        "public/helper-provenance.json": record["helperProvenanceSha256"],
        "public/helper-source-commit.json": SOURCE_PROVENANCE_PIN,
        "public/native-toolchain.json": record["specification"]["nativeToolchainSha256"],
        "material/verified-authority.json": record["specification"]["authoritySha256"],
        "material/manifest.json": record["materialManifestSha256"],
        "material/keygen-invocation.json": record["keygenInvocationSha256"],
        "material/chain.params": record["specification"]["ledgerParametersSha256"],
        BUNDLE + "/manifest.json": material["manifestSha256"],
        "material/keygen/claim.prover": material["proverKeySha256"],
        "material/keygen/claim.verifier": material["verifierKeySha256"],
        "execution/deployment.json": record["deploymentSha256"],
        "audit/audit.json": record["auditSha256"],
        "params/bls_midnight_2p9": material["srsSha256"],
        # This exact synthetic fixture hash is the only allowed path in private/.
        "private/synthetic-claim.json": handoff.K9["SYNTHETIC"],
    }
    for entry in manifest["entries"]:
        name = entry["path"]
        path = BUNDLE + "/" + name
        handoff.require(not {"", ".", ".."}.intersection(name.split("/")), "manifest path components")
        handoff.require("\\" not in name, "manifest path separator")
        handoff.require(path not in pins, "duplicate manifest path")
        handoff.require(handoff.digest(entry["sha256"]), "manifest entry digest")
        pins[path] = entry["sha256"]
    handoff.require(len(pins) == INPUT_COUNT, "fixture input count")
    return pins


def verify_files(root, pins):
    handoff.require(root.is_dir() and root.resolve(strict=True) == root, "fixture directory")
    for name, expected in pins.items():
        handoff.require(handoff.file_pin(root / name) == expected, "fixture file digest")


def validate(raw, funding_cache=None):
    handoff.require(raw.is_dir() and raw.resolve(strict=True) == raw, "raw fixture directory")
    record = handoff.reviewed_record()
    pins = raw_pins(raw, record)
    # Refuse changed bytes and links before giving paths to the provenance checker.
    verify_files(raw, pins)
    handoff.require(handoff.K9["audit"](raw) == record, "fixture audit")
    if funding_cache is not None:
        funding_pins = {"bls_midnight_2p12": handoff.FUNDING["SRS"][12], **handoff.FUNDING["DUST"]}
        verify_files(funding_cache, funding_pins)
    return pins, record["material"]["manifestSha256"]


def export(raw, output, pins):
    output.mkdir(mode=0o700)
    try:
        for name, expected in pins.items():
            handoff.copy_pinned(raw / name, output / name, expected)
        entries = list(output.rglob("*"))
        handoff.require(all(path.resolve(strict=True) == path for path in entries), "export file links")
        handoff.require({path.relative_to(output).as_posix() for path in entries if path.is_file()} == pins.keys(), "export file set")
        handoff.require(validate(output)[0] == pins, "exported pins")
    except BaseException:
        shutil.rmtree(output)
        raise


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--raw", required=True, type=Path)
    parser.add_argument("--funding-cache", type=Path, help="check K12 and DUST files in a separate local cache")
    parser.add_argument("--export", metavar="EXPERIMENT_NAME",
                        help="copy the 24 reviewed inputs to a new directory under build/experiments")
    args = parser.parse_args()
    if args.export is not None and not re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9._-]{0,95}", args.export):
        parser.error("--export requires a simple experiment name")
    os.umask(0o077)
    raw = args.raw.absolute()
    cache = args.funding_cache.absolute() if args.funding_cache is not None else None
    try:
        pins, manifest = validate(raw, cache)
        report = {"checkedFiles": len(pins), "manifestSha256": manifest, "fundingCacheChecked": cache is not None}
        if args.export is not None:
            handoff.require(EXPERIMENTS.resolve() == EXPERIMENTS, "experiments path")
            EXPERIMENTS.mkdir(parents=True, exist_ok=True)
            output = EXPERIMENTS / args.export
            export(raw, output, pins)
            report["export"] = output.relative_to(handoff.ROOT).as_posix()
    except (OSError, ValueError, RuntimeError, TypeError, LookupError):
        raise SystemExit("PrivateClaim K9 fixture validation or export failed") from None
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
