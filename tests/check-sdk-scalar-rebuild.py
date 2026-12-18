#!/usr/bin/env python3
"""Exercise the cold build's closed inventory checks without rebuilding."""
import argparse
import json
from pathlib import Path
import runpy
import tempfile

ROOT = Path(__file__).resolve().parents[1]
REBUILD = runpy.run_path(str(ROOT / "scripts/proofs/rebuild-sdk-scalar.py"))
verify = REBUILD["verify_inventory"]


def refuses(*args, check=verify):
    try:
        check(*args)
    except ValueError:
        return
    raise ValueError("unreviewed build output accepted")


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name in ("report", "witness", "constructor"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    registry = REBUILD["VERIFY"]["checked"](args.report / "sdk-registry.json", REBUILD["SDK"]["registry_pin"])
    sources = {"WitnessSource": args.witness, "ConstructorPreflight": args.constructor}
    base = ROOT / "build/experiments"
    base.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=base, prefix="sdk-inventory-test.") as name:
        scratch = Path(name)
        reviewed = REBUILD["reviewed_reports"]
        reports = reviewed(args.report)
        for file, data in reports.items():
            (scratch / file).write_bytes(data)
        for file, data in reports.items():
            (scratch / file).write_bytes(data + b" ")
            refuses(scratch, check=reviewed)
            (scratch / file).write_bytes(data)
        if reviewed(scratch) != reports:
            raise ValueError("different proof reports")
        witness, ctor = scratch / "WitnessSource", scratch / "ConstructorPreflight"
        expected = {}
        # Downstream runs also produce proof-system binaries. Copy only the
        # compiler outputs under test, then introduce each extra path ourselves.
        for row in json.loads(registry)["sources"]:
            group = row["source"]
            files = {**row["files"], "noctium.json": row["manifestSha256"]}
            for file, pin in files.items():
                dest = scratch / group / file
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes((sources[group] / file).read_bytes())
                expected[group + "/" + file] = pin
        if verify(registry, witness, ctor) != expected or len(expected) != 27:
            raise ValueError("incomplete compiler inventory")
        refuses(registry + b" ", witness, ctor)
        refuses(registry, ctor, witness)
        for file in expected:
            path = scratch / file
            original = path.read_bytes()
            path.write_bytes(original + b" ")
            refuses(registry, witness, ctor)
            path.unlink()
            refuses(registry, witness, ctor)
            path.write_bytes(original)
        for root in (witness, ctor):
            extra = root / "unreported"
            extra.touch()
            refuses(registry, witness, ctor)
            extra.unlink()
            extra.mkdir()
            refuses(registry, witness, ctor)
            extra.rmdir()
            manifest = root / "noctium.json"
            moved = manifest.rename(scratch / "same-bytes")
            manifest.symlink_to(moved)
            refuses(registry, witness, ctor)
            manifest.unlink()
            moved.rename(manifest)
        alias = scratch / "alias"
        alias.symlink_to(witness, target_is_directory=True)
        refuses(registry, alias, ctor)
        if verify(registry, witness, ctor) != expected:
            raise ValueError("failed to restore original inventory")
    print("SDK inventory verified, 27 altered files, 27 omissions and both modified reports rejected")


if __name__ == "__main__":
    main()
