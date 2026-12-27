#!/usr/bin/env python3
"""Check the source-generated plan and public snapshot pins used by Android tests."""

import hashlib
import json
from pathlib import Path
import sys


MANIFEST = Path(__file__).with_name("collection-pages-fixture.json")
EXPECTED_STATE = [
    {"kind": {"map": ["Native", "Bool"]}, "name": "flags"},
    {"kind": {"tree": {"set": "Bytes<32>"}}, "name": "members"},
    {"kind": {"tree": {"list": {"scalar": "Native"}}}, "name": "values"},
]


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def check_file(path: Path, expected: dict[str, str], label: str) -> bytes:
    if path.name != expected["file"]:
        raise ValueError(f"{label}: expected {expected['file']}, got {path.name}")
    data = path.read_bytes()
    actual = sha256(data)
    if actual != expected["sha256"]:
        raise ValueError(f"{label}: SHA-256 mismatch, got {actual}")
    return data


def main() -> int:
    if len(sys.argv) != 6:
        print(
            "usage: check-collection-pages-fixture.py SOURCE PLAN LIST_SNAPSHOT_DIR MAP_SNAPSHOT_DIR SET_SNAPSHOT_DIR",
            file=sys.stderr,
        )
        return 2
    source, plan_path, snapshot_dir, map_snapshot_dir, set_snapshot_dir = map(Path, sys.argv[1:])
    try:
        manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
        if manifest.get("schemaVersion") != 1:
            raise ValueError("fixture manifest has an unsupported schema")
        check_file(source, manifest["source"], "Lean source")
        plan_bytes = check_file(plan_path, manifest["plan"], "source-generated plan")
        plan = json.loads(plan_bytes)
        if (plan.get("contractName") != "AndroidCollectionPages"
                or plan.get("entrypoint") != "inspect"
                or plan.get("target") != "midnight-ledger-10-zkir-4.0.0-rc.2"
                or plan.get("targetProfile", {}).get("name") != plan.get("target")
                or plan.get("state") != EXPECTED_STATE):
            raise ValueError("source-generated plan has the wrong contract or profile")
        for name, entry in manifest["snapshots"].items():
            check_file(snapshot_dir / entry["file"], entry, f"{name} snapshot")
        for name, entry in manifest["mapSnapshots"].items():
            check_file(map_snapshot_dir / entry["file"], entry, f"{name} Map snapshot")
        for name, entry in manifest["setSnapshots"].items():
            check_file(set_snapshot_dir / entry["file"], entry, f"{name} Set snapshot")
    except (OSError, KeyError, TypeError, ValueError, json.JSONDecodeError) as error:
        print(f"Android collection fixture: {error}", file=sys.stderr)
        return 1
    print("Android collection fixture: source, plan and snapshot pins match")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
