#!/usr/bin/env python3
"""Verify and summarize a directory of current SDK readbacks offline."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
COVERAGE = runpy.run_path(str(HERE / "sdk-operation-coverage.py"))
NAMED = COVERAGE["CONFORMANCE"]["NAMED"]


def summarize(directory):
    root = COVERAGE["SDK"]["ROOT"]
    reports = {Path(spec["RUNTIME"]).name: (root / spec["RUNTIME"], spec["READBACK"])
               for spec in COVERAGE["READBACKS"]}
    expected_names = set(reports)
    actual_names = {path.name for path in directory.glob("sdk-*-readback.json")}
    if actual_names != expected_names:
        missing = ", ".join(sorted(expected_names - actual_names)) or "none"
        unexpected = ", ".join(sorted(actual_names - expected_names)) or "none"
        raise ValueError(f"wrong SDK readback inventory (missing {missing}, unexpected {unexpected})")

    COVERAGE["check_readbacks"](directory, live=True)
    verified = {}
    for name, (retained, pin) in sorted(reports.items()):
        raw = NAMED["read"](directory / name)
        if raw != NAMED["expected"](retained, pin):
            raise ValueError(f"SDK readback changed during verification: {name}")
        report = json.loads(raw)
        verified[name] = {"operation": report["operation"], "count": report["count"],
                          "sha256": hashlib.sha256(raw).hexdigest()}
    return {"schemaVersion": 1, "releaseCredit": False, "readbacks": verified,
            "totalCount": sum(item["count"] for item in verified.values())}


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    try:
        summary = summarize(args.directory)
    except (OSError, ValueError) as error:
        parser.exit(1, f"{parser.prog}: {error}\n")
    print(json.dumps(summary, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
