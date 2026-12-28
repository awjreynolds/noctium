#!/usr/bin/env python3
"""Compare a directory of new SDK readbacks with the current records and summarize it."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
COVERAGE = runpy.run_path(str(HERE / "sdk-operation-coverage.py"))
NAMED = COVERAGE["CONFORMANCE"]["NAMED"]


def summarize(directory):
    verified = {name: {"operation": report["operation"], "count": report["count"],
                       "sha256": hashlib.sha256(NAMED["render"](report)).hexdigest()}
                for name, report in COVERAGE["check_readbacks"](directory, live=True).items()}
    return {"schemaVersion": 1, "releaseCredit": False, "readbacks": verified,
            "totalCount": sum(item["count"] for item in verified.values())}


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--first-pass", action="store_true")
    args = parser.parse_args()
    try:
        if args.first_pass:
            if args.directory.name != "readbacks":
                raise ValueError("expected the readbacks of the fresh run")
            runpy.run_path(str(HERE / "write-sdk-readbacks.py"))["measured"](args.directory.parent)
            return
        summary = summarize(args.directory)
    except (OSError, ValueError) as error:
        parser.exit(1, f"{parser.prog}: {error}\n")
    print(json.dumps(summary, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
