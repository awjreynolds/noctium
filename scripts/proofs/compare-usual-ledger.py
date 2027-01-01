#!/usr/bin/env python3
"""Compare the saved calls of a usual-network run with the same calls in Compact's JavaScript.

  compare-usual-ledger.py RECORD           fail after any difference
  compare-usual-ledger.py --write RECORD   also write docs/compatibility/compact-ledger.json

The record must be of the checked out commit. The pinned Compact compiler and runtime must be
installed: python3 -B scripts/compact_tools.py --install
"""
import argparse
import json
from pathlib import Path
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
TRACE = runpy.run_path(str(ROOT / "scripts/proofs/usual-trace.py"))
TOOLS = runpy.run_path(str(ROOT / "scripts/compact_tools.py"))
COMPARE = ROOT / "tests/compact/usual/ledger.mjs"


def main():
    parser = argparse.ArgumentParser(description=__doc__.partition("\n")[0])
    parser.add_argument("--write", action="store_true", help="keep the result for the public page")
    parser.add_argument("record", type=Path)
    args = parser.parse_args()
    try:
        record = TRACE["read"](args.record)
        TRACE["check"](record, TRACE["pins"]())
        tools = TOOLS["compact_tools"]()
    except (ValueError, KeyError, TypeError, OSError, TOOLS["ToolError"]) as error:
        sys.exit(f"usual ledger comparison: {error}")
    with TemporaryDirectory() as name:
        steps = Path(name) / "plan.json"
        steps.write_text(json.dumps(TRACE["plan"](record["capture"]["deadline"])))
        mode = ["--write"] if args.write else []
        result = subprocess.run(["node", COMPARE, *tools, steps, args.record.resolve(), *mode],
                                cwd=ROOT, check=False)
    if result.returncode:
        sys.exit("usual ledger comparison: a difference or an error, read the text above")
    print("PASS each saved call gives the same public result in Compact's JavaScript")


if __name__ == "__main__":
    main()
