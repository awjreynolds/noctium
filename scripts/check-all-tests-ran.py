#!/usr/bin/env python3
"""Require that a Cargo test run passed every test of its program.

Usage: check-all-tests-ran.py LISTED RUN. LISTED is the output of the test program with --list, and
RUN its output with --include-ignored --color never. A run that leaves out, ignores or filters a
listed test fails.
"""
from pathlib import Path
import re
import sys

LISTED = re.compile(r"^(\S+): test$", re.M)
PASSED = re.compile(r"^test (\S+)(?: - should panic)? \.\.\. ok$", re.M)
RESULT = re.compile(r"^test result: .*$", re.M)


def problems(listing, run):
    listed, passed = set(LISTED.findall(listing)), set(PASSED.findall(run))
    if not listed:
        return ["the list names no test"]
    found = [f"{name} is listed and did not pass" for name in sorted(listed - passed)]
    found += [f"{name} passed and is not listed" for name in sorted(passed - listed)]
    whole = (f"test result: ok. {len(listed)} passed; 0 failed; 0 ignored; 0 measured; "
             "0 filtered out;")
    results = RESULT.findall(run)
    if len(results) != 1 or not results[0].startswith(whole):
        found.append(f"expected one result '{whole}', found {results}")
    return found


def main():
    listing, run = (Path(name).read_text() for name in sys.argv[1:])
    if found := problems(listing, run):
        sys.exit("\n".join(found))
    print(f"all {len(LISTED.findall(listing))} listed tests passed")


if __name__ == "__main__":
    main()
