"""Refuse a Swift package that carries a test switch, a fault-injection hook or an unexpected file.

Recovery replays add their own lost-reply tests after packaging. A shipped hook that drops a
reply would let an application discard a live transaction's outcome.
"""
from pathlib import Path
import re
import sys

CONTENTS = {"CNoctium.xcframework", "LICENSE", "Package.swift", "Sources", "Tests"}
# Keep this pattern equal to faultSwitch in sdk/typescript/pack-files.mjs.
FAULT = re.compile(rb"(?:drop(?:ped)?|discard(?:ed)?|los[et]|inject)_?(?:submit|submission|ack|reply|fault)", re.I)
CONDITION = re.compile(rb"\bNOCTIUM_TEST_\w*|^[ \t]*#(?:else)?if\b.*\bNOCTIUM_(?!LOCALNET\b)\w+", re.M)


def check(package):
    contents = {path.name for path in package.iterdir()}
    if contents != CONTENTS:
        raise SystemExit(f"Unexpected Swift package contents: {', '.join(sorted(contents ^ CONTENTS))}")
    for path in sorted(package.rglob("*")):
        if path.is_file():
            data = path.read_bytes()
            found = FAULT.search(data) or CONDITION.search(data)
            if found:
                name = path.relative_to(package)
                raise SystemExit(f"Test switch {found[0].decode('latin1').strip()} in Swift package file {name}")


if __name__ == "__main__":
    check(Path(sys.argv[1]))
