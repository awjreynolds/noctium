#!/usr/bin/env python3
"""Compare every committed file that a checker of the SDK replay pins, and name each wrong pin.

The checkers and their pins come from replay-sdk-scalar.sh and the checkers themselves. This needs
no build, so the replay runs it first.
"""
import hashlib
from pathlib import Path
import re
import runpy
import sys

ROOT = Path(__file__).resolve().parents[2]
REPLAY = "scripts/proofs/replay-sdk-scalar.sh"
CHECKER = re.compile(r"scripts/proofs/(?:check-[a-z-]+|sdk-operation-coverage)\.py")
SHELL = re.compile(r"scripts/proofs/[a-z-]+\.sh")
DIGEST = re.compile("[0-9a-f]{64}")
PAIRS = {"RETAINED": "REPORT", "SOURCE": "SOURCE_SHA256", "FRAME": "FRAME_SHA256",
         "REPLAY_RECEIPT": "REPLAY_RECEIPT_SHA256"}


def checkers(root):
    """Return the checkers that the replay and its shell steps start."""
    scripts, found = [REPLAY], set()
    for name in scripts:
        text = (root / name).read_text()
        found.update(CHECKER.findall(text))
        scripts.extend(sorted(set(SHELL.findall(text)) - set(scripts)))
    return sorted(found)


def pins(values, folders, seen, holder=""):
    """Return program, path and digest from the tables of a checker and of the programs that it loads."""
    if id(values) in seen:
        return
    seen.add(id(values))
    holder = Path(values["__file__"]).name if "__file__" in values else holder
    for key, value in values.items():
        if isinstance(value, dict):
            yield from pins(value, folders, seen, holder)
        elif isinstance(value, str) and DIGEST.fullmatch(value) and str(key).split("/")[0] in folders:
            yield holder, key, value
    for name, digest in PAIRS.items():
        if isinstance(values.get(name), str) and isinstance(values.get(digest), str):
            yield holder, values[name], values[digest]


def wrong(root, names):
    """Return one line for each pin that the committed file does not have."""
    folders = {path.name for path in root.iterdir() if path.is_dir()}
    found, lines = set(), []
    for name in names:
        found.update(pins(runpy.run_path(str(root / name)), folders, set()))
    for holder, path, pin in sorted(found, key=lambda row: (row[1], row[0], row[2])):
        file = root / path
        actual = hashlib.sha256(file.read_bytes()).hexdigest() if file.is_file() else None
        if actual != pin:
            state = f"the file has {actual}" if actual else "the file is missing"
            lines.append(f"{path}: {holder} pins {pin}, {state}")
    return lines, len(found)


def main():
    lines, count = wrong(ROOT, checkers(ROOT))
    if lines:
        sys.exit("\n".join([*lines, f"{len(lines)} wrong source pins. Review each change before you renew its pin."]))
    print(f"Checked {count} source pins of the SDK replay.")


if __name__ == "__main__":
    main()
