#!/usr/bin/env python3
"""Check the order of supported Lean commands in Compact replay receipts."""

import argparse
import json
from pathlib import Path
import re
import shlex


SCRATCH = re.compile(
    r'scratch=\$\(mktemp -d "\$PWD/build/experiments/[A-Za-z0-9._-]+X{6,8}"\)'
)
LEAN_SOURCE = re.compile(r"tests/[A-Za-z0-9_./-]+\.lean")
BUILD_TARGET = re.compile(r"(?:noctium|Noctium(?:\.[A-Za-z0-9_]+)*(?::shared)?)")


def classify(command: str) -> str:
    if command in (
        "set -euo pipefail",
        'mkdir -p "$PWD/build/experiments"',
        'trap \'rm -rf -- "$scratch"\' EXIT',
    ) or SCRATCH.fullmatch(command):
        return "setup"
    try:
        words = shlex.split(command)
    except ValueError as error:
        raise ValueError(f"unsupported command layout: {error}") from error
    if not words or any(
        marker in word for word in words for marker in (";", "&&", "||", "|", "`", ">", "<")
    ):
        raise ValueError("unsupported command layout")
    if words[:2] == ["lake", "build"] and len(words) > 2 and all(
        BUILD_TARGET.fullmatch(word) for word in words[2:]
    ):
        return "prebuild"
    if words[:6] == ["lake", "env", "lean", "--run", "NoctiumMain.lean", "compile"] \
            and len(words) > 6 and LEAN_SOURCE.fullmatch(words[6]):
        return "direct"
    if words[:3] == ["lake", "env", "lean"] and len(words) > 3 \
            and LEAN_SOURCE.fullmatch(words[3]):
        return "direct"
    if words[:4] == ["lake", "exe", "noctium", "compile"] and len(words) > 4 \
            and LEAN_SOURCE.fullmatch(words[4]):
        return "self-building"
    if len(words) > 1 and words[0] == "node" \
            and words[1].startswith("tests/compact/") and words[1].endswith(".mjs"):
        return "other"
    if len(words) > 3 and words[0].startswith("NOCTIUM_") \
            and words[1] == "cargo" and words[2].startswith("+1.") and words[3] == "test":
        return "other"
    if words == ["python3", "scripts/check-compact-capability-register.py"]:
        return "other"
    raise ValueError("unsupported command layout")


def check(path: Path) -> tuple[int, str]:
    try:
        receipt = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeError, ValueError) as error:
        raise ValueError(f"{path}: invalid receipt JSON: {error}") from error
    if not isinstance(receipt, dict) or not isinstance(receipt.get("replay"), list):
        raise ValueError(f"{path}:/replay: expected a command array")
    commands = receipt["replay"]
    prebuilt = False
    first_lean = None
    for index, command in enumerate(commands):
        if not isinstance(command, str):
            raise ValueError(f"{path}:/replay/{index}: expected a command string")
        try:
            kind = classify(command)
        except ValueError as error:
            raise ValueError(f"{path}:/replay/{index}: {error}") from error
        if kind == "prebuild":
            prebuilt = True
        elif kind == "self-building":
            prebuilt = True
            if first_lean is None:
                first_lean = "self-building compile"
        elif kind == "direct":
            if not prebuilt:
                raise ValueError(
                    f"{path}:/replay/{index}: direct Lean fixture command needs an earlier "
                    "lake build or lake exe noctium compile"
                )
            if first_lean is None:
                first_lean = "direct fixture after prebuild"
    if first_lean is None:
        raise ValueError(f"{path}:/replay: no supported Lean fixture command")
    return len(commands), first_lean


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipts", nargs="+", type=Path, help="JSON receipts with /replay command arrays")
    args = parser.parse_args()
    try:
        results = [(path, *check(path)) for path in args.receipts]
    except ValueError as error:
        parser.exit(1, f"{error}\n")
    for path, count, first in results:
        print(f"{path}: /replay: ok ({count} commands; {first})")


if __name__ == "__main__":
    main()
