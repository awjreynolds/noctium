#!/usr/bin/env python3
"""Reject ambiguous replay JSON before a launcher compares its oracle."""

import argparse
import json
from pathlib import Path
import sys


def unique_object(pairs: list[tuple[str, object]]) -> dict[str, object]:
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate key {key!r}")
        result[key] = value
    return result


def reject_constant(constant: str) -> None:
    raise ValueError(f"invalid constant {constant!r}")


def validate(path: Path, name: str) -> None:
    try:
        value = json.loads(
            path.read_text(encoding="utf-8"),
            object_pairs_hook=unique_object,
            parse_constant=reject_constant,
        )
    except (OSError, UnicodeError, ValueError, RecursionError) as error:
        raise ValueError(f"{name} JSON invalid: {error}") from error
    if not isinstance(value, dict):
        raise ValueError(f"{name} JSON invalid: root must be an object")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipt", type=Path)
    parser.add_argument("oracle", nargs="?", type=Path)
    args = parser.parse_args()
    try:
        validate(args.receipt, "receipt")
        if args.oracle is not None:
            validate(args.oracle, "oracle")
    except ValueError as error:
        print(error, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
