#!/usr/bin/env python3
"""Compare two exhaustive SDK inspection JSONL streams with canonical frames."""
import sys


def expected_frames():
    """Yield canonical frames in amount, allowCall, spent order."""
    for amount in range(1 << 16):
        for allow_call in (False, True):
            for spent in (False, True):
                yield (
                    b'[{"allowCall":' + str(allow_call).lower().encode("ascii") + b'},{}'
                    b',{"initialAmount":"' + str(amount).encode("ascii") + b'","spent":'
                    + str(spent).lower().encode("ascii") + b'},{"amountResult":"'
                    + str(amount).encode("ascii") + b'"}]\n'
                )


def check(path):
    with open(path, "rb") as actual:
        for line_number, expected in enumerate(expected_frames(), 1):
            frame = actual.readline()
            if frame != expected:
                raise ValueError(f"{path}: line {line_number} differs from canonical frame")
        extra = actual.readline()
        if extra:
            raise ValueError(f"{path}: extra frame after line 262144")


def main(paths):
    if len(paths) != 2:
        raise SystemExit("usage: check-sdk-inspect-frames.py FIRST.jsonl SECOND.jsonl")
    for path in paths:
        try:
            check(path)
        except OSError as error:
            raise SystemExit(f"{path}: {error}") from error
        except ValueError as error:
            raise SystemExit(str(error)) from error


if __name__ == "__main__":
    main(sys.argv[1:])
