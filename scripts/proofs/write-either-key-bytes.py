#!/usr/bin/env python3
"""Write the emitted EitherKey circuit as a Lean literal, or compare the literal with the file.

  write-either-key-bytes.py ZKIR_FILE            write proofs/EitherKeyBytes.lean
  write-either-key-bytes.py ZKIR_FILE --check    fail unless each byte of the literal is the file's
"""
from pathlib import Path
import re
import sys

TARGET = Path(__file__).resolve().parents[2] / "proofs/EitherKeyBytes.lean"
PART = 256
HEAD = """import Noctium.Verification.ArtifactBytes

namespace EitherKeyBytes

open Noctium.Verification
"""


def lines(values):
    line = ""
    for i, value in enumerate(values):
        item = f"{value}," if i + 1 < len(values) else f"{value}]"
        if len(line) + len(item) > 97:
            yield line.rstrip()
            line = ""
        line += item + " "
    yield line.rstrip()


def literal(data):
    parts = [data[i:i + PART] for i in range(0, len(data), PART)]
    text = HEAD
    for i, part in enumerate(parts):
        text += f"\nprivate def part{i} : ArtifactBytes.Bytes := [\n  "
        text += "\n  ".join(lines(part)) + "\n"
    names = [f"part{i}" for i in range(len(parts))]
    rows = [" ++ ".join(names[i:i + 8]) for i in range(0, len(names), 8)]
    return (text + "\ndef circuit : ArtifactBytes.Bytes :=\n  " + " ++\n  ".join(rows)
            + "\n\nend EitherKeyBytes\n")


def read_literal(text):
    parts = re.findall(r"^private def (part\d+) : ArtifactBytes\.Bytes := \[([\d,\s]*)\]$", text,
                       re.MULTILINE)
    named = {name: bytes(int(value) for value in body.split(",")) for name, body in parts}
    if len(named) != len(parts):
        raise SystemExit("a part of the literal is defined twice")
    found = re.search(r"^def circuit : ArtifactBytes\.Bytes :=\n((?:  .*\n)+)", text, re.MULTILINE)
    if found is None:
        raise SystemExit("the literal has no circuit")
    order = re.split(r"\s*\+\+\s*", found[1].strip())
    if order != list(named):
        raise SystemExit("the circuit does not join every part once in order")
    return b"".join(named[name] for name in order)


def compare(text, data):
    held = read_literal(text)
    if held != data:
        place = next((i for i, pair in enumerate(zip(held, data)) if pair[0] != pair[1]),
                     min(len(held), len(data)))
        raise SystemExit(f"the literal differs from the file at byte {place}")
    if text != literal(data):
        raise SystemExit("the literal holds more than the bytes of the file")


def main():
    source, *mode = sys.argv[1:]
    data = Path(source).read_bytes()
    if mode == ["--check"]:
        compare(TARGET.read_text(), data)
        print(f"PASS {len(data)} bytes of proofs/EitherKeyBytes.lean equal {source}")
    elif mode:
        raise SystemExit(__doc__)
    else:
        TARGET.write_text(literal(data))


if __name__ == "__main__":
    main()
