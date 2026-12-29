#!/usr/bin/env python3
"""Write the emitted EitherKey circuit as a Lean literal, or compare the literal with the file.

  write-either-key-bytes.py ZKIR_FILE            write proofs/EitherKeyBytes*.lean
  write-either-key-bytes.py ZKIR_FILE --check    fail unless each byte of the literal is the file's
"""
from pathlib import Path
import re
import sys

PROOFS = Path(__file__).resolve().parents[2] / "proofs"
WHOLE, FRONT, BACK = (f"EitherKeyBytes{part}.lean" for part in ("", "Front", "Back"))
PART = 256
IMPORTED = {WHOLE: ("proofs.EitherKeyBytesFront", "proofs.EitherKeyBytesBack"),
            FRONT: ("Noctium.Verification.ArtifactBytes",),
            BACK: ("Noctium.Verification.ArtifactBytes",)}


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
    names = [f"part{i}" for i in range(len(parts))]
    bodies = [f"def {name} : ArtifactBytes.Bytes := [\n  " + "\n  ".join(lines(part)) + "\n"
              for name, part in zip(names, parts, strict=True)]
    half = (len(parts) + 1) // 2
    rows = [" ++ ".join(names[i:i + 8]) for i in range(0, len(names), 8)]
    joined = ["def circuit : ArtifactBytes.Bytes :=\n  " + " ++\n  ".join(rows) + "\n"]
    content = {FRONT: bodies[:half], BACK: bodies[half:], WHOLE: joined}
    return {name: "".join(f"import {module}\n" for module in IMPORTED[name])
            + "\nnamespace EitherKeyBytes\n\nopen Noctium.Verification\n\n" + "\n".join(items)
            + "\nend EitherKeyBytes\n" for name, items in content.items()}


def read_literal(texts):
    text = "\n".join(texts[name] for name in (FRONT, BACK, WHOLE))
    parts = re.findall(r"^def (part\d+) : ArtifactBytes\.Bytes := \[([\d,\s]*)\]$", text,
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


def compare(texts, data):
    held = read_literal(texts)
    if held != data:
        place = next((i for i, pair in enumerate(zip(held, data)) if pair[0] != pair[1]),
                     min(len(held), len(data)))
        raise SystemExit(f"the literal differs from the file at byte {place}")
    if texts != literal(data):
        raise SystemExit("the literal holds more than the bytes of the file")


def main():
    source, *mode = sys.argv[1:]
    data = Path(source).read_bytes()
    if mode == ["--check"]:
        compare({name: (PROOFS / name).read_text() for name in IMPORTED}, data)
        print(f"PASS {len(data)} bytes of proofs/EitherKeyBytes.lean equal {source}")
    elif mode:
        raise SystemExit(__doc__)
    else:
        for name, text in literal(data).items():
            (PROOFS / name).write_text(text)


if __name__ == "__main__":
    main()
