#!/usr/bin/env python3
"""Write the emitted EitherKey circuit as a Lean literal, or compare the literal with the file.

  write-either-key-bytes.py ZKIR_FILE            write proofs/EitherKeyBytes*.lean
  write-either-key-bytes.py ZKIR_FILE --check [--blind | --counter]
The reference check also requires the file named by the signed claim.
"""
import hashlib
from pathlib import Path
import re
import sys

PROOFS = Path(__file__).resolve().parents[2] / "proofs"
WHOLE, FRONT, BACK = (f"EitherKeyBytes{part}.lean" for part in ("", "Front", "Back"))
PART = 256
SIGNED = "7a2d931e9de573c64bdc3362810933fc3baa8334b49feab2a2e64163624e96d2"
IMPORTED = {WHOLE: ("proofs.EitherKeyBytesFront", "proofs.EitherKeyBytesBack"),
            FRONT: ("Noctium.Backend.ArtifactBytes",),
            BACK: ("Noctium.Backend.ArtifactBytes",)}


def lines(values):
    line = ""
    for i, value in enumerate(values):
        item = f"{value}," if i + 1 < len(values) else f"{value}]"
        if len(line) + len(item) > 97:
            yield line.rstrip()
            line = ""
        line += item + " "
    yield line.rstrip()


def declarations(data):
    parts = [data[i:i + PART] for i in range(0, len(data), PART)]
    names = [f"part{i}" for i in range(len(parts))]
    bodies = [f"def {name} : ArtifactBytes.Bytes := [\n  " + "\n  ".join(lines(part)) + "\n"
              for name, part in zip(names, parts, strict=True)]
    rows = [" ++ ".join(names[i:i + 8]) for i in range(0, len(names), 8)]
    joined = ["def circuit : ArtifactBytes.Bytes :=\n  " + " ++\n  ".join(rows) + "\n"]
    return bodies, joined


def counter_literal(data):
    bodies, joined = declarations(data)
    return ("import Noctium.Verification.ArtifactBytes\n\nnamespace ParcelBytes\n\n"
            "open Noctium.Verification\n\n" + "\n".join(bodies + joined) +
            "\nend ParcelBytes\n").encode()


def literal(data, blind=False):
    bodies, joined = declarations(data)
    half = (len(bodies) + 1) // 2
    content = {FRONT: bodies[:half], BACK: bodies[half:], WHOLE: joined}
    texts = {name: "".join(f"import {module}\n" for module in IMPORTED[name])
            + "\nnamespace EitherKeyBytes\n\nopen Noctium.Verification\n\n" + "\n".join(items)
            + "\nend EitherKeyBytes\n" for name, items in content.items()}
    if blind:
        return {name: text.replace("proofs.EitherKeyBytes", "tests.EitherKeyBlind.Bytes")
                .replace("EitherKeyBytes", "BlindBytes") for name, text in texts.items()}
    return texts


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


def compare(texts, data, blind=False):
    held = read_literal(texts)
    if held != data:
        place = next((i for i, pair in enumerate(zip(held, data)) if pair[0] != pair[1]),
                     min(len(held), len(data)))
        raise SystemExit(f"the literal differs from the file at byte {place}")
    if texts != literal(data, blind):
        raise SystemExit("the literal holds more than the bytes of the file")


def require_signed(data):
    found = hashlib.sha256(data).hexdigest()
    if found != SIGNED:
        raise SystemExit(f"the signed claim names the file {SIGNED}, found {found}")


def main():
    source, *mode = sys.argv[1:]
    data = Path(source).read_bytes()
    if mode == ["--check", "--counter"]:
        target = PROOFS.parent / "tests/SlotTrace/Bytes.lean"
        if target.read_bytes() != counter_literal(data):
            raise SystemExit("counter literal differs from emitted bytes")
        print(f"PASS {len(data)} bytes of tests/SlotTrace/Bytes.lean equal {source}")
    elif mode in (["--check"], ["--check", "--blind"]):
        blind = "--blind" in mode
        folder = PROOFS.parent / "tests/EitherKeyBlind" if blind else PROOFS
        paths = {name: folder / (name.removeprefix("EitherKey") if blind else name)
                 for name in IMPORTED}
        if not blind:
            require_signed(data)
        compare({name: path.read_text() for name, path in paths.items()}, data, blind)
        print(f"PASS {len(data)} bytes of {paths[WHOLE].relative_to(PROOFS.parent)} equal {source}")
    elif mode:
        raise SystemExit(__doc__)
    else:
        for name, text in literal(data).items():
            (PROOFS / name).write_text(text)


if __name__ == "__main__":
    main()
