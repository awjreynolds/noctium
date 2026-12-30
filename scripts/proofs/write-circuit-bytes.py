#!/usr/bin/env python3
"""Compile one entry and write its circuit bytes as Lean files beside the contract.

  write-circuit-bytes.py CONTRACT.lean ENTRY            write ENTRYBytes*.lean
  write-circuit-bytes.py CONTRACT.lean ENTRY --check    compare them with a fresh compile
  write-circuit-bytes.py CONTRACT.lean ENTRY --check FILE.lean    compare FILE.lean and its parts

For tests/Gate/Contract.lean and the entry enter this writes tests/Gate/EnterBytes.lean, which
defines EnterBytes.circuit. Longer circuits get a Front and a Back file. Run `lake build noctium`
first.
"""
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
TARGET = ROOT / "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
BYTES_IN_ONE_PART = 256
PARTS_IN_ONE_FILE = 24


def compiled(contract, entry):
    """Return the ZKIR bytes that the compiler emits for this entry."""
    with tempfile.TemporaryDirectory() as folder:
        run = subprocess.run([ROOT / ".lake/build/bin/noctium", "compile", contract, "--target", TARGET,
                              "--emit", "ledger", "--emit", "witness", "--output", folder],
                             cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                             check=False)
        if run.returncode:
            raise SystemExit(f"{contract} does not compile:\n{run.stdout}")
        found = sorted(Path(folder).glob(f"*.{entry}.zkir"))
        if len(found) != 1:
            names = sorted(path.name.split(".")[1] for path in Path(folder).glob("*.zkir"))
            raise SystemExit(f"{contract} has no single entry '{entry}'. Its entries: {names}")
        return found[0].read_bytes()


def lines(values):
    """Yield the numbers of one list, broken before 100 characters."""
    line = ""
    for i, value in enumerate(values):
        item = f"{value}," if i + 1 < len(values) else f"{value}]"
        if len(line) + len(item) > 97:
            yield line.rstrip()
            line = ""
        line += item + " "
    yield line.rstrip()


def declarations(data):
    """Return the definitions of the parts, and the one that joins them."""
    size = BYTES_IN_ONE_PART
    parts = [data[i:i + size] for i in range(0, len(data), size)]
    names = [f"part{i}" for i in range(len(parts))]
    bodies = [f"def {name} : ArtifactBytes.Bytes := [\n  " + "\n  ".join(lines(part)) + "\n"
              for name, part in zip(names, parts, strict=True)]
    rows = [" ++ ".join(names[i:i + 8]) for i in range(0, len(names), 8)]
    return bodies, ["def circuit : ArtifactBytes.Bytes :=\n  " + " ++\n  ".join(rows) + "\n"]


def literals(folder, name, data):
    """Return the text of each Lean file by its path."""
    bodies, joined = declarations(data)
    module = (folder / name).relative_to(ROOT).as_posix().replace("/", ".")

    def text(imports, items):
        head = "".join(f"import {item}\n" for item in imports)
        return (f"{head}\nnamespace {name}\n\nopen Noctium.Verification\n\n" + "\n".join(items)
                + f"\nend {name}\n")

    base = ["Noctium.Backend.ArtifactBytes"]
    if len(bodies) <= PARTS_IN_ONE_FILE:
        return {folder / f"{name}.lean": text(base, bodies + joined)}
    half = (len(bodies) + 1) // 2
    return {folder / f"{name}Front.lean": text(base, bodies[:half]),
            folder / f"{name}Back.lean": text(base, bodies[half:]),
            folder / f"{name}.lean": text([f"{module}Front", f"{module}Back"], joined)}


def main():
    if len(sys.argv) < 3 or sys.argv[3:4] not in ([], ["--check"]) or len(sys.argv) > 5:
        raise SystemExit(__doc__)
    contract, entry = Path(sys.argv[1]).resolve(), sys.argv[2]
    checking = len(sys.argv) > 3
    target = contract.parent / f"{entry[0].upper()}{entry[1:]}Bytes.lean"
    if len(sys.argv) == 5:
        target = Path(sys.argv[4]).resolve()
    data = compiled(contract, entry)
    for path, text in literals(target.parent, target.stem, data).items():
        name = path.relative_to(ROOT)
        if not checking:
            path.write_text(text)
            print(f"wrote {name}")
        elif not path.is_file() or path.read_text() != text:
            raise SystemExit(f"{name} differs from the {len(data)} bytes that the compiler emits "
                             "now. Write it again")
        else:
            print(f"PASS {name}")


if __name__ == "__main__":
    main()
