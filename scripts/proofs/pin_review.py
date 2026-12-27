import difflib
import hashlib
import json
import os
import re
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
BASE = "e3fd342bb"


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def review(name, old, new, *, before=None, after=None, sources=()):
    work = os.environ.get("NOCTIUM_PIN_REVIEW")
    if not work or old == new:
        return
    folder = Path(work)
    folder.mkdir(exist_ok=True)
    key = digest(name.encode())[:16]
    lines = [f"REVIEW {name}\nold {old}\nnew {new}\n"]
    if after is not None:
        candidate = folder / (key + ".candidate")
        candidate.write_bytes(after)
        lines.append(f"candidate {candidate}\n")
    if before is not None and after is not None:
        lines.extend(difflib.unified_diff(before.decode(errors="replace").splitlines(True),
                                          after.decode(errors="replace").splitlines(True), "approved", "candidate"))
    else:
        lines.extend(difflib.unified_diff([old + "\n"], [new + "\n"], "approved", "candidate"))
    if sources:
        diff = subprocess.run(["git", "diff", BASE, "--", *sources], cwd=ROOT, capture_output=True, text=True)
        lines.append(diff.stdout or diff.stderr)
    message = "".join(lines)
    (folder / (key + ".diff")).write_text(message)
    print(message, file=sys.stderr, flush=True)
    raise SystemExit(78)


def check_sources(step, rows, root=ROOT):
    failed = False
    for owner, path, expected, holder in rows:
        if owner != step:
            continue
        file = root / path
        actual = digest(file.read_bytes()) if file.is_file() else "missing"
        text = (root / holder).read_text()
        if actual == expected and expected in text:
            continue
        try:
            if expected not in text:
                review(holder, expected, actual if actual != expected and actual in text else "pin removed or changed",
                       sources=(path, holder))
            else:
                review(path, expected, actual, sources=(path,))
        except SystemExit as stop:
            if stop.code != 78:
                raise
            failed = True
    if failed:
        raise SystemExit(78)


def guarded(directory):
    holder = "runtime/tests/typed_witness_localnet/guarded.rs"
    text = (ROOT / holder).read_text()
    for role, suffix in (("Circuit", "zkir"), ("Plan", "impact.json"), ("WitnessBinding", "witness.json"),
                         ("WitnessControl", "witness.control.json")):
        pin, = re.findall(rf'Role::{role},\s+"([0-9a-f]{{64}})"', text)
        path = directory / ("GuardedWitness.claim." + suffix)
        raw = path.read_bytes()
        review(path.name, pin, digest(raw), after=raw, sources=("tests/GuardedWitness.lean", holder, "Noctium"))


if __name__ == "__main__":
    if sys.argv[1] == "guarded":
        guarded(Path(sys.argv[2]))
        sys.exit()
    check_sources(sys.argv[1], json.loads(Path(__file__).with_name("reviewed-inputs.json").read_bytes()))
