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
    key = digest((name + old).encode())[:16]
    lines = [f"REVIEW {name}\nold {old}\nnew {new}\n"]
    if after is not None:
        candidate = folder / (key + ".candidate")
        candidate.write_bytes(after)
        lines.append(f"candidate {candidate}\n")
    if before is not None and after is not None:
        lines.extend(line + "\n" for line in difflib.unified_diff(
            before.decode(errors="replace").splitlines(), after.decode(errors="replace").splitlines(),
            "approved", "candidate", lineterm=""))
    else:
        lines.extend(difflib.unified_diff([old + "\n"], [new + "\n"], "approved", "candidate"))
    if "Noctium" in sources:
        compiler = folder / "compiler.patch"
        if not compiler.exists():
            diff = subprocess.run(["git", "diff", BASE, "--", "Noctium"], cwd=ROOT, capture_output=True)
            compiler.write_bytes(diff.stdout or diff.stderr)
        lines.append(f"compiler diff {compiler}\n")
        sources = tuple(path for path in sources if path != "Noctium")
    if sources:
        diff = subprocess.run(["git", "diff", BASE, "--", *sources], cwd=ROOT, capture_output=True, text=True)
        lines.append(diff.stdout or diff.stderr)
    message = "".join(lines)
    (folder / (key + ".diff")).write_text(message)
    print(message, file=sys.stderr, flush=True)
    raise SystemExit(78)


def propose(changes, catalog, root):
    if not changes:
        return
    edits = {}
    for holder, old, new in changes:
        for name in (holder, catalog):
            previous = edits.setdefault(name, {}).setdefault(old, new)
            if previous != new:
                raise ValueError(f"conflicting candidates for {name} {old}")
    patch = []
    for name, updates in sorted(edits.items()):
        path = root / name
        if not path.is_file():
            continue
        before = path.read_text()
        after = re.sub(r"(?<![0-9a-f])[0-9a-f]{64}(?![0-9a-f])",
                       lambda match: updates.get(match[0], match[0]), before)
        patch.extend(difflib.unified_diff(before.splitlines(True), after.splitlines(True),
                                          "a/" + name, "b/" + name))
    if patch:
        path = Path(os.environ["NOCTIUM_PIN_REVIEW"]) / "proposed.patch"
        path.write_text("".join(patch))
        print(f"REVIEW proposed pin changes {path}", file=sys.stderr)


def check_sources(step, rows, root=ROOT):
    failed = False
    changes = []
    for owner, path, expected, holder in rows:
        if owner != step:
            continue
        file = root / path
        actual = digest(file.read_bytes()) if file.is_file() else "missing"
        text = (root / holder).read_text()
        if actual == expected and expected in text:
            continue
        if actual != expected and actual != "missing" and (expected in text or actual in text):
            changes.extend((other, expected, actual) for _, subject, pin, other in rows
                           if subject == path and pin == expected)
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
        propose(changes, "scripts/proofs/reviewed-inputs.json", root)
        raise SystemExit(78)


def check_emission(directory, case, root=ROOT, changes=None):
    failed = False
    for name, pin in case["pins"].items():
        path = directory / name
        raw = path.read_bytes()
        actual = digest(raw)
        old = pin["sha256"]
        changed = [h for h in pin["holders"] if old not in (root / h).read_text()]
        if actual == old and not changed:
            continue
        if changes is not None and actual != old:
            changes.extend((holder, old, actual) for holder in pin["holders"])
        try:
            before = None
            if base := os.environ.get("NOCTIUM_REVIEW_BASE"):
                approved = Path(base) / directory.name / name
                if approved.is_file() and digest(approved.read_bytes()) == old:
                    before = approved.read_bytes()
            review(str(path), old, actual if actual != old else "review pin changed in " + ", ".join(changed),
                   before=before, after=raw, sources=(case["source"], "Noctium", *changed))
        except SystemExit as stop:
            if stop.code != 78:
                raise
            failed = True
    return failed


def emissions(work):
    cases = json.loads(Path(__file__).with_name("reviewed-emissions.json").read_bytes())
    failed = False
    changes = []
    for name, case in cases.items():
        directory = work / name
        subprocess.run([".lake/build/bin/noctium", "compile", case["source"], "--target",
                        "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json", *case["args"],
                        "--output", directory], cwd=ROOT, check=True)
        failed |= check_emission(directory, case, changes=changes)
    if failed:
        propose(changes, "scripts/proofs/reviewed-emissions.json", ROOT)
        raise SystemExit(78)


def guarded(directory):
    holder = "runtime/tests/typed_witness_localnet/guarded.rs"
    text = (ROOT / holder).read_text()
    for role, suffix in (("Circuit", "zkir"), ("Plan", "impact.json"), ("WitnessBinding", "witness.json"),
                         ("WitnessControl", "witness.control.json")):
        pin, = re.findall(rf'Role::{role},\s+"([0-9a-f]{{64}})"', text)
        path = directory / ("GuardedWitness.claim." + suffix)
        raw = path.read_bytes()
        review(path.name, pin, digest(raw), after=raw, sources=("contracts/GuardedWitness.lean", holder, "Noctium"))


if __name__ == "__main__":
    if sys.argv[1] == "model":
        name, path = sys.argv[2:]
        raw = Path(path).read_bytes()
        review(name, os.environ.get(name) or "no reader digest supplied", digest(raw),
               after=raw, sources=("proofs", "Noctium"))
        sys.exit()
    if sys.argv[1] == "emissions":
        emissions(Path(sys.argv[2]))
        sys.exit()
    if sys.argv[1] == "guarded":
        guarded(Path(sys.argv[2]))
        sys.exit()
    check_sources(sys.argv[1], json.loads(Path(__file__).with_name("reviewed-inputs.json").read_bytes()))
