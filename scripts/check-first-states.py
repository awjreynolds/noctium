#!/usr/bin/env python3
"""Require a theorem about the first state of each example contract with a constructor.

  check-first-states.py         compare the names in the examples with the list, without Lean
  check-first-states.py --lean  compile the examples and ask Lean about each constructor and theorem

STATED names a theorem `FirstState Contract ...` for a contract, with its file. WITHOUT names each
other contract with its reason. A new example is in neither, so the check refuses it.
"""
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from lean_imports import read

ROOT = Path(__file__).resolve().parents[1]
SHARED = "proofs/FirstStates.lean"
STATED = {
    "EligibilityEscrow": ("FirstStates.eligibilityEscrow", SHARED),
    "EligibilityRegistry": ("FirstStates.eligibilityRegistry", SHARED),
    "EscrowVault": ("FirstStates.escrowVault", SHARED),
    "Mine": ("Mine.Accounting.firstState", "examples/Owned/Proof.lean"),
    "OpenZeppelinPort.TokenMinter": ("FirstStates.tokenMinter", SHARED),
    "PrivateClaim": ("FirstStates.privateClaim", SHARED),
    "Token": ("FirstStates.token", SHARED),
    "Vault": ("FirstStates.vault", SHARED),
    "Ballot": ("CellFirstStates.ballot", "proofs/CellFirstStates.lean"),
    "Lamp": ("CellFirstStates.lamp", "proofs/CellFirstStates.lean"),
    "TwoCodeRelease": ("CellFirstStates.two_codes", "proofs/CellFirstStates.lean"),
}
OPAQUE = "exception: our source model does not run a constructor with opaque strings"
FROZEN = "exception: FirstState in proofs/EitherKeyRules.lean, frozen until #2701 is closed"
CURVE = "exception: it stores curve points, and our source model takes the check of a point from outside"
NO_PROOF = "it has no published proof"
WITHOUT = {
    "EitherKey": FROZEN,
    "OpenZeppelinPort.ConfidentialToken": OPAQUE,
    "DirectedDisclosure.Inbox": CURVE,
    "AggregateSerialization.PaymentCaller": NO_PROOF,
    "CheckIn": NO_PROOF,
    "DoubleBooking": NO_PROOF,
    "Escrow": NO_PROOF,
    "NoctiumExamples.PrivateClaim": NO_PROOF,
    "OpenZeppelinPort.ShieldedRoleGate.ShieldedRoleGate": NO_PROOF,
    "SharedPrice": NO_PROOF,
}
CONSTRUCTOR = r"constructor(?=\s*\(|\s+from\b)"
SCOPE = re.compile(rf"^(namespace|noctium_contract|end)\b[ \t]*([\w.«»]*)|^[ \t]+({CONSTRUCTOR})", re.M)


def constructed(text):
    """Return the full names of the contracts in a Lean file that declare a constructor."""
    spaces, contract, found = [], None, []
    for word, name, constructor in SCOPE.findall(text):
        name = name.replace("«", "").replace("»", "")
        if word == "namespace":
            spaces.append(name)
        elif word == "noctium_contract":
            contract = ".".join([*spaces, name])
        elif word == "end" and name and spaces and spaces[-1] == name:
            spaces.pop()
        elif constructor and contract:
            found.append(contract)
            contract = None
    return found


def unread(root):
    """Name each example file that declares more than this check reads. Lean is asked only about what it reads."""
    for path in sorted((root / "examples").rglob("*.lean")):
        text = path.read_text()
        rows = SCOPE.findall(text)
        for word, written, seen in (
                ("noctium_contract", r"\bnoctium_contract\b", sum(row[0] == "noctium_contract" for row in rows)),
                ("constructor", rf"\b{CONSTRUCTOR}", sum(bool(row[2]) for row in rows))):
            if (count := len(re.findall(written, text))) != seen:
                yield (f"{path.relative_to(root)}: it writes {word} {count} times and this check reads {seen}. "
                       "Start each declaration on its own line, with no comment before it")


def examples(root):
    """Return the example files with a constructor, each with the names of its contracts."""
    files = sorted((root / "examples").rglob("*.lean"))
    found = {str(path.relative_to(root)): constructed(path.read_text()) for path in files}
    return {name: contracts for name, contracts in found.items() if contracts}


def problems(found, stated, without):
    """Name each contract without an entry, with two entries, or with an entry and no constructor."""
    names = [name for contracts in found.values() for name in contracts]
    yield from (f"{name}: two examples have this name" for name in sorted(set(names)) if names.count(name) > 1)
    for name in sorted(set(names) - stated.keys() - without.keys()):
        yield (f"{name}: no theorem states what its constructor stores. Prove FirstState {name}, as the "
               "guide page proof.md shows, and name the theorem in STATED")
    yield from (f"{name}: in STATED and in WITHOUT" for name in sorted(stated.keys() & without.keys()))
    for name in sorted((stated.keys() | without.keys()) - set(names)):
        yield f"{name}: no example with a constructor has this name, remove it from the list"


def compiled(root, folder, files, library):
    """Compile files, and those that they import from the same root, into a new folder."""
    parts = [root / part for part in ("examples", "proofs", "tests")] if (root / "examples").is_dir() else [root]
    known = {str(path.relative_to(root)) for part in parts for path in part.rglob("*.lean")}
    graph, waiting = {}, list(files)
    while waiting:
        fresh = [name for name in waiting if name not in graph]
        for name, modules in (read(root, fresh) if fresh else {}).items():
            graph[name] = {f"{module.replace('.', '/')}.lean" for module in modules} & known
        waiting = [name for name in {part for held in graph.values() for part in held} if name not in graph]
    environment = os.environ | {"LEAN_PATH": f"{folder}:{library}"}

    def build(name):
        target = folder / Path(name).with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        done = subprocess.run(["lean", f"--root={root}", "-o", target, name], cwd=root, env=environment,
                              capture_output=True, text=True, check=False)
        if done.returncode:
            raise SystemExit(f"{name} does not compile:\n{done.stdout}{done.stderr}")

    order = TopologicalSorter(graph)
    order.prepare()
    with ThreadPoolExecutor(3) as pool:
        while order.is_active():
            ready = order.get_ready()
            list(pool.map(build, ready))
            order.done(*ready)
    return environment


def module(name):
    return name.removesuffix(".lean").replace("/", ".")


def groups(found, stated):
    """Return the files to read together. A project imports its contract as Contract, so it stands alone."""
    held = {".": set(found)}
    for file in {file for _, file in stated.values()}:
        path = Path(file)
        contract = str(path.with_name("Contract.lean"))
        if contract in found:
            held[str(path.parent)] = {"Contract.lean", path.name}
            held["."].discard(contract)
        else:
            held["."].add(file)
    return {folder: sorted(files) for folder, files in held.items() if files}


def elaborated(root, found, stated):
    """Ask Lean which contracts have a constructor, and whether each named theorem is about its own."""
    library = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True).strip()
    whole = {"constructed": [], "claims": {}}
    for part, files in groups(found, stated).items():
        with TemporaryDirectory() as folder:
            environment = compiled(root / part, Path(folder), files, library)
            pairs = [word for contract, (theorem, file) in stated.items()
                     if (root / file) in {root / part / name for name in files} for word in (contract, theorem)]
            answer = subprocess.run(
                ["lean", "--run", ROOT / "scripts/FirstStates.lean", *map(module, files), "--", *pairs],
                cwd=root, env=environment, capture_output=True, text=True, check=False)
        if answer.returncode:
            raise SystemExit(f"Lean gives no answer:\n{answer.stdout}{answer.stderr}")
        found_here = json.loads(answer.stdout)
        whole["constructed"] += found_here["constructed"]
        whole["claims"] |= found_here["claims"]
    return whole


def disagreements(found, answer, stated):
    names = {name for contracts in found.values() for name in contracts}
    built = set(answer["constructed"])
    yield from (f"{name}: Lean finds a constructor and this check does not read it" for name in sorted(built - names))
    yield from (f"{name}: Lean finds no constructor" for name in sorted(names - built))
    yield from (f"{name}: {reason}" for name, reason in sorted(answer["claims"].items()) if reason)
    yield from (f"{name}: Lean was not asked" for name in sorted(stated.keys() - answer["claims"].keys()))


def main():
    if sys.argv[1:] not in ([], ["--lean"]):
        raise SystemExit(__doc__)
    found = examples(ROOT)
    wrong = [*unread(ROOT), *problems(found, STATED, WITHOUT)]
    if not wrong and sys.argv[1:]:
        wrong = list(disagreements(found, elaborated(ROOT, found, STATED), STATED))
    if wrong:
        raise SystemExit("\n".join(wrong))
    print(f"PASS {len(STATED)} first states are proved, {len(WITHOUT)} are named with a reason"
          + ("" if sys.argv[1:] else ". Lean was not asked"))


if __name__ == "__main__":
    main()
