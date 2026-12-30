#!/usr/bin/env python3
"""Keep the digests of the records that one refresh step writes beside them, not in code.

A step checks its new records first, then writes records and digests together. Later checks read them here.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
compiler_digest = runpy.run_path(str(ROOT / "scripts/compiler_identity.py"))["compiler_digest"]
PINS = "scripts/record-pins"
OWNERS = {
    "sdk-rebuild": ("docs/development/sdk-module-rebuild-current.json",
                    "docs/development/sdk-scalar-bundle-manifest.json"),
    "sdk-edition": ("docs/development/sdk-scalar-edition-bigbang-19.json",),
    "sdk-registrations": ("docs/development/sdk-pair-registration-replay.json",
                    "docs/development/sdk-scalar-registration-replay.json",),
    "sdk-readbacks": ("docs/development/sdk-caller-readback.json",
                    "docs/development/sdk-constructor-readback.json",
                    "docs/development/sdk-inspect-readback.json",
                    "docs/development/sdk-pair-arguments-readback.json",
                    "docs/development/sdk-pair-witness-readback.json",
                    "docs/development/sdk-scalar-readback.json",),
    "sdk-deployment": ("docs/development/sdk-initializer-deployment.json",
                    "docs/development/sdk-deployment-corpus.json",),
    "elaboration": ("docs/development/bounded-scalars-elaboration.json",
                    "docs/development/private-claim-elaboration.json",),
    "claim-fixtures": ("tests/fixtures/claim-manifests/abi.schema.json",
                       "tests/fixtures/claim-manifests/fixture.json"),
    "ticket-pair": ("docs/development/ticket-pair-receipt.json",),
    "layout-migration": ("docs/development/sdk-layout-migration.json",),
    "bounded": ("docs/development/bounded-scalars-funded-receipt.json",
                "docs/development/eligibility-escrow-funded-receipt.json"),
    "initializer": ("docs/development/sdk-generated-inspection-finality.json",
                    "docs/development/sdk-initializer-finality.json",
                    "docs/development/sdk-inspection-finality.json"),
    "pairs": ("docs/development/sdk-pair-callee-interruption.json",
              "docs/development/sdk-pair-callee-recovery.json",
              "docs/development/sdk-pair-finality.json",
              "docs/development/sdk-pair-witness-audit.json",
              "docs/development/sdk-pair-witness-call.json",
              "docs/development/sdk-private-pair-finality.json",
              "docs/development/sdk-private-pair-interruption.json"),
    "staged-upgrade": ("docs/development/sdk-staged-upgrade.json",
                       "docs/development/sdk-staged-upgrade-recovery.json",
                       "docs/development/sdk-staged-upgrade-node.json",
                       "docs/development/sdk-staged-upgrade-installed.json",
                       "docs/development/sdk-staged-upgrade-proposal.json",
                       "docs/development/sdk-staged-upgrade-proposal-installed.json"),
    "counters": ("docs/development/private-counter-finality.json",),
    "live-receipts": ("tests/standard-helper-event-localnet-evidence.json",),
    "claim-recovery": ("docs/development/private-claim-rust-recovery-2026-12-26.json",
                       "docs/development/private-claim-rust-recovery-suffix-2026-12-26.json"),
}
PRODUCERS = {
    "R8-rebuild": ("sdk-rebuild",),
    "R8-write": ("sdk-edition",),
    "R6-records": ("sdk-readbacks", "sdk-registrations"),
    "R6-a1": ("elaboration",),
    "R6-deployment": ("sdk-deployment",),
    "R9d-receipts": ("claim-fixtures",),
}


def validate_producers(graph):
    for step, owners in PRODUCERS.items():
        for owner in owners:
            validate_producer(graph, step, owner)


def validate_producer(graph, step, owner):
    pin = f"{PINS}/{owner}.json"
    required = {pin, *OWNERS[owner]}
    for name, node in graph.items():
        if name != step and required.intersection(node["outputs"]):
            raise ValueError(f"{name}: wrong writer for {owner}, expected {step}")
    if step in graph and (missing := required.difference(graph[step]["outputs"])):
        raise ValueError(f"{step}: undeclared outputs {sorted(missing)}")


def verify_products(step, root):
    for owner in PRODUCERS.get(step, ()):
        expected = load(owner, OWNERS[owner], root)
        if digests(owner, root) != expected:
            raise ValueError(f"{step}: products differ from {owner} pins")


CLAIM = frozenset("""
private-claim-current private-claim-restored ledgerReview specification helper helperProvenance sourceProvenance
archiveReport archive archiveBytes materialManifest keygenInvocation nativeManifest proverKey verifierKey
initialState deployment audit restoredAudit reconstructedAudit runtimeSourceCommit runtimeSourceTree
""".split())
MINT = ("source", "nonfunded", "funded")
PROGRAMS = {"claim-recovery": ("auditor", "rustTests")}


def unique(pairs):
    if len(dict(pairs)) != len(pairs):
        raise ValueError("duplicate field in record pins")
    return dict(pairs)


def load(owner, names, root=ROOT):
    """Return the digests of one owner. Its file must name exactly these parts."""
    pins = json.loads((root / PINS / f"{owner}.json").read_bytes(), object_pairs_hook=unique)
    if type(pins) is not dict or set(pins) != set(names):
        raise ValueError(f"record pins of {owner}: other names than expected")
    for name, pin in pins.items():
        if name == "archiveBytes":
            valid = type(pin) is int and pin > 0
        else:
            size = 40 if name.startswith("runtimeSource") else 64
            valid = type(pin) is str and re.fullmatch(f"[0-9a-f]{{{size}}}", pin)
        if not valid:
            raise ValueError(f"record pins of {owner}: {name} is not a digest")
    return pins


def claim_pins(root=ROOT):
    return load("private-claim", CLAIM, root)


def pins_of(owner, root=ROOT):
    """Return the digests of the records of one step by file name without its suffix."""
    names = (*OWNERS[owner], *PROGRAMS.get(owner, ()))
    return {Path(name).stem: pin for name, pin in load(owner, names, root).items()}


def save(owner, pins, root=ROOT, names=None):
    runpy.run_path(str(Path(__file__).with_name("cargo_target.py")))["check_runtime_profile"]()
    step = os.environ.get("NOCTIUM_RECORD_STEP")
    for producer, owners in PRODUCERS.items():
        if step and owner in owners and producer != step:
            raise ValueError(f"{step}: wrong writer for {owner}, expected {producer}")
    path = root / PINS / f"{owner}.json"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(pins, indent=2, sort_keys=True) + "\n")
    load(owner, names or pins, root)


def compilers(value):
    """Return every compiler digest that a record names."""
    if isinstance(value, dict):
        own = {value["compilerDigest"]} if "compilerDigest" in value else set()
        return own.union(*map(compilers, value.values()))
    return set().union(*map(compilers, value)) if isinstance(value, list) else set()


WITNESS = ("contracts/WitnessSource.lean",)
PRIVATE_PAIR = (*WITNESS, "tests/PairPrivateCaller.lean")
SCOPES = {
    "bounded": {"bounded-scalars-funded-receipt": ("examples/BoundedScalars.lean",),
                "eligibility-escrow-funded-receipt": ()},
    "pairs": {"sdk-pair-callee-interruption": WITNESS, "sdk-pair-callee-recovery": WITNESS,
              "sdk-pair-finality": WITNESS, "sdk-pair-witness-audit": WITNESS,
              "sdk-pair-witness-call": WITNESS, "sdk-private-pair-finality": PRIVATE_PAIR,
              "sdk-private-pair-interruption": PRIVATE_PAIR},
}


def digests(owner, root=ROOT, *, writing=False):
    found, groups = {}, {}
    for name in OWNERS[owner]:
        data = (root / name).read_bytes()
        found[name] = hashlib.sha256(data).hexdigest()
        named = compilers(json.loads(data, object_pairs_hook=unique))
        scope = SCOPES[owner][Path(name).stem] if owner in SCOPES else None
        if scope is not None and not named:
            raise ValueError(f"{name} names no compiler")
        groups.setdefault(scope, set()).update(named)
    for scope, named in groups.items():
        if len(named) > 1:
            raise ValueError(f"the records of {owner} for {scope} name {len(named)} compilers, not one")
        if writing and scope is not None and named != {compiler_digest(root, "HEAD", *scope)}:
            raise ValueError(f"{owner} compiler differs from the checkout for {scope}")
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("write", "check"))
    parser.add_argument("owner", choices=(*OWNERS, "all"))
    parser.add_argument("--program", nargs=2, action="append", default=[], metavar=("NAME", "SHA256"),
                        help="a program that the run of this step used")
    args = parser.parse_args()
    for owner in OWNERS if args.owner == "all" else (args.owner,):
        found = digests(owner, writing=args.command == "write")
        if args.command == "write":
            if {name for name, _ in args.program} != set(PROGRAMS.get(owner, ())):
                sys.exit(f"{owner} needs the digests of its programs: {', '.join(PROGRAMS.get(owner, ())) or 'none'}")
            save(owner, found | dict(args.program))
        recorded = pins_of(owner)
        if changed := sorted(name for name, pin in found.items() if recorded[Path(name).stem] != pin):
            sys.exit(f"these records differ from the pins of their step: {', '.join(changed)}")
        print(f"record pins of {owner}: {len(found)} records match")


if __name__ == "__main__":
    main()
