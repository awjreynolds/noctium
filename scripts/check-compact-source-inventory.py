#!/usr/bin/env python3
"""Reconcile the pinned Compact reference inventory with register case IDs."""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
REGISTER = ROOT / "docs/compatibility/compact-feature-matrix.json"
INVENTORY = ROOT / "docs/compatibility/compact-source-inventory.json"
SOURCES = {
    "grammar": "doc/compact-grammar.mdx",
    "adt": "doc/ledger-adt.mdx",
    "stdlib": "doc/api/CompactStandardLibrary/exports.md",
    "stdlibSource": "compiler/ledger-10/standard-library.compact",
}


def fail(message: str) -> None:
    raise ValueError(message)


def git_blob(data: bytes) -> str:
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def read_source(source_root: Path, register: dict) -> dict[str, str]:
    commit = subprocess.check_output(
        ["git", "-C", str(source_root), "rev-parse", "HEAD"], text=True
    ).strip()
    expected = register["baseline"]["sourceCommit"]
    if commit != expected:
        fail(f"Compact source commit mismatch: {commit} != {expected}")
    result = {}
    for kind, path in SOURCES.items():
        data = (source_root / path).read_bytes()
        expected_blob = register["sources"][kind]["blob"]
        if git_blob(data) != expected_blob:
            fail(f"Compact source blob mismatch: {path}")
        result[kind] = data.decode("utf-8")
    return result


def headings(text: str, level: int) -> list[tuple[str, int]]:
    pattern = re.compile("^" + "#" * level + r" (.+)$", re.M)
    return [(match.group(1), text.count("\n", 0, match.start()) + 1)
            for match in pattern.finditer(text)]


def adt_members(text: str) -> list[tuple[str, str, int]]:
    adt = None
    result = []
    for line_no, line in enumerate(text.splitlines(), 1):
        if line.startswith("## "):
            adt = line[3:].replace("\\", "").split("<", 1)[0]
        elif line.startswith("### "):
            if adt is None:
                fail(f"orphan ADT member at line {line_no}")
            result.append((adt, line[4:], line_no))
    return result


def generated_interfaces(text: str) -> list[str]:
    adt = None
    member = None
    compact_declaration = False
    result = []

    def finish() -> None:
        if adt is not None and member is not None and not compact_declaration:
            result.append(f"{adt}.{member}")

    for line in text.splitlines():
        if line.startswith("## "):
            finish()
            adt = line[3:].replace("\\", "").split("<", 1)[0]
            member = None
            compact_declaration = False
        elif line.startswith("### "):
            finish()
            member = line[4:]
            compact_declaration = False
        elif line == "```compact" and member is not None:
            compact_declaration = True
    finish()
    return result


def stdlib_items(text: str) -> tuple[list[tuple[str, int]], list[tuple[str, str, int]]]:
    heading = None
    ledger_9_only = False
    in_compact = False
    pending = ""
    pending_line = 0
    exports = []
    signatures = []
    for line_no, line in enumerate(text.splitlines(), 1):
        if line.startswith("### "):
            match = re.fullmatch(r"### `([^`]+)`", line)
            if not match:
                fail(f"invalid standard-library export heading at line {line_no}")
            heading = match.group(1)
            exports.append((heading, line_no))
        if line.startswith("#"):
            ledger_9_only = line == "#### When compiling for ledger 9"
        if line == "```compact":
            in_compact = not ledger_9_only
            continue
        if line == "```" and in_compact:
            if pending:
                fail(f"unterminated signature at line {pending_line}")
            in_compact = False
            continue
        if not in_compact or heading is None:
            continue
        stripped = line.strip()
        name = re.escape(heading.split("<", 1)[0])
        if not pending and re.match(rf"^(circuit|witness)\s+{name}\b", stripped):
            pending = stripped
            pending_line = line_no
        elif pending:
            pending += " " + stripped
        if pending and ";" in stripped:
            if not pending.endswith(";"):
                fail(f"unexpected text after signature at line {line_no}")
            signatures.append((heading, re.sub(r"\s+", " ", pending), pending_line))
            pending = ""
    return exports, signatures


def adt_id(adt: str, member: str) -> str:
    suffix = "ITERATOR" if member == "[Symbol.iterator]" else member.upper()
    return f"C-ADT-{adt.upper()}-{suffix}"


def stdlib_id(name: str) -> str:
    return "C-STDLIB-" + name.split("<", 1)[0].upper()


def removed_ids(adt: str, stdlib: str) -> set[str]:
    """Return the rows of the names that the references withdraw for Ledger 10."""
    result = set()
    for text in (adt, stdlib):
        group = member = ""
        for line in text.splitlines():
            if line.startswith("## "):
                group = line[3:].replace("\\", "").split("<", 1)[0]
            elif line.startswith("### "):
                member = line[4:]
            elif re.search(r"\bnot available when compiling for ledger 10\b", line):
                result.add(adt_id(group, member) if text is adt else stdlib_id(member.strip("`")))
    return result


def source_exports(text: str) -> list[tuple[str, int]]:
    pattern = re.compile(
        r"^export\s+(?:ledger|struct|type|circuit|witness)\s+([A-Za-z][A-Za-z0-9_]*)",
        re.M,
    )
    return [(match.group(1), text.count("\n", 0, match.start()) + 1)
            for match in pattern.finditer(text)]


def unique(items: list[str], label: str) -> None:
    duplicates = sorted(name for name, count in Counter(items).items() if count > 1)
    if duplicates:
        fail(f"duplicate {label}: {', '.join(duplicates)}")


def check_overloads(actual: list[tuple[str, str, int]], expected: list[dict],
                    register_ids: set[str]) -> None:
    unique([item["caseId"] for item in expected], "case assignment")
    unique([item["signature"] for item in expected], "overload signature assignment")
    for item in expected:
        if item["registerId"] not in register_ids:
            fail(f"unknown register case: {item['registerId']}")
        if item["registerId"] != stdlib_id(item["export"]):
            fail(f"wrong register case for {item['caseId']}")
    overloaded = {name for name, count in Counter(name for name, _, _ in actual).items()
                  if count > 1}
    if {item["export"] for item in expected} != overloaded:
        fail("overload-family assignment differs from pinned exports")
    source = {(name, signature) for name, signature, _ in actual if name in overloaded}
    assigned = {(item["export"], item["signature"]) for item in expected}
    if missing := source - assigned:
        fail(f"missing overload assignment: {sorted(missing)[0]}")
    if extra := assigned - source:
        fail(f"stale overload assignment: {min(extra)}")


def check_exceptions(exceptions: list[dict], register_ids: set[str]) -> None:
    unique([item["id"] for item in exceptions], "pinned exception")
    for item in exceptions:
        if item["registerId"] not in register_ids:
            fail(f"unknown exception register case: {item['registerId']}")
        if not re.fullmatch(r"#[0-9]+", item["workPackage"]):
            fail(f"missing work package for {item['id']}")
        if not item["retestTrigger"].strip():
            fail(f"missing retest trigger for {item['id']}")
        path = (ROOT / item["evidence"]).resolve()
        if not path.is_relative_to(ROOT) or not path.is_file():
            fail(f"invalid exception evidence for {item['id']}")
        if item["needle"] not in path.read_text():
            fail(f"exception evidence changed for {item['id']}")


def check_unavailable(items: list[dict], source: dict[str, str],
                      register_ids: set[str]) -> None:
    unique([item["id"] for item in items], "unavailable case")
    for item in items:
        if item["registerId"] not in register_ids:
            fail(f"unknown unavailable register case: {item['registerId']}")
        if item["source"] not in source or item["needle"] not in source[item["source"]]:
            fail(f"unavailable source statement changed for {item['id']}")
        if not item["retestTrigger"].strip():
            fail(f"missing retest trigger for {item['id']}")


def reconcile(source: dict[str, str], inventory: dict, register: dict) -> dict:
    register_ids = {feature["id"] for feature in register["features"]}
    grammar = headings(source["grammar"], 4)
    unique([name for name, _ in grammar], "grammar production")
    assigned_grammar = inventory["grammar"]
    if missing := {name for name, _ in grammar} - assigned_grammar.keys():
        fail(f"missing grammar assignment: {sorted(missing)[0]}")
    if extra := assigned_grammar.keys() - {name for name, _ in grammar}:
        fail(f"stale grammar assignment: {min(extra)}")
    for name, case_ids in assigned_grammar.items():
        if not isinstance(case_ids, list) or not case_ids:
            fail(f"empty grammar assignment: {name}")
        unique(case_ids, f"grammar case for {name}")
        if unknown := set(case_ids) - register_ids:
            fail(f"unknown grammar register case: {sorted(unknown)[0]}")

    adt = adt_members(source["adt"])
    unique([f"{name}.{member}" for name, member, _ in adt], "ADT member")
    for name, member, _ in adt:
        if (case_id := adt_id(name, member)) not in register_ids:
            fail(f"missing ADT register case: {case_id}")

    stdlib, signatures = stdlib_items(source["stdlib"])
    unique([name for name, _ in stdlib], "standard-library export")
    shared = inventory["sharedRows"]
    if extra := shared.keys() - {name for name, _ in stdlib}:
        fail(f"stale shared row: {min(extra)}")
    for name, _ in stdlib:
        if (case_id := shared.get(name, stdlib_id(name))) not in register_ids:
            fail(f"missing standard-library register case: {case_id}")
    removed = {feature["id"] for feature in register["features"]
               if feature["compactRun"]["result"] == "removed"
               or feature["noctiumStatus"] == "not-offered"}
    if wrong := removed ^ removed_ids(source["adt"], source["stdlib"]):
        fail(f"register and references differ on a name removed for Ledger 10: {min(wrong)}")
    documented = {name.split("<", 1)[0] for name, _ in stdlib}
    code_exports = source_exports(source["stdlibSource"])
    unique([name for name, _ in code_exports], "source export")
    if undocumented := {name for name, _ in code_exports} - documented:
        fail(f"undocumented source export: {sorted(undocumented)[0]}")
    if unknown := {name for name, _, _ in signatures} - {name for name, _ in stdlib}:
        fail(f"signature outside export heading: {sorted(unknown)[0]}")
    check_overloads(signatures, inventory["overloads"], register_ids)

    # These headings document TypeScript getters, iterators, and tree queries
    # without a Compact declaration. Keep them explicit in the inventory.
    generated = inventory["generatedInterfaces"]
    unique(generated, "generated interface")
    actual_generated = generated_interfaces(source["adt"])
    if set(generated) != set(actual_generated):
        fail("generated interface assignment differs from pinned ADT")
    check_exceptions(inventory["pinnedExceptions"], register_ids)
    check_unavailable(inventory["unavailable"], source, register_ids)
    return {
        "grammar": grammar, "adt": adt, "stdlib": stdlib,
        "signatures": signatures, "generated": generated, "codeExports": code_exports,
    }


def mutation_checks(source: dict[str, str], inventory: dict, register: dict) -> None:
    missing = json.loads(json.dumps(inventory))
    missing["overloads"].pop()
    try:
        reconcile(source, missing, register)
    except ValueError as error:
        if "missing overload assignment" not in str(error):
            fail(f"omitted overload produced wrong rejection: {error}")
    else:
        fail("omitted overload escaped reconciliation")

    unnamed = json.loads(json.dumps(inventory))
    unnamed["sharedRows"].popitem()
    try:
        reconcile(source, unnamed, register)
    except ValueError as error:
        if "missing standard-library register case" not in str(error):
            fail(f"export without a row produced wrong rejection: {error}")
    else:
        fail("export without a row escaped reconciliation")

    duplicate = json.loads(json.dumps(inventory))
    duplicate["overloads"].append(dict(duplicate["overloads"][0]))
    try:
        reconcile(source, duplicate, register)
    except ValueError as error:
        if "duplicate case assignment" not in str(error):
            fail(f"duplicate assignment produced wrong rejection: {error}")
    else:
        fail("duplicate case assignment escaped reconciliation")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compact-source", required=True, type=Path)
    parser.add_argument("--list", action="store_true", help="print source-to-case mapping")
    parser.add_argument("--mutation-checks", action="store_true")
    args = parser.parse_args()
    register = json.loads(REGISTER.read_text())
    inventory = json.loads(INVENTORY.read_text())
    if inventory["schemaVersion"] != 1:
        fail("unsupported inventory schema")
    if inventory["sourceCommit"] != register["baseline"]["sourceCommit"]:
        fail("inventory source commit differs from capability register")
    source = read_source(args.compact_source, register)
    result = reconcile(source, inventory, register)
    if args.mutation_checks:
        mutation_checks(source, inventory, register)
    if args.list:
        for name, line in result["grammar"]:
            print(f"grammar:{line}\t{name}\t{','.join(inventory['grammar'][name])}")
        for name, member, line in result["adt"]:
            print(f"adt:{line}\t{name}.{member}\t{adt_id(name, member)}")
        for name, line in result["stdlib"]:
            print(f"stdlib:{line}\t{name}\t{inventory['sharedRows'].get(name, stdlib_id(name))}")
        for name, signature, line in result["signatures"]:
            case_id = inventory["sharedRows"].get(name, stdlib_id(name))
            print(f"stdlib:{line}\t{signature}\t{case_id}")
        for name, line in result["codeExports"]:
            print(f"stdlibSource:{line}\t{name}\t{stdlib_id(name)}")
    print(
        f"Reconciled pinned Compact source: {len(result['grammar'])} grammar productions, "
        f"{len(result['adt'])} ADT members, {len(result['stdlib'])} standard-library exports, "
        f"{len(result['signatures'])} documented circuit/witness signatures, "
        f"{len(inventory['overloads'])} overload assignments, "
        f"{len(result['codeExports'])} source exports, "
        f"{len(result['generated'])} generated interfaces"
    )
    if args.mutation_checks:
        print("Mutation checks: omitted overload detected; duplicate case assignment rejected; "
              "export without a row detected")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, subprocess.CalledProcessError, KeyError) as error:
        print(f"source inventory invalid: {error}", file=sys.stderr)
        sys.exit(1)
