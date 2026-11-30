#!/usr/bin/env python3
"""Check the reviewed evidence index for the pinned Compact regression rows."""

from __future__ import annotations

import argparse
from collections import Counter
from functools import cache
import json
from pathlib import Path
import subprocess
import sys
from typing import Any


ROOT = Path(__file__).resolve().parents[1]
BASELINE = "f98cc06368d29302d96392290c7b9f4f97e32820"
MATRIX = "docs/compatibility/compact-feature-matrix.json"
INDEX = ROOT / "docs/compatibility/compact-regression-evidence-v1.json"


class AuditError(ValueError):
    pass


def require(condition: bool, message: str) -> None:
    if not condition:
        raise AuditError(message)


@cache
def baseline_text(path: str) -> str:
    result = subprocess.run(
        ["git", "--no-replace-objects", "show", f"{BASELINE}:{path}"],
        cwd=ROOT, capture_output=True, text=True, encoding="utf-8", check=False,
    )
    require(result.returncode == 0, f"baseline file unavailable: {path}")
    return result.stdout


def text_field(value: Any) -> bool:
    return isinstance(value, str) and bool(value.strip())


def evidence_locations(row: str, kind: str, links: Any, observed: set[str]) -> list[str]:
    require(isinstance(links, list) and bool(links), f"{row}: missing {kind} evidence")
    locations = []
    for link in links:
        require(isinstance(link, dict) and set(link) == {"path", "marker"},
                f"{row}: invalid {kind} evidence link")
        path, marker = link["path"], link["marker"]
        require(text_field(path) and path in observed,
                f"{row}: {kind} evidence outside the pinned row scope: {path}")
        require(text_field(marker), f"{row}: empty {kind} evidence marker: {path}")
        source = baseline_text(path)
        offset = source.find(marker)
        require(offset >= 0, f"{row}: {kind} evidence marker missing at baseline: {path}")
        line = source.count("\n", 0, offset) + 1
        location = f"{path}:{line}"
        require(location not in locations, f"{row}: duplicate {kind} evidence: {location}")
        locations.append(location)
    return locations


def audit(index: dict[str, Any]) -> tuple[dict[str, list[str]], Counter[str]]:
    require(isinstance(index, dict) and set(index) == {"schemaVersion", "baselineCommit", "groups"},
            "evidence index fields mismatch")
    require(type(index["schemaVersion"]) is int and index["schemaVersion"] == 1,
            "evidence index version mismatch")
    require(index["baselineCommit"] == BASELINE, "evidence baseline mismatch")
    matrix = json.loads(baseline_text(MATRIX))
    rows = {
        row["id"]: row for row in matrix["features"]
        if row["equivalence"] == "verified" and row["layer"] != "noctium-extension"
    }
    require(len(rows) == 71, "expected 71 verified baseline regression rows")
    require(isinstance(index["groups"], list), "evidence groups must be a list")

    checklist: dict[str, list[str]] = {}
    totals: Counter[str] = Counter()
    for group in index["groups"]:
        require(isinstance(group, dict) and set(group) == {"rows", "scope", "evidence"},
                "invalid evidence group")
        scope, covered, evidence = group["scope"], group["rows"], group["evidence"]
        require(text_field(scope) and isinstance(covered, list) and bool(covered),
                "expected scoped group rows")
        require(isinstance(evidence, dict), "group evidence must be an object")
        for row_id in covered:
            require(text_field(row_id) and row_id in rows, f"unexpected baseline row: {row_id}")
            require(row_id not in checklist, f"duplicate audit row: {row_id}")
            row = rows[row_id]
            required = row["requiredEvidence"]
            extra = sorted(set(evidence).difference(required))
            require(not extra, f"{row_id}: unrequired evidence kinds: {', '.join(extra)}")
            observed = {entry.split("#", 1)[0] for entry in row["observedEvidence"]}
            row_checklist = [f"{row_id} | {scope}"]
            for kind in required:
                locations = evidence_locations(row_id, kind, evidence.get(kind), observed)
                row_checklist.append(f"  {kind} | {', '.join(locations)}")
                totals[kind] += 1
            checklist[row_id] = row_checklist

    missing = sorted(set(rows).difference(checklist))
    require(not missing, f"missing audit rows: {', '.join(missing)}")
    return checklist, totals


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index", type=Path, default=INDEX)
    display = parser.add_mutually_exclusive_group()
    display.add_argument("--checklist", action="store_true", help="print all audited rows")
    display.add_argument("--row", help="print one audited row")
    options = parser.parse_args()
    try:
        checklist, totals = audit(json.loads(options.index.read_bytes()))
        if options.row:
            require(options.row in checklist, f"row outside the audited baseline: {options.row}")
            print("\n".join(checklist[options.row]))
        elif options.checklist:
            for row in sorted(checklist):
                print("\n".join(checklist[row]))
        else:
            kinds = ", ".join(f"{kind} {totals[kind]}"
                              for kind in ("SEM", "ZK", "LEDGER", "ABI", "HOST", "PROVENANCE"))
            print(f"Checked {len(checklist)} verified regression rows and {sum(totals.values())} requirements")
            print(kinds)
    except (OSError, ValueError) as error:
        print(f"Compact regression evidence check failed: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
