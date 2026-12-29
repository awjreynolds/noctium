#!/usr/bin/env python3
"""Compare Midnight's constraint system with the Lean row model on chosen wire values.

  check-either-key-hostile.py REPORT

REPORT is the output of the hostile_wires example of the runtime. REPORT.lean holds the
verdicts of tests/EitherKey/Hostile.lean on the same assignments.
"""
from collections import Counter
import json
from pathlib import Path
import sys


def verdicts(case, refused):
    """Return what the constraint system and the row model say about one case."""
    if case["accepted"] != (not case["refusals"]):
        raise SystemExit(f"{case['name']}: a verdict without its reason")
    if case["accepted"] and not case["planted"]:
        raise SystemExit(f"{case['name']}: accepted, but the value reached no cell")
    searched = case["way"] != "statement" and not case["accepted"]
    if searched != ("repair" in case):
        raise SystemExit(f"{case['name']}: no search for other helper values")
    if case["changed"] and case["way"] in ("honest", "statement"):
        raise SystemExit(f"{case['name']}: a wire changed")
    repair = case.get("repair", {"judged": [], "accepted": False})
    repaired = repair["accepted"]
    if repaired != ([] in repair["judged"]):
        raise SystemExit(f"{case['name']}: a repaired table without its verdict")
    return case["accepted"] or repaired, not refused


def kind(case, real, model):
    if case["way"] == "statement":
        return "public statement only"
    if real:
        return "allowed by both" if model else "GAP: allowed by Midnight, refused by the model"
    return "allowed by the model alone" if model else "refused by both"


def every_wire(rows, scenario):
    """Refuse a scenario that leaves out a wire of the file or does not change it alone."""
    wires = [wire for row in rows for wire in row["writes"]]
    alone = [set(case["changed"]) for case in scenario["cases"] if case["way"] == "alone"]
    if any(len(changed) != 1 for changed in alone):
        raise SystemExit(f"{scenario['scenario']}: a case changes other wires too")
    if not sorted(wires) == sorted(scenario["wires"]) == sorted(set().union(*alone)):
        raise SystemExit(f"{scenario['scenario']}: a wire is missing")


def controls(report):
    """Refuse a report whose harness cannot accept what it must accept."""
    freed = report["without the range row"]
    if len(freed) != 1 or not freed[0]["accepted"] or freed[0]["refusals"]:
        raise SystemExit("the wide code byte is refused without its range row")
    for scenario in report["scenarios"]:
        helpers = scenario["damaged helpers"]
        runs = scenario["cases"][0]["accepted"]
        for helper in helpers:
            if not helper["refusals"] or (runs and not helper["repaired"]):
                raise SystemExit(f"{scenario['scenario']}: a damaged helper in row {helper['row']}")
        if not helpers:
            raise SystemExit(f"{scenario['scenario']}: no damaged helper")


def compare(report, judged):
    """Return the table rows of one contract and the cases that only one side allows."""
    if (report["contract"], report["digest"]) != (judged["contract"], judged["digest"]):
        raise SystemExit("the two sides read other files")
    controls(report)
    table, single = [], []
    for scenario, refused in zip(report["scenarios"], judged["refused"], strict=True):
        every_wire(report["rows"], scenario)
        for case, rows in zip(scenario["cases"], refused, strict=True):
            real, model = verdicts(case, rows)
            found = kind(case, real, model)
            if case["way"] in ("honest", "statement") and real != (case["way"] == "honest" and model):
                raise SystemExit(f"{scenario['scenario']}, {case['name']}: {found}")
            table.append((scenario["scenario"], case["name"], case["way"], found, case["refusals"],
                          rows, case["planted"]))
            if real != model and case["way"] != "statement":
                single.append((scenario["scenario"], case["name"], case["way"], found))
    return table, single


def main():
    path = Path(sys.argv[1])
    reports = json.loads(path.read_text())
    judged = json.loads(Path(f"{path}.lean").read_text())
    differences = 0
    for report, lean in zip(reports, judged, strict=True):
        table, single = compare(report, lean)
        counts = Counter((scenario, way, found) for scenario, _, way, found, *_ in table)
        for (scenario, way, found), count in counts.items():
            print(f"{report['contract']}, {scenario}, {way}: {count} {found}")
        for scenario, name, way, found in single:
            print(f"  {found}: {scenario}, {name}, {way}")
        differences += len(single)
    if differences:
        raise SystemExit(f"Midnight's constraints and the row model differ on {differences} cases")


if __name__ == "__main__":
    main()
