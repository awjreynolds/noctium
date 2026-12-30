#!/usr/bin/env python3
"""Compare Midnight's constraint system with the Lean row model on chosen wire values.

  check-either-key-hostile.py REPORT [--record]

REPORT is the output of the hostile_wires example of the runtime. REPORT.lean holds the
verdicts of tests/EitherKey/Hostile.lean on the same assignments. The counts must equal
docs/development/either-key-hostile.json. --record writes that file.
"""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
RECORD = ROOT / "docs/development/either-key-hostile.json"

UNEQUAL = ["A is marked unequal in the high limb", "A is marked unequal in the low limb",
           "A is marked unequal in the joined bit"]
SCENARIOS = {
    "code A": (True, UNEQUAL),
    "code B": (True, ["stopped is 2", "a code byte above 255 with the same packed code",
                      "a code byte of 256"]),
    "wrong code": (False, ["OR is 1 while both comparisons are 0",
                           "A is marked equal in both limbs",
                           "A is marked equal in the joined bit",
                           "the hash output is the fingerprint A",
                           "the hash reads the packed code A", "the final assertion reads 1"]),
    "stopped, code B": (False, ["a stopped contract reads as running",
                                "stopped is 2 and reads as running"]),
    "equal fingerprints": (True, UNEQUAL),
}
EXTRA_READ = {"extra read, code A": (True, []), "extra read, code B": (True, [])}
EXPECTED = {"EitherKey": SCENARIOS, "EitherKeyControl": SCENARIOS | EXTRA_READ}
FREE_VALUES = [{"value": value, "statement": statement, "accepted": statement == "own"}
               for value in ("binding input", "opening") for statement in ("own", "old")]
SEARCH_ENDS = {"searched", "searched, step limit", "the constraints on equal cells refuse",
               "no helper cell can mend one broken gate",
               "helper cells inside the hash, not searched"}
STATEMENT = "the public statement or a constant"
FIELDS = {"commit", "contract", "circuitSha256", "testFiles", "situations", "wires", "named",
          "statementCases", "casesWithControlContract", "controlContract", "changedCases", "differences"}


def verdicts(case, refused):
    """Return what the constraint system and the row model say about one case."""
    if case["accepted"] != (not case["refusals"]):
        raise SystemExit(f"{case['name']}: a verdict without its reason")
    searched = case["way"] != "statement" and not case["accepted"]
    if searched != ("repair" in case):
        raise SystemExit(f"{case['name']}: no search for other helper values")
    if bool(case["changed"]) != (case["way"] in ("alone", "followed")):
        raise SystemExit(f"{case['name']}: another set of changed wires")
    if not searched:
        return case["accepted"], not refused
    repair = case["repair"]
    if repair["search"] not in SEARCH_ENDS:
        raise SystemExit(f"{case['name']}: the search ends without a known reason")
    if repair["accepted"] != ([] in repair["judged"]):
        raise SystemExit(f"{case['name']}: a repaired table without its verdict")
    return repair["accepted"], not refused


def ledger_step(case, verdict):
    """Refuse a changed assignment that the ledger model runs from the unchanged state."""
    expected = "not asked" if verdict["rows"] else "refused" if case["changed"] else "stops"
    if verdict["ledger"] != expected:
        raise SystemExit(f"{case['name']}: the ledger model says {verdict['ledger']}, "
                         f"expected {expected}")
    return expected


def false_row(report, case, refused):
    """Require both sides to refuse a case at the row that it makes false."""
    row = case["false row"]
    if (row is None) == (case["name"].startswith("row ") and "_input " not in case["name"]):
        raise SystemExit(f"{case['name']}: another false row")
    if row is None:
        return
    if not case["name"].startswith(f"row {row} {report['rows'][row]['op']} "):
        raise SystemExit(f"{case['name']}: the name shows another row")
    if row not in refused:
        raise SystemExit(f"{case['name']}: the model does not refuse row {row}")
    writes = report["rows"][row]["writes"]
    places = [report["places"][wire] for wire in writes if wire in case["changed"]]
    allowed = {row}
    if any(place == "constant" or "cells of another wire" in place for place in places):
        allowed |= {i for i, other in enumerate(report["rows"]) if set(writes) & set(other["reads"])}
    constant = "constant" in places
    found = [refusal for refusal in case["refusals"] if refusal["row"] in allowed
             or (constant and refusal["text"].startswith(STATEMENT))]
    if not found:
        raise SystemExit(f"{case['name']}: the constraints do not refuse at row {row}")


def planted(report, case):
    constants = [wire for wire in case["changed"] if report["places"][wire] == "constant"]
    if not case["planted"] and (case["accepted"] or not constants):
        raise SystemExit(f"{case['name']}: the value reached no cell")


def kind(case, real, model):
    if case["way"] == "statement":
        return "public statement only"
    if real:
        accepts = "the constraints accept, the model "
        return accepts + "accepts" if model else f"GAP: {accepts}refuses"
    return "the constraints refuse, the model " + ("accepts" if model else "refuses")


def every_wire(rows, scenario):
    """Refuse a scenario that leaves out a wire of the file or does not change it alone."""
    wires = [wire for row in rows for wire in row["writes"]]
    alone = [set(case["changed"]) for case in scenario["cases"] if case["way"] == "alone"]
    if any(len(changed) != 1 for changed in alone):
        raise SystemExit(f"{scenario['scenario']}: a case changes other wires too")
    if not sorted(wires) == sorted(scenario["wires"]) == sorted(set().union(*alone)):
        raise SystemExit(f"{scenario['scenario']}: a wire is missing")


def can_refuse(row):
    fixed_guard = row["op"] == "impact" and str(row["guard"]).startswith("0x")
    return not (row["op"].endswith("_input") or row["op"] == "output" or fixed_guard)


def every_row(report, judged):
    """Refuse a report in which some row of the file is never false."""
    seen = {row for scenario in judged["refused"] for verdict in scenario for row in verdict["rows"]}
    missed = [i for i, row in enumerate(report["rows"]) if can_refuse(row) and i not in seen]
    if missed:
        raise SystemExit(f"{report['contract']}: no case makes rows {missed} false")


def expected_cases(report, expected):
    """Refuse a report without the agreed situations, honest verdicts and named cases."""
    if [scenario["scenario"] for scenario in report["scenarios"]] != list(expected):
        raise SystemExit(f"{report['contract']}: another list of situations")
    for scenario in report["scenarios"]:
        accepted, names = expected[scenario["scenario"]]
        first, *others = scenario["cases"]
        if (first["way"], first["accepted"]) != ("honest", accepted):
            raise SystemExit(f"{scenario['scenario']}: another verdict on the unchanged values")
        found = [case["name"] for case in others if case["way"] == "followed"
                 and not case["name"].startswith("row ")]
        if found != names:
            raise SystemExit(f"{scenario['scenario']}: another list of named cases")


def controls(report):
    """Refuse a report whose harness cannot accept what it must accept."""
    freed = report["without the range row"]
    if len(freed) != 1 or not freed[0]["accepted"] or freed[0]["refusals"]:
        raise SystemExit("the constraints refuse the wide code byte without its range row")
    if report["free values"] != FREE_VALUES:
        raise SystemExit("another verdict on the binding input or the opening")
    for scenario in report["scenarios"]:
        helpers = scenario["damaged helpers"]
        runs = scenario["cases"][0]["accepted"]
        for helper in helpers:
            if not helper["refusals"] or (runs and not helper["repaired"]):
                raise SystemExit(f"{scenario['scenario']}: a damaged helper in row {helper['row']}")
        if not helpers:
            raise SystemExit(f"{scenario['scenario']}: no damaged helper")


def compare(report, judged, expected):
    """Return the table rows of one contract and the cases that only one side allows."""
    if (report["contract"], report["digest"]) != (judged["contract"], judged["digest"]):
        raise SystemExit("the two sides read other files")
    expected_cases(report, expected)
    controls(report)
    every_row(report, judged)
    table, single = [], []
    for scenario, refused in zip(report["scenarios"], judged["refused"], strict=True):
        every_wire(report["rows"], scenario)
        for case, verdict in zip(scenario["cases"], refused, strict=True):
            rows, step = verdict["rows"], ledger_step(case, verdict)
            false_row(report, case, rows)
            planted(report, case)
            real, model = verdicts(case, rows)
            found = kind(case, real, model)
            if case["way"] == "statement" and real:
                raise SystemExit(f"{scenario['scenario']}, {case['name']}: the constraints accept")
            search = case.get("repair", {}).get("search")
            table.append((scenario["scenario"], case["name"], case["way"], found, case["refusals"],
                          rows, case["planted"], search, step))
            if real != model and case["way"] != "statement":
                single.append((scenario["scenario"], case["name"], case["way"], found))
    return table, single


def summary(tables):
    rows = [row for table in tables for row in table]
    wires = [row for row in rows if row[2] != "statement"]
    unplanted = sum(not row[6] for row in wires)
    lines = [f"{len(wires)} assignments compared, {unplanted} of them not plantable; "
             f"{len(rows) - len(wires)} more test the statement alone"]
    lines += [f"{count} {found}, ledger model: {step}" for (found, step), count
              in Counter((row[3], row[8]) for row in wires).items()]
    lines += [f"search: {count} {end}" for end, count
              in Counter(row[7] for row in wires if row[7]).items()]
    return lines


def refused_by(case):
    """Name the row of Midnight's circuit that refuses a case: the false one, or else the first."""
    rows = [refusal["row"] for refusal in case["refusals"] if refusal["row"] is not None]
    if not rows:
        return STATEMENT
    row = case["false row"] if case["false row"] in rows else min(rows)
    return next(r["text"] for r in case["refusals"] if r["row"] == row).split(":")[0]


def wire_counts(report):
    """Count for each wire of the circuit the false values and the rows that refuse them."""
    held = {wire: {"row": i, "role": row["op"], "values": set(), "cases": 0, "accepted": 0,
                   "refusedBy": Counter()}
            for i, row in enumerate(report["rows"]) for wire in row["writes"]}
    for case in (case for scenario in report["scenarios"] for case in scenario["cases"]):
        if case["name"].startswith("row "):
            wire = case["name"].split()[3]
            held[wire]["values"].add(json.dumps(case["changed"][wire]))
            held[wire]["cases"] += 1
            if case["accepted"]:
                held[wire]["accepted"] += 1
            else:
                held[wire]["refusedBy"][refused_by(case)] += 1
    return {wire: row | {"values": len(row["values"]), "refusedBy": dict(row["refusedBy"])}
            for wire, row in held.items()}


def situation(scenario):
    """Return the honest call of a situation. Its code is a fixed public test value."""
    wires = {wire: value for wire, [value, *_] in scenario["wires"].items()}
    code = bytes(int(wires.pop(f"%input_code_byte_{i}"), 16) for i in range(32))
    return {"publicTestCode": code.hex(), "accepted": scenario["cases"][0]["accepted"],
            "publicInputs": {wire: wires[wire] for wire in wires if wire.startswith("%input_")}}


def recorded(reports, tables, differences):
    """Return what the record holds of one run: the test, the circuit and the counted cases."""
    report = reports[0]
    tests = [ROOT / "tests/EitherKey/Hostile.lean",
             *sorted((ROOT / "runtime/examples/hostile_wires").glob("*.rs"))]
    cases = {other["contract"]: sum(row[2] != "statement" for row in table)
             for other, table in zip(reports, tables, strict=True)}
    found = {"contract": report["contract"], "circuitSha256": report["digest"],
             "testFiles": {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
                           for path in tests},
             "situations": {row["scenario"]: situation(row) for row in report["scenarios"]},
             "wires": wire_counts(report),
             "named": [{"situation": scenario["scenario"], "case": case["name"],
                        "changed": sorted(case["changed"]), "refusedBy": refused_by(case)}
                       for scenario in report["scenarios"] for case in scenario["cases"]
                       if case["way"] == "followed" and not case["name"].startswith("row ")],
             "statementCases": sum(row[2] == "statement" for row in tables[0]),
             "casesWithControlContract": sum(cases.values()),
             "controlContract": {"circuitSha256": reports[1]["digest"],
                                 "cases": cases["EitherKeyControl"]}, "differences": differences}
    return found | {"changedCases": counted(found)}


def counted(record):
    return sum(row["cases"] for row in record["wires"].values()) + len(record["named"])


def honest(state):
    """Judge an honest call by the rule: it still runs and the code opens A or B."""
    digest = sha256(bytes.fromhex(state["publicTestCode"])).digest()
    opening = [f"{digest[31]:x}", f"{int.from_bytes(digest[:31], 'little'):x}"]
    inputs = state["publicInputs"]
    return inputs["%input_already"] == "0" and opening in [
        [inputs[f"%input__noctium_bytes_{name}_{limb}"] for limb in (0, 1)] for name in "ab"]


def check_record(record, circuit, root=ROOT):
    """Refuse a record that does not fit the bytes of the circuit, the test files and its sums."""
    def expect(holds, reason):
        if not holds:
            raise SystemExit(f"hostile record: {reason}")

    expect(set(record) == FIELDS and record["contract"] == "EitherKey", "another list of entries")
    expect(record["circuitSha256"] == sha256(circuit).hexdigest(), "another circuit")
    for name, digest in record["testFiles"].items():
        expect(sha256((root / name).read_bytes()).hexdigest() == digest, f"{name} is another file")
    expect("tests/EitherKey/Hostile.lean" in record["testFiles"], "no Lean test")
    rows = json.loads(circuit)["instructions"]
    written = {wire: (i, row["op"]) for i, row in enumerate(rows)
               for wire in [row.get("output"), *row.get("outputs", [])] if wire}
    expect({wire: (row["row"], row["role"]) for wire, row in record["wires"].items()} == written,
           "another list of wires than the circuit")
    places = {f"row {i} {row['op']}" for i, row in enumerate(rows)} | {STATEMENT}
    for wire, row in record["wires"].items():
        expect(set(row) == {"row", "role", "values", "cases", "accepted", "refusedBy"},
               f"{wire} has another entry")
        expect(0 < row["values"] <= row["cases"], f"{wire} has no false value")
        expect(row["accepted"] + sum(row["refusedBy"].values()) == row["cases"],
               f"{wire}: the refused and accepted cases are not all cases")
    for row in record["named"]:
        expect(set(row) == {"situation", "case", "changed", "refusedBy"}
               and row["changed"] and set(row["changed"]) <= set(written), "another named case")
    named = [row["refusedBy"] for row in record["named"]]
    for place in {*named, *(place for row in record["wires"].values() for place in row["refusedBy"])}:
        expect(place.split(",")[0] in places, f"the circuit has no {place}")
    expect(list(record["situations"]) == list(SCENARIOS), "another list of situations")
    for name, (accepted, cases) in SCENARIOS.items():
        state = record["situations"][name]
        expect(state["accepted"] is accepted is honest(state), f"{name}: another honest verdict")
        expect(state["publicInputs"]["%input_already"] == str(int(name.startswith("stopped"))),
               f"{name}: another start state")
        found = [row["case"] for row in record["named"] if row["situation"] == name]
        expect(found == cases, f"{name}: another list of named cases")
    expect(record["changedCases"] == counted(record), "the wires do not add up to the changed cases")
    control = record["controlContract"]
    expect(set(control) == {"circuitSha256", "cases"} and control["cases"] > 0
           and control["circuitSha256"] != record["circuitSha256"], "no control contract")
    expect(record["casesWithControlContract"] == control["cases"] + record["changedCases"]
           + len(record["situations"]), "the two contracts do not add up to all cases")
    expect(record["differences"] == 0, "Midnight and the model differ")


def main():
    path, *mode = sys.argv[1:]
    if mode not in ([], ["--record"]):
        raise SystemExit(__doc__)
    path = Path(path)
    reports = json.loads(path.read_text())
    judged = json.loads(Path(f"{path}.lean").read_text())
    if [report["contract"] for report in reports] != list(EXPECTED):
        raise SystemExit("another list of contracts")
    tables, differences = [], 0
    for report, lean in zip(reports, judged, strict=True):
        table, single = compare(report, lean, EXPECTED[report["contract"]])
        tables.append(table)
        for (scenario, way, found), count in Counter((s, w, f) for s, _, w, f, *_ in table).items():
            print(f"{report['contract']}, {scenario}, {way}: {count} {found}")
        for scenario, name, way, found in single:
            print(f"  {found}: {scenario}, {name}, {way}")
        differences += len(single)
    print("\n".join(summary(tables)))
    if differences:
        raise SystemExit(f"Midnight's constraints and the row model differ on {differences} cases")
    found = recorded(reports, tables, differences)
    if mode:
        commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
        RECORD.write_text(json.dumps({"commit": commit} | found, indent=2) + "\n")
    elif found | {"commit": None} != json.loads(RECORD.read_text()) | {"commit": None}:
        raise SystemExit(f"no difference, but another test than the recorded one: {found}")


if __name__ == "__main__":
    main()
