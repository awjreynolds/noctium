#!/usr/bin/env python3
"""Compare Midnight's constraint system with the Lean row model on chosen wire values.

  check-either-key-hostile.py REPORT [--record]

REPORT is the output of the hostile_wires example of the runtime. REPORT.lean holds the
verdicts of tests/EitherKey/Hostile.lean on the same assignments. The counts must equal
docs/development/either-key-hostile.json. --record writes that file.
"""
from collections import Counter
from functools import cache
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from record_form import COMMIT, DIGEST, Each, Least, fit, read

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
FIRST, SECOND, WRONG = 3, 2, 9
SITUATIONS = {"code A": (FIRST, FIRST, SECOND, False), "code B": (SECOND, FIRST, SECOND, False),
              "wrong code": (WRONG, FIRST, SECOND, False),
              "stopped, code B": (SECOND, FIRST, SECOND, True),
              "equal fingerprints": (SECOND, SECOND, SECOND, False)}
GADGETS = {
    "constrain_bits": ["range checks"], "constrain_to_boolean": ["Assign big"],
    "assert": ["assign with shifted inverse"], "persistent_hash": ["range checks", "Assign fixed"],
    "test_eq": ["is_equal (i)", "add and double mul"],
    **dict.fromkeys(("add", "mul", "not", "bytes_into_natives"), ["Linear combination"]),
    **dict.fromkeys(("cond_select", "or"), ["add and double mul"])}
SHARED_CELLS = {
    "%v63": {136: "row 137 takes the last byte of the hash output of row 136 as this value"},
    "%v75": {148: "row 149 takes the bit of row 148 as this value"},
    "%v76": {136: "row 161 selects a constant, and row 136 assigns a constant of the key too"}}
CONTROL = "574f466425ee67e20bb0eaee0b91ea90126cfbf26a2a6806d9f07982b6432517"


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


def test_files(root):
    """Return the digest of every file of the test, and refuse a test without one of its modules."""
    folder = root / "runtime/examples/hostile_wires"
    for name in re.findall(r"^mod (\w+);", (folder / "main.rs").read_text(), re.M):
        if not (folder / f"{name}.rs").is_file():
            raise SystemExit(f"hostile record: the module {name}.rs of the test is gone")
    paths = [root / "tests/EitherKey/Hostile.lean", *sorted(folder.glob("*.rs"))]
    return {str(path.relative_to(root)): sha256(path.read_bytes()).hexdigest() for path in paths}


def recorded(reports, tables, differences):
    """Return what the record holds of one run: the test, the circuit and the counted cases."""
    report = reports[0]
    cases = {other["contract"]: sum(row[2] != "statement" for row in table)
             for other, table in zip(reports, tables, strict=True)}
    found = {"contract": report["contract"], "circuitSha256": report["digest"],
             "testFiles": test_files(ROOT),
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


def expected_situation(code, a, b, stopped):
    """Calculate the honest call of a situation from its codes, by the rule of the contract."""
    digests = [sha256(bytes([byte]) * 32).digest() for byte in (code, a, b)]
    inputs = {f"%input__noctium_bytes_{name}_{limb}": f"{value:x}"
              for name, digest in zip("ab", digests[1:], strict=True)
              for limb, value in enumerate((digest[31], int.from_bytes(digest[:31], "little")))}
    return {"publicTestCode": (bytes([code]) * 32).hex(),
            "accepted": not stopped and digests[0] in digests[1:],
            "publicInputs": inputs | {"%input_already": str(int(stopped))}}


def limbs(digest):
    return [digest[31], int.from_bytes(digest[:31], "little")]


def opens(code, a, b, stopped):
    return not stopped and code in (a, b)


@cache
def expected_accepted():
    """Count for each public input the changes after which the contract still allows the call.

    Midnight's constraints must accept exactly these: they name another state, and the ledger
    refuses that. The harness tries the value plus one, zero, one, two and the value minus one.
    """
    found = Counter()
    for code, a, b, stopped in SITUATIONS.values():
        code, a, b = (limbs(sha256(bytes([byte]) * 32).digest()) for byte in (code, a, b))
        for name, state in (("a", a), ("b", b)):
            for limb, value in enumerate(state):
                for other in {value + 1, 0, 1, 2, value - 1} - {value}:
                    changed = [other if i == limb else kept for i, kept in enumerate(state)]
                    left, right = (changed, b) if name == "a" else (a, changed)
                    found[f"%input__noctium_bytes_{name}_{limb}"] += opens(
                        code, left, right, stopped)
        for other in {stopped + 1, 0, 1, 2, stopped - 1} - {int(stopped)}:
            found["%input_already"] += opens(code, a, b, other != 0)
    return found


def names_in(value):
    if isinstance(value, list):
        return {name for item in value for name in names_in(item)}
    return {value} if isinstance(value, str) and value.startswith("%") else set()


@cache
def instructions(circuit):
    return json.loads(circuit)["instructions"]


@cache
def reached_rows(circuit, wire):
    """Return the rows that a changed value of a wire can make false, by following the outputs."""
    changed, reached = {wire}, set(SHARED_CELLS.get(wire, ()))
    for i, row in enumerate(instructions(circuit)):
        written = names_in(row.get("output")) | names_in(row.get("outputs"))
        read_ = {name for key, value in row.items() if key not in ("output", "outputs")
                 for name in names_in(value)}
        if changed & (written | read_):
            reached.add(i)
            changed |= written
    return reached


@cache
def refusing_places(circuit, wires):
    """Return the pattern of the places that can refuse a change of these wires.

    An assertion counts always: it is false in a refused situation before anything changes.
    """
    rows = instructions(circuit)
    reached = {i for wire in wires for i in reached_rows(circuit, wire)}
    reached |= {i for i, row in enumerate(rows) if row["op"] == "assert"}
    return "|".join(f"row {i} {rows[i]['op']}, ({'|'.join(map(re.escape, GADGETS[rows[i]['op']]))})"
                    for i in sorted(reached) if rows[i]["op"] in GADGETS)


def record_form(circuit, tests):
    """Return the exact form of a record for the rows of a circuit and the files of the test."""
    rows = instructions(circuit)
    accepted = expected_accepted()
    written = {wire: (i, row["op"]) for i, row in enumerate(rows)
               for wire in [row.get("output"), *row.get("outputs", [])] if wire}
    fields = 2 + sum(len(row["inputs"]) for row in rows if row["op"] == "impact")
    situations = {name: expected_situation(*of) for name, of in SITUATIONS.items()}
    return {"commit": COMMIT, "contract": "EitherKey", "circuitSha256": DIGEST,
            "testFiles": dict.fromkeys(tests, DIGEST),
            "situations": {name: state | {"publicInputs": {
                key: re.escape(value) for key, value in state["publicInputs"].items()}}
                for name, state in situations.items()},
            "wires": {wire: {"row": row, "role": op, "values": Least(1), "cases": Least(1),
                             "accepted": accepted[wire],
                             "refusedBy": Each(refusing_places(circuit, (wire,)), Least(1))}
                      for wire, (row, op) in written.items()},
            "statementCases": len(situations) * (fields + 1), "changedCases": Least(1),
            "casesWithControlContract": Least(1), "differences": 0,
            "controlContract": {"circuitSha256": CONTROL, "cases": Least(1)}}, written


def check_record(record, circuit, root=ROOT):
    """Refuse a record that does not fit the bytes of the circuit, the test files and its sums."""
    def expect(holds, reason):
        if not holds:
            raise SystemExit(f"hostile record: {reason}")

    tests = test_files(root)
    form, written = record_form(circuit, tests)
    named = record.get("named") if isinstance(record, dict) else None
    expect(isinstance(named, list), "the named cases are missing")
    fit({key: value for key, value in record.items() if key != "named"}, form, "hostile record")
    expect(record["circuitSha256"] == sha256(circuit).hexdigest(), "another circuit")
    for name, digest in tests.items():
        expect(record["testFiles"][name] == digest, f"{name} is another file")
    for wire, row in record["wires"].items():
        expect(row["values"] <= row["cases"], f"{wire} has more values than cases")
        expect(row["accepted"] + sum(row["refusedBy"].values()) == row["cases"],
               f"{wire}: the refused and accepted cases are not all cases")
    cases = [(situation, case) for situation, (_, cases) in SCENARIOS.items() for case in cases]
    expect(len(named) == len(cases), "another number of named cases")
    for row, (situation, case) in zip(named, cases, strict=True):
        changed = row.get("changed") if isinstance(row, dict) else None
        expect(isinstance(changed, list) and changed and set(map(type, changed)) == {str}
               and changed == sorted(set(changed) & set(written)), f"{case}: another list of wires")
        fit({key: value for key, value in row.items() if key != "changed"},
            {"situation": re.escape(situation), "case": re.escape(case), "refusedBy": refusing_places(circuit, tuple(changed))},
            "hostile record.named")
    expect(record["changedCases"] == counted(record),
           "the wires do not add up to the changed cases")
    expect(record["casesWithControlContract"] == record["controlContract"]["cases"]
           + record["changedCases"] + len(SITUATIONS),
           "the two contracts do not add up to all cases")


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
    elif found | {"commit": None} != read(RECORD) | {"commit": None}:
        raise SystemExit(f"no difference, but another test than the recorded one: {found}")


if __name__ == "__main__":
    main()
