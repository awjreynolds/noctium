import copy
import json
from pathlib import Path
import re
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[1]
CHECKER = runpy.run_path(str(ROOT / "scripts/proofs/check-either-key-hostile.py"))
compare, check_record = CHECKER["compare"], CHECKER["check_record"]
BYTES = runpy.run_path(str(ROOT / "scripts/proofs/write-either-key-bytes.py"))
CIRCUIT = BYTES["read_literal"]({name: (ROOT / "proofs" / name).read_text()
                                 for name in BYTES["IMPORTED"]})
KEPT = json.loads(CHECKER["RECORD"].read_text())
EXPECTED = {"code A": (True, ["both"]), "wrong code": (False, [])}


def refusal(row):
    return {"row": row, "text": f"row {row} add: gate"}


def case(name, way, changed, row=None, accepted=False):
    found = {"name": name, "way": way, "changed": changed, "statement": ["7"], "planted": True,
             "accepted": accepted, "false row": row,
             "refusals": [] if accepted else [refusal(1)]}
    if way != "statement" and not accepted:
        found["repair"] = {"steps": 3, "search": "searched", "judged": [[refusal(1)]],
                           "accepted": False}
    return found


def scenario(name, accepted, named):
    return {"scenario": name, "wires": {"%a": ["1"], "%b": ["2"]}, "damaged helpers": [
        {"row": 1, "op": "add", "refusals": [refusal(1)], "repaired": accepted}], "cases": [
            case("honest", "honest", {}, accepted=accepted),
            *(case(item, "followed", {"%b": ["5"]}) for item in named),
            case("field", "statement", {}),
            case("row 0 public_input %a two", "alone", {"%a": ["5"]}),
            case("row 1 add %b two", "alone", {"%b": ["5"]}, row=1)]}


def refused(*rows):
    return {"rows": list(rows), "ledger": "not asked"}


def given():
    report = {"contract": "EitherKey", "digest": "ab", "k": 13,
              "places": {"%a": {"own cells": ["Row(1)"]}, "%b": {"own cells": ["Row(1)"]}},
              "rows": [{"op": "public_input", "guard": None, "reads": [], "writes": ["%a"]},
                       {"op": "add", "guard": None, "reads": ["%a"], "writes": ["%b"]}],
              "without the range row": [{"case": "wide", "wire": "%a", "accepted": True,
                                         "refusals": []}],
              "free values": copy.deepcopy(CHECKER["FREE_VALUES"]),
              "scenarios": [scenario(name, *of) for name, of in EXPECTED.items()]}
    runs = {"rows": [], "ledger": "stops"}
    judged = {"contract": "EitherKey", "digest": "ab", "refused": [
        [runs, refused(1), runs, refused(1), refused(1)],
        [refused(1), refused(1), refused(1), refused(1)]]}
    return report, copy.deepcopy(judged)


def changes(value):
    if isinstance(value, dict):
        for key, item in value.items():
            yield key, {name: other for name, other in value.items() if name != key}
            for path, other in changes(item):
                yield f"{key}.{path}", value | {key: other}
    elif isinstance(value, list):
        for i, item in enumerate(value):
            yield f"{i} missing", value[:i] + value[i + 1:]
            yield f"{i} twice", value[:i + 1] + value[i:]
            for path, other in changes(item):
                yield f"{i}.{path}", value[:i] + [other] + value[i + 1:]
        yield "added", [*value, value[0] if value else 1]
    elif isinstance(value, bool):
        yield "changed", not value
    elif isinstance(value, int):
        yield "changed", value + 1
    elif value is None:
        yield "changed", 7
    else:
        yield "changed", value + "1"


CASE = r"scenarios\.\d+\.cases\.\d+\."
HELPER = r"scenarios\.\d+\.damaged helpers\."
REPORTED_ONLY = re.compile(
    r"k(\.changed)?|places(\..*)?|rows\.\d+\.(op|guard|reads)(\..+)?"
    r"|without the range row\.0\.(case|wire)(\..+)?"
    rf"|{HELPER}(\d+ twice|added|0\.(op|row|refusals\..+)(\..+)?)|{HELPER}0\.row"
    rf"|{HELPER}0\.repaired(\.changed)?"
    r"|scenarios\.\d+\.wires\.%\w+\..+"
    rf"|{CASE}(statement|repair\.steps)(\..+)?"
    rf"|{CASE}(changed\.%\w+|repair\.judged)\..+")
REFUSED = (SystemExit, KeyError, ValueError, TypeError, AttributeError, IndexError)


class CompareHostileValues(unittest.TestCase):
    def refuses(self, reason, report, judged):
        with self.assertRaisesRegex(SystemExit, reason):
            compare(report, judged, EXPECTED)

    def test_reads_every_case(self):
        table, single = compare(*given(), EXPECTED)
        self.assertEqual((len(table), single), (9, []))
        self.assertEqual(CHECKER["summary"]([table])[0],
                         "7 assignments compared, 0 of them not plantable; "
                         "2 more test the statement alone")

    def test_names_a_gap(self):
        report, judged = given()
        changed = report["scenarios"][0]["cases"][3]
        changed |= {"accepted": True, "refusals": []}
        del changed["repair"]
        self.assertTrue(compare(report, judged, EXPECTED)[1][0][3].startswith("GAP"))

    def test_a_repaired_table_is_a_gap(self):
        report, judged = given()
        report["scenarios"][0]["cases"][3]["repair"] |= {"judged": [[]], "accepted": True}
        self.assertTrue(compare(report, judged, EXPECTED)[1][0][3].startswith("GAP"))

    def test_refuses_a_refusal_in_another_row(self):
        report, judged = given()
        report["scenarios"][0]["cases"][4]["refusals"] = [refusal(0)]
        self.refuses("the constraints do not refuse at row 1", report, judged)
        report, judged = given()
        judged["refused"][0][4]["rows"] = [0]
        self.refuses("the model does not refuse row 1", report, judged)

    def test_refuses_a_row_that_is_never_false(self):
        report, judged = given()
        report["rows"].append({"op": "constrain_bits", "guard": None, "reads": ["%a"],
                               "writes": []})
        self.refuses(r"no case makes rows \[2\] false", report, judged)

    def test_refuses_empty_evidence(self):
        report, judged = given()
        report["scenarios"][0]["cases"][0] = case("honest", "honest", {})
        judged["refused"][0][0] = refused(1)
        self.refuses("another verdict on the unchanged values", report, judged)
        report, judged = given()
        report["scenarios"], judged["refused"] = [], []
        self.refuses("another list of situations", report, judged)
        report, judged = given()
        report["scenarios"][0]["cases"][4]["planted"] = False
        self.refuses("the value reached no cell", report, judged)
        report, judged = given()
        del report["scenarios"][0]["cases"][1], judged["refused"][0][1]
        self.refuses("another list of named cases", report, judged)

    def test_refuses_a_changed_call_that_the_ledger_runs(self):
        for step in ("stops", "another end state", "not asked", "refused"):
            report, judged = given()
            changed = report["scenarios"][0]["cases"][3]
            changed |= {"accepted": True, "refusals": []}
            del changed["repair"]
            judged["refused"][0][3] = {"rows": [], "ledger": step}
            with self.subTest(step=step):
                if step == "refused":
                    compare(report, judged, EXPECTED)
                else:
                    self.refuses("the ledger model says", report, judged)

    def test_notices_every_other_change(self):
        expected = compare(*given(), EXPECTED)
        for side in range(2):
            for path, changed in changes(given()[side]):
                if side == 0 and REPORTED_ONLY.fullmatch(path):
                    continue
                sides = list(given())
                sides[side] = changed
                with self.subTest(side=side, path=path):
                    try:
                        found = compare(*sides, EXPECTED)
                    except REFUSED:
                        continue
                    self.assertNotEqual(found, expected)


RECORD_ONLY = re.compile(
    r"commit|statementCases|controlContract\.circuitSha256|testFiles\..+\.rs"
    r"|wires\.%\w+\.values|named\.\d+\.(changed\.\d+( missing| twice)?|changed\.added|refusedBy)"
    r"|situations\.wrong code\.publicTestCode"
    r"|situations\.(wrong code|stopped, code B)\.publicInputs\.(%input__noctium_bytes_[ab]_[01])"
    r"|situations\.(code A|equal fingerprints)\.publicInputs\.%input__noctium_bytes_b_[01]"
    r"|situations\.(code B|equal fingerprints)\.publicInputs\.%input__noctium_bytes_a_[01]")


class Record(unittest.TestCase):
    def refuses(self, reason, record, circuit=CIRCUIT):
        with self.assertRaisesRegex(SystemExit, "hostile record: " + reason):
            check_record(record, circuit)

    def test_the_kept_record_fits_the_proved_circuit(self):
        check_record(KEPT, CIRCUIT)

    def test_every_other_change_is_refused(self):
        accepted = set()
        for place, changed in changes(KEPT):
            try:
                check_record(changed, CIRCUIT)
            except REFUSED:
                continue
            accepted.add(place.removesuffix(".changed"))
        self.assertEqual([place for place in accepted if not RECORD_ONLY.fullmatch(place)], [])

    def test_each_fault_has_its_reason(self):
        self.refuses("another circuit", KEPT, CIRCUIT + b" ")
        wires = KEPT["wires"]
        first = wires["%v0"]
        for reason, change in (
                ("another list of entries", {"note": 1}),
                ("another circuit", {"circuitSha256": "9" * 64}),
                ("another list of wires", {"wires": wires | {"%v0": first | {"row": 1}}}),
                ("another list of wires", {"wires": {"%v0": first}}),
                ("%v0: the refused and", {"wires": wires | {"%v0": first | {"cases": 900}}}),
                ("%v0 has no false value", {"wires": wires | {"%v0": first | {"values": 0}}}),
                ("the circuit has no row 1 add", {"wires": wires | {"%v0": first | {
                    "refusedBy": {"row 1 add, gate": first["cases"] - first["accepted"]}}}}),
                ("%v0 has another entry", {"wires": wires | {"%v0": first | {"note": 1}}}),
                ("another named case", {"named": [KEPT["named"][0] | {"note": 1}, *KEPT["named"][1:]]}),
                ("the wires do not add up", {"changedCases": 5328}),
                ("the two contracts do not add up", {"casesWithControlContract": 5334}),
                ("no control contract", {"casesWithControlContract": 5334, "controlContract": {
                    "circuitSha256": KEPT["circuitSha256"], "cases": 0}}),
                ("Midnight and the model differ", {"differences": 1}),
                ("another list of situations", {"situations": {}}),
                ("code A: another honest verdict", {"situations": KEPT["situations"] | {
                    "code A": KEPT["situations"]["wrong code"]}}),
                ("wrong code: another start state", {"situations": KEPT["situations"] | {
                    "wrong code": KEPT["situations"]["wrong code"] | {
                        "publicInputs": KEPT["situations"]["stopped, code B"]["publicInputs"]}}}),
                ("code A: another list of named", {"named": KEPT["named"][1:]})):
            with self.subTest(reason=reason):
                self.refuses(reason, KEPT | change)

    def test_counts_the_cases_of_both_contracts(self):
        code = {f"%input_code_byte_{i}": ["3"] for i in range(32)}
        reports = [given()[0], given()[0] | {"contract": "EitherKeyControl", "digest": "cd"}]
        for scenario in reports[0]["scenarios"]:
            scenario["wires"] |= code
        tables = [compare(*given(), EXPECTED)[0] for _ in reports]
        found = CHECKER["recorded"](reports, tables, 0)
        self.assertEqual((found["casesWithControlContract"], found["controlContract"]),
                         (14, {"circuitSha256": "cd", "cases": 7}))

    def test_counts_each_case_once(self):
        report, _ = given()
        found = CHECKER["wire_counts"](report)
        self.assertEqual(found["%b"], {
            "row": 1, "role": "add", "values": 1, "cases": 2, "accepted": 0,
            "refusedBy": {"row 1 add": 2}})
        self.assertEqual(CHECKER["refused_by"]({"false row": 2, "refusals": [refusal(1), refusal(2)]}),
                         "row 2 add")
        self.assertEqual(CHECKER["refused_by"]({"false row": None, "refusals": [refusal(3), refusal(1)]}),
                         "row 1 add")
        self.assertEqual(CHECKER["refused_by"]({"false row": 5, "refusals": [refusal(None)]}),
                         CHECKER["STATEMENT"])


if __name__ == "__main__":
    unittest.main()
