import copy
from pathlib import Path
import re
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[1]
CHECKER = runpy.run_path(str(ROOT / "scripts/proofs/check-either-key-hostile.py"))
compare = CHECKER["compare"]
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


if __name__ == "__main__":
    unittest.main()
