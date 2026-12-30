import copy
from pathlib import Path
import re
import runpy
import unittest

from record_faults import refuse_every_change

EVERY_PULL_REQUEST = True
ROOT = Path(__file__).resolve().parents[1]
CHECKER = runpy.run_path(str(ROOT / "scripts/proofs/check-either-key-hostile.py"))
compare, check_record = CHECKER["compare"], CHECKER["check_record"]
BYTES = runpy.run_path(str(ROOT / "scripts/proofs/write-either-key-bytes.py"))
CIRCUIT = BYTES["read_literal"]({name: (ROOT / "proofs" / name).read_text()
                                 for name in BYTES["IMPORTED"]})
KEPT = CHECKER["read"](CHECKER["RECORD"])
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


class Record(unittest.TestCase):
    def refuses(self, reason, change, circuit=CIRCUIT):
        record = copy.deepcopy(KEPT)
        change(record)
        with self.assertRaisesRegex(SystemExit, "hostile record.*" + reason):
            check_record(record, circuit)

    def test_the_kept_record_fits_the_proved_circuit(self):
        check_record(KEPT, CIRCUIT)
        self.refuses("another circuit", lambda record: None, CIRCUIT + b" ")

    def test_every_single_change_is_refused_or_named(self):
        a_count_edited_by_hand_is_not_found = {
            ("changed", ("wires", wire, "values")) for wire, row in KEPT["wires"].items()
            if row["values"] < row["cases"]}
        a_wire_removed_by_hand_is_not_found = {
            ("removed", ("named", i, "changed", j)) for i, row in enumerate(KEPT["named"])
            for j in range(len(row["changed"]))
            if any(int(row["refusedBy"].split()[1]) in CHECKER["reached_rows"](CIRCUIT, wire)
                   for wire in row["changed"][:j] + row["changed"][j + 1:])}
        refuse_every_change(self, KEPT, lambda record: check_record(record, CIRCUIT),
                            a_count_edited_by_hand_is_not_found | a_wire_removed_by_hand_is_not_found)

    def test_a_situation_is_no_copy_of_another(self):
        for name in KEPT["situations"]:
            for other in KEPT["situations"].keys() - {name}:
                with self.subTest(name=name, other=other):
                    copied = {name: KEPT["situations"][other]}
                    self.refuses(f"situations.{name}", lambda record, copied=copied: record[
                        "situations"].update(copied))

    def test_the_codes_are_those_of_the_program(self):
        source = (ROOT / "runtime/examples/hostile_wires/scenarios.rs").read_text()
        self.assertIn(f"FIRST_CODE: [u8; 32] = [{CHECKER['FIRST']}; 32]", source)
        self.assertIn(f"(FIRST_CODE, [{CHECKER['SECOND']}; 32], [{CHECKER['WRONG']}; 32])", source)
        self.assertEqual({name: of[0] for name, of in CHECKER["SCENARIOS"].items()},
                         {name: CHECKER["expected_situation"](*of)["accepted"]
                          for name, of in CHECKER["SITUATIONS"].items()})

    def test_the_control_circuit_is_the_one_that_lean_compares(self):
        fields = (ROOT / "tests/EitherKey/Fields.lean").read_text()
        self.assertIn(f'⟨EitherKeyControl, "{CHECKER["CONTROL"]}"', fields)
        for value in ("not-a-digest", "9" * 64):
            self.refuses("circuitSha256 has another text",
                         lambda record, value=value: record["controlContract"].update(
                             circuitSha256=value))

    def test_every_file_of_the_test_is_named(self):
        for name in KEPT["testFiles"]:
            self.refuses(f"testFiles.{name} is missing",
                         lambda record, name=name: record["testFiles"].pop(name))
            self.refuses(f"{name} is another file",
                         lambda record, name=name: record["testFiles"].update({name: "9" * 64}))

    def test_no_count_is_below_its_limit(self):
        def negative(record):
            wire = record["wires"]["%input_code_byte_0"]
            wire["accepted"] = -1
            wire["refusedBy"][next(iter(wire["refusedBy"]))] += 1

        self.refuses("accepted is not 0", negative)
        for value in (-1, 0, True, 216):
            self.refuses("statementCases is not 215",
                         lambda record, value=value: record.update(statementCases=value))

    def test_an_input_refuses_nothing(self):
        for row in ("row 0 private_input, gate", "row 72 public_input, gate",
                    "row 164 output, gate", "row 151 impact, gate", "row 1 add, gate",
                    "row 148 or", "row 148 or, add and double mul or more", CHECKER["STATEMENT"]):
            with self.subTest(row=row):
                self.refuses("refusedBy has another entry: " + row, lambda record, row=row: record[
                    "wires"]["%input_code_byte_0"].update(refusedBy={row: 1}))

    def moved(self, wire, target):
        """Return a change that moves one case of the largest refusal and keeps every sum."""
        def change(record):
            row = record["wires"][wire]
            largest = max(row["refusedBy"], key=row["refusedBy"].get)
            row["refusedBy"][largest] -= 1
            if target == "accepted":
                row["accepted"] += 1
            else:
                row["refusedBy"][target] = row["refusedBy"].get(target, 0) + 1
        return change

    def test_the_accepted_changes_follow_from_the_rule(self):
        found = CHECKER["expected_accepted"]()
        self.assertEqual({wire: row["accepted"] for wire, row in KEPT["wires"].items()},
                         {wire: found[wire] for wire in KEPT["wires"]})
        self.assertEqual(sum(found.values()), 41)
        self.refuses("%v66.accepted is not 0", self.moved("%v66", "accepted"))
        self.refuses("bytes_a_0.accepted is not 10",
                     self.moved("%input__noctium_bytes_a_0", "accepted"))

    def test_a_row_that_the_value_cannot_reach_refuses_nothing(self):
        for wire, row in (("%v1", "row 73 constrain_to_boolean, Assign big"),
                          ("%v75", "row 74 not, Linear combination"),
                          ("%v63", "row 135 add, Linear combination")):
            with self.subTest(wire=wire):
                self.refuses(f"{wire}.refusedBy has another entry: {row}", self.moved(wire, row))
        reached = CHECKER["reached_rows"]
        self.assertEqual(reached(CIRCUIT, "%v0") & {72, 73, 74, 75, 76}, {74, 75})
        self.assertNotIn(147, reached(CIRCUIT, "%v75"))
        self.assertLessEqual({135, 136, 148, 150}, reached(CIRCUIT, "%input_code_byte_0"))

    def test_a_named_case_names_a_row_that_its_values_reach(self):
        place = next(i for i, row in enumerate(KEPT["named"]) if "%v75" in row["changed"])
        self.refuses("named.refusedBy has another text", lambda record: record["named"][place].update(
            refusedBy="row 74 not, Linear combination"))

    def test_a_row_refuses_only_by_its_own_gadget(self):
        self.refuses("refusedBy has another entry: row 76 mul, range checks",
                     self.moved("%input_code_byte_30", "row 76 mul, range checks"))

    def test_an_invented_named_case_is_refused(self):
        def invented(record):
            wire = record["wires"]["%input_code_byte_0"]
            wire["cases"] -= 1
            wire["refusedBy"][next(iter(wire["refusedBy"]))] -= 1
            record["named"].append(record["named"][0] | {"situation": "never tested"})

        self.refuses("another number of named cases", invented)
        self.refuses("named.situation has another text",
                     lambda record: record["named"][0].update(situation="never tested"))

    def test_the_sums_are_checked(self):
        self.refuses("%v0: the refused and",
                     lambda record: record["wires"]["%v0"].update(cases=900))
        self.refuses("%v0 has more values", lambda record: record["wires"]["%v0"].update(values=12))
        self.refuses("the wires do not add up", lambda record: record.update(changedCases=5328))
        self.refuses("the two contracts do not add up",
                     lambda record: record.update(casesWithControlContract=5334))
        for value in (1, False, None):
            self.refuses("differences is not 0",
                         lambda record, value=value: record.update(differences=value))
        self.refuses("the named cases are missing", lambda record: record.pop("named"))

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
