import copy
from pathlib import Path
import re
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[1]
compare = runpy.run_path(str(ROOT / "scripts/proofs/check-either-key-hostile.py"))["compare"]


def case(name, way, changed, accepted, repair=None):
    found = {"name": name, "way": way, "changed": changed, "statement": ["7"],
             "accepted": accepted, "planted": True, "refusals": [] if accepted else ["row 1 add: gate"]}
    return found | ({"repair": repair} if repair else {})


def given():
    closed = {"steps": 3, "judged": [["row 1 add: gate"]], "accepted": False}
    report = {"contract": "EitherKey", "digest": "ab", "k": 13, "places": {"%a": "constant"},
              "rows": [{"op": "private_input", "writes": ["%a"]}, {"op": "add", "writes": ["%b"]}],
              "without the range row": [{"case": "wide", "wire": "%a", "accepted": True,
                                         "refusals": []}],
              "scenarios": [{"scenario": "code A", "damaged helpers": [
                  {"row": 1, "op": "add", "refusals": ["row 1"], "repaired": True}], "wires": {"%a": ["1"], "%b": ["2"]}, "cases": [
                  case("honest", "honest", {}, True),
                  case("field", "statement", {}, False),
                  case("a", "alone", {"%a": ["5"]}, False, closed),
                  case("b", "alone", {"%b": ["5"]}, False, closed)]}]}
    judged = {"contract": "EitherKey", "digest": "ab", "refused": [[[], [], [1], [1]]]}
    return report, judged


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
    else:
        yield "changed", value + "1"


REPORTED_ONLY = re.compile(
    r"k(\.changed)?|places(\..*)?|rows\.\d+\.op(\.changed)?"
    r"|without the range row\.0\.(case|wire)(\..+)?"
    r"|scenarios\.0\.damaged helpers\.(\d+ twice|added|0\.(op|row|refusals\..+)(\..+)?)"
    r"|scenarios\.0\.damaged helpers\.0\.row"
    r"|scenarios\.0\.wires\.%\w+\..+"
    r"|scenarios\.0\.cases\.\d+\.(statement|repair\.steps)(\..+)?"
    r"|scenarios\.0\.cases\.\d+\.(changed\.%\w+|repair\.judged)\..+")


class CompareHostileValues(unittest.TestCase):
    def test_reads_every_case(self):
        table, single = compare(*given())
        self.assertEqual(len(table), 4)
        self.assertEqual(single, [])

    def test_names_a_gap_and_a_stricter_circuit(self):
        report, judged = given()
        report["scenarios"][0]["cases"][2] |= {"accepted": True, "refusals": []}
        del report["scenarios"][0]["cases"][2]["repair"]
        judged["refused"][0][3] = []
        _, single = compare(report, judged)
        self.assertEqual([found.split(":")[0] for *_, found in single],
                         ["GAP", "allowed by the model alone"])

    def test_a_repaired_table_is_a_gap(self):
        report, judged = given()
        report["scenarios"][0]["cases"][2]["repair"] = {
            "steps": 1, "judged": [[]], "accepted": True}
        self.assertTrue(compare(report, judged)[1][0][3].startswith("GAP"))

    def test_notices_every_other_change(self):
        expected = compare(*given())
        for side in range(2):
            for path, changed in changes(given()[side]):
                if side == 0 and REPORTED_ONLY.fullmatch(path):
                    continue
                sides = list(copy.deepcopy(given()))
                sides[side] = changed
                with self.subTest(side=side, path=path):
                    try:
                        found = compare(*sides)
                    except (SystemExit, KeyError, ValueError, TypeError, AttributeError):
                        continue
                    self.assertNotEqual(found, expected)


if __name__ == "__main__":
    unittest.main()
