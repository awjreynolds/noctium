import copy
import importlib.util
import json
from pathlib import Path
import re
import tempfile
import unittest

EVERY_PULL_REQUEST = True
ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/proofs/read-hostile-record.py"
SPEC = importlib.util.spec_from_file_location("hostile_reader", SCRIPT)
reader = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(reader)


def changed(value):
    if isinstance(value, bool):
        return not value
    if isinstance(value, int):
        return value + 1
    if isinstance(value, str):
        if re.fullmatch("[0-9a-f]+", value):
            return ("1" if value[0] == "0" else "0") + value[1:]
        return value + " (changed)"
    if isinstance(value, dict):
        return {}
    if isinstance(value, list):
        return []
    raise AssertionError(type(value))


# Explicitly declared semantic blind spots; see the page.
# A surviving mutation outside one of these paths is a test failure.
def uncheckable(path):
    if path[0] in {"commit", "testFiles", "statementCases"}:
        return True
    if path[0] == "controlContract" and path[1:] == ("circuitSha256",):
        return True
    if path == ("situations", "wrong code", "publicTestCode"):
        return True
    if path[0] == "wires" and len(path) == 3 and path[2] == "values":
        return True
    if path[0] == "named" and len(path) >= 3 and path[2] in {"case", "changed"}:
        return True
    return False


def entries(value, prefix=()):
    if isinstance(value, (dict, list)):
        items = value.items() if isinstance(value, dict) else enumerate(value)
        for key, item in items:
            path = prefix + (key,)
            yield path, item
            yield from entries(item, path)


def alter(record, path, action, value):
    result = copy.deepcopy(record)
    parent = result
    for key in path[:-1]:
        parent = parent[key]
    key = path[-1]
    if action == "change":
        parent[key] = changed(value)
    elif action == "remove":
        del parent[key]
    elif isinstance(parent, list):
        parent.insert(key, copy.deepcopy(value))
    elif action == "add":
        name = f"extra_{key}"
        parent[name] = copy.deepcopy(value)
    return result


class ReaderTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # Deliberately no skip if absent.
        cls.record = reader.load_record(ROOT)
        cls.rows = reader.read_circuit(ROOT)
        cls.index = reader.index(cls.rows)

    def check(self, record):
        return reader.check_record(record, self.rows, self.index)

    def test_actual_record(self):
        r = self.check(self.record)
        self.assertEqual((r["wires"], r["wireCases"], r["namedCases"], r["accepted"], r["refused"]),
                         (114, 5312, 17, 41, 5288))
        self.assertEqual(r["comparisonGap"], 5)
        self.assertEqual(sum(n for _, n, _ in r["acceptedPublic"]), 41)
        self.assertEqual(len(r["acceptedCases"]), 41)

    def test_missing_wire(self):
        r = copy.deepcopy(self.record)
        del r["wires"]["%v76"]
        with self.assertRaisesRegex(ValueError, "inventory"):
            self.check(r)

    def test_unknown_constraint_row(self):
        r = copy.deepcopy(self.record)
        w = r["wires"]["%v0"]["refusedBy"]
        n = w.pop("row 74 not, Linear combination")
        w["row 300 not, Linear combination"] = n
        with self.assertRaisesRegex(ValueError, "row/op"):
            self.check(r)

    def test_wrong_constraint_operation(self):
        r = copy.deepcopy(self.record)
        w = r["wires"]["%v0"]["refusedBy"]
        n = w.pop("row 74 not, Linear combination")
        w["row 74 add, Linear combination"] = n
        with self.assertRaisesRegex(ValueError, "row/op"):
            self.check(r)

    def test_wrong_constraint_row(self):
        r = copy.deepcopy(self.record)
        w = r["wires"]["%v1"]["refusedBy"]
        n = w.pop("row 76 mul, Linear combination")
        w["row 82 mul, Linear combination"] = n
        # Row 82 depends on v1, so use independent earlier assertion instead.
        w.clear()
        w["row 73 constrain_to_boolean, Assign big"] = n
        with self.assertRaisesRegex(ValueError, "unreachable"):
            self.check(r)

    def test_missing_accepted_not_zero(self):
        r = copy.deepcopy(self.record)
        del r["wires"]["%v0"]["accepted"]
        with self.assertRaisesRegex(ValueError, "missing"):
            self.check(r)

    def test_no_refusals_is_not_skip(self):
        r = copy.deepcopy(self.record)
        r["wires"]["%v0"]["refusedBy"] = {}
        with self.assertRaisesRegex(ValueError, "cases !="):
            self.check(r)

    def moved(self, wire, count=1):
        """Count some refusals of a value as accepted and keep every sum."""
        record = copy.deepcopy(self.record)
        entry = record["wires"][wire]
        label = max(entry["refusedBy"], key=entry["refusedBy"].get)
        entry["refusedBy"][label] -= count
        entry["accepted"] += count
        return record

    def test_accepted_change_with_correct_sums(self):
        with self.assertRaisesRegex(ValueError, "%v66: changed non-public value accepted"):
            self.check(self.moved("%v66"))
        with self.assertRaisesRegex(ValueError, "accepted count differs"):
            self.check(self.moved("%input__noctium_bytes_a_0"))

    def test_named_case_with_correct_sums(self):
        doubled = copy.deepcopy(self.record)
        doubled["named"].append(copy.deepcopy(doubled["named"][0]))
        with self.assertRaisesRegex(ValueError, "duplicate named case"):
            self.check(doubled)
        early = copy.deepcopy(self.record)
        case = next(case for case in early["named"] if "%v75" in case["changed"])
        case["changed"], case["refusedBy"] = ["%v75"], "row 74 not, Linear combination"
        with self.assertRaisesRegex(ValueError, "named case refusal cannot be reached"):
            self.check(early)

    def test_another_circuit(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "proofs").mkdir()
            for part in ("Front", "Back"):
                name = f"proofs/EitherKeyBytes{part}.lean"
                text = (ROOT / name).read_text()
                (root / name).write_text(text.replace("123, 34,", "123, 32,", 1) if part == "Front" else text)
            with self.assertRaisesRegex(ValueError, "wrong circuit digest"):
                reader.read_circuit(root)

    def test_missing_record(self):
        with tempfile.TemporaryDirectory() as directory:
            with self.assertRaisesRegex(ValueError, "missing docs/development/either-key-hostile.json"):
                reader.load_record(Path(directory))

    def test_duplicate_key(self):
        with self.assertRaisesRegex(ValueError, "duplicate JSON key"):
            json.loads('{"x":0,"x":1}', object_pairs_hook=reader.unique)

    def test_every_field_and_list_entry(self):
        refused = unchecked = 0
        for path, value in entries(self.record):
            for action in ("change", "remove", "add"):
                variant = alter(self.record, path, action, value)
                if variant == self.record:
                    # An empty container is not a change; replace with incompatible type.
                    self.assertEqual(action, "change")
                    parent = variant
                    for key in path[:-1]:
                        parent = parent[key]
                    parent[path[-1]] = None
                try:
                    self.check(variant)
                except (ValueError, KeyError, TypeError):
                    refused += 1
                else:
                    self.assertTrue(uncheckable(path), f"undetected {action} {path}")
                    unchecked += 1
        print(f"Generated field/list mutations: {refused} refused, {unchecked} not independently checkable")


if __name__ == "__main__":
    unittest.main()
