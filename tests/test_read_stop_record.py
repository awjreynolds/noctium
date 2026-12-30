import copy
import json
from pathlib import Path
import re
import runpy
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
READER = runpy.run_path(str(ROOT / "scripts/proofs/read-stop-record.py"))
VERIFY = READER["verify"]
PATHS = READER["paths"]
DISPLAY = READER["display"]


def replacement(value):
    if type(value) is bool:
        return not value
    if type(value) is int:
        return value + 1
    if isinstance(value, str):
        if re.fullmatch(r"[0-9a-f]{40}|[0-9a-f]{64}", value):
            return ("0" if value[0] != "0" else "1") + value[1:]
        return value + " changed"
    return None


def at(record, path):
    for key in path:
        record = record[key]
    return record


def changes(record):
    for path in PATHS(record):
        if path:
            parent = at(record, path[:-1])
            key = path[-1]
            changed = copy.deepcopy(record)
            at(changed, path[:-1])[key] = replacement(parent[key])
            yield "change", path, changed
            changed = copy.deepcopy(record)
            del at(changed, path[:-1])[key]
            yield "remove", path, changed
            changed = copy.deepcopy(record)
            container = at(changed, path[:-1])
            if isinstance(parent, dict):
                container[str(key) + "_added"] = copy.deepcopy(parent[key])
            else:
                container.insert(key, copy.deepcopy(parent[key]))
            yield "add", path, changed
        value = at(record, path)
        if isinstance(value, list):
            changed = copy.deepcopy(record)
            at(changed, path).append("extra")
            yield "append", path, changed


class ReadStopRecord(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record, cls.inputs = READER["load_inputs"](ROOT)

    def test_current_record(self):
        result = VERIFY(self.record, self.inputs)
        self.assertEqual(set(PATHS(self.record)), set(result.checked) | set(result.uncheckable))
        self.assertFalse(set(result.checked) & set(result.uncheckable))
        self.assertIn(("live", "expected", "verifierSha256"), result.uncheckable)
        print(f"record fields: checked {len(result.checked)}, not checkable {len(result.uncheckable)}")

    def refuses(self, path, value, diagnostic):
        changed = copy.deepcopy(self.record)
        at(changed, path[:-1])[path[-1]] = value
        with self.assertRaisesRegex(ValueError, diagnostic):
            VERIFY(changed, self.inputs)

    def test_digest_from_repository(self):
        path = ("files", "proofs/EitherKeyRules.lean")
        self.refuses(path, replacement(at(self.record, path)), "Digest of repository file")

    def test_readback_before_first_call(self):
        path = ("live", "stops", "A", "deploy", "readAtHeight")
        height = at(self.record, ("live", "stops", "A", "stop", "height"))
        self.refuses(path, height + 1, "Readback at event height|readback not before first call")

    def test_distinct_addresses(self):
        self.refuses(("live", "stops", "A", "address"),
                     at(self.record, ("live", "stops", "B", "address")), "two different contract addresses")

    def test_unknown_field(self):
        changed = copy.deepcopy(self.record)
        changed["live"]["unexpected"] = "ignored?"
        with self.assertRaisesRegex(ValueError, "unknown or missing field|unclassified record field"):
            VERIFY(changed, self.inputs)

    def test_duplicate_json_field(self):
        with self.assertRaisesRegex(ValueError, "duplicate field: a"):
            READER["parse"]('{"a":1,"a":2}')

    def test_missing_required_files(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            with self.assertRaisesRegex(ValueError, READER["TRACE"]):
                READER["load_inputs"](root)
            trace = root / READER["TRACE"]
            trace.parent.mkdir(parents=True)
            trace.write_text(json.dumps(self.record))
            with self.assertRaisesRegex(ValueError, READER["HOSTILE"]):
                READER["load_inputs"](root)

    def test_hostile_digest(self):
        path = ("hostile", "sha256")
        self.refuses(path, replacement(at(self.record, path)), "Separate hostile record")

    def test_every_field_and_list_entry(self):
        baseline = VERIFY(self.record, self.inputs)
        refused = not_checkable = 0
        counts = {}
        for action, path, changed in changes(self.record):
            with self.subTest(action=action, path=DISPLAY(path)):
                counts[action] = counts.get(action, 0) + 1
                try:
                    VERIFY(changed, self.inputs)
                except ValueError:
                    refused += 1
                else:
                    self.assertEqual(action, "change", "a missing or extra field passed")
                    self.assertIn(path, baseline.uncheckable, "a checked field mutation passed")
                    self.assertNotEqual(at(changed, path), at(self.record, path))
                    not_checkable += 1
        self.assertEqual(refused + not_checkable, sum(counts.values()))
        self.assertGreater(refused, 0)
        self.assertGreater(not_checkable, 0)
        print(f"record mutations: {counts}; refused {refused}; not checkable {not_checkable}")


if __name__ == "__main__":
    unittest.main()
