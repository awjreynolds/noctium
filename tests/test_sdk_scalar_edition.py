"""Check how a ScalarWitness edition is written, and that a changed one is refused."""
import copy
import hashlib
import io
import json
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import Mock, patch

ROOT = Path(__file__).resolve().parents[1]
EDITION = runpy.run_path(str(ROOT / "scripts/proofs/check-sdk-scalar-edition.py"))
GLOBALS = EDITION["main"].__globals__
RECEIPTS = runpy.run_path(str(ROOT / "tests/sdk_registration_receipts.py"))
RUN, LATER = RECEIPTS["RUN"], RECEIPTS["LATER"]
MEASURED = {
    "operation": EDITION["OP"], "releaseApproved": False, "target": {"name": "synthetic", "sha256": "1" * 64},
    "artifacts": {"sha256": {EDITION["OP"] + ".zkir": "2" * 64}, "nativeCircuitQualified": False},
    "bundle": {"manifestSha256": "3" * 64, "verifierKeySha256": "4" * 64, "parametersSha256": "5" * 64},
    "processorComparison": {"k": 9}, "openGates": ["host"]}
REVIEWED = EDITION["encode"]({**MEASURED, **RUN})
WRITTEN = EDITION["encode"]({**MEASURED, **LATER})
INPUTS = ("reports", "artifacts", "boundaries.json", "statement.json")


def leaves(value, path=()):
    if isinstance(value, dict):
        for key, item in value.items():
            yield from leaves(item, (*path, key))
    elif isinstance(value, list):
        for index, item in enumerate(value):
            yield from leaves(item, (*path, index))
    else:
        yield path, value


def changed(value):
    if isinstance(value, bool):
        return not value
    if isinstance(value, int):
        return value + 1
    return value[:-1] + ("0" if value[-1] != "0" else "1")


def replaced(record, path):
    result = copy.deepcopy(record)
    parent = result
    for key in path[:-1]:
        parent = parent[key]
    parent[path[-1]] = changed(parent[path[-1]])
    return result


class Edition(unittest.TestCase):
    def setUp(self):
        self.work = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.record = self.work / "edition.json"
        current = self.work / "current.json"
        current.write_bytes(REVIEWED)
        self.enterContext(patch.dict(GLOBALS, CURRENT_RECORD=current,
                                     CURRENT_RECORD_PIN=hashlib.sha256(REVIEWED).hexdigest()))
        self.enterContext(patch.dict(GLOBALS, measure=lambda *_: copy.deepcopy(MEASURED)))
        self.enterContext(self.runs(LATER, LATER))
        self.enterContext(patch.dict(GLOBALS["NAMED"], identity=lambda _: LATER))

    def runs(self, *values):
        return patch.dict(GLOBALS["NAMED"], committed_identity=Mock(side_effect=values))

    def run_command(self, *options):
        output = io.TextIOWrapper(io.BytesIO(), write_through=True)
        with patch("sys.argv", ["edition", *map(str, options), *INPUTS]), \
                redirect_stdout(output), redirect_stderr(io.StringIO()) as errors:
            code = EDITION["main"]()
        return code, output.buffer.getvalue(), errors.getvalue()

    def refuse(self, message):
        code, output, errors = self.run_command()
        self.assertEqual((code, output), (2, b""))
        self.assertIn(message, errors)

    def name_as_current(self, data):
        self.record.write_bytes(data)
        return patch.dict(GLOBALS, CURRENT_RECORD=self.record, CURRENT_RECORD_PIN=hashlib.sha256(data).hexdigest())

    def test_a_later_run_writes_the_reviewed_values_with_its_own_commit(self):
        code, output, _ = self.run_command("--write", self.record)
        self.assertEqual(code, 0)
        self.assertEqual(json.loads(output),
                         {"record": str(self.record), "sha256": hashlib.sha256(WRITTEN).hexdigest(),
                          "comparedWithEarlier": True})
        self.assertEqual(self.record.read_bytes(), WRITTEN)
        self.assertEqual(self.run_command(), (0, REVIEWED, ""))
        with self.name_as_current(WRITTEN):
            self.assertEqual(self.run_command(), (0, WRITTEN, ""))

    def test_uncommitted_sources_or_a_moved_checkout_write_nothing(self):
        for values, text in (([ValueError("uncommitted source changes")], "uncommitted source changes"),
                             ([LATER, RUN], "checkout changed"),
                             ([LATER, ValueError("uncommitted source changes")], "uncommitted source changes")):
            with self.subTest(text=text), self.runs(*values):
                code, output, errors = self.run_command("--write", self.record)
                self.assertEqual((code, output), (2, b""))
                self.assertIn(text, errors)
                self.assertFalse(self.record.exists())

    def test_a_missing_or_malformed_run_is_refused(self):
        for key, data in RECEIPTS["bad_runs"](json.loads(REVIEWED)):
            with self.subTest(key=key, data=data), self.name_as_current(data):
                code, output, errors = self.run_command()
                self.assertEqual((code, output), (2, b""))
                self.assertRegex(errors, f"does not name its {key}|no {key}|old target")

    def test_an_edition_of_another_compiler_is_refused(self):
        with self.name_as_current(EDITION["encode"]({**MEASURED, **RUN, "compilerDigest": "0" * 64})):
            self.refuse("wrong compiler digest")

    def write_measured(self, *changes):
        measured = copy.deepcopy(MEASURED)
        for path, value in changes:
            parent = measured
            for key in path[:-1]:
                parent = parent[key]
            self.assertNotEqual(parent[path[-1]], value)
            parent[path[-1]] = value
        with patch.dict(GLOBALS, measure=lambda *_: measured), self.runs(LATER, LATER):
            return self.run_command("--write", self.record)

    def test_the_first_edition_of_a_circuit_or_target_has_no_earlier_one(self):
        key = (("bundle", "verifierKeySha256"), "0" * 64)
        circuit = (("artifacts", "sha256", EDITION["OP"] + ".zkir"), "0" * 64)
        target = (("target", "sha256"), "0" * 64)
        for change in (circuit, target):
            with self.subTest(change=change):
                code, output, errors = self.write_measured(change, key)
                self.assertEqual((code, errors), (0, ""))
                self.assertIs(json.loads(output)["comparedWithEarlier"], False)
                self.record.unlink()

    def test_another_key_for_the_circuit_of_the_earlier_edition_is_refused(self):
        for path, value in ((("bundle", "verifierKeySha256"), "0" * 64), (("processorComparison", "k"), 8),
                            (("bundle", "parametersSha256"), "0" * 64)):
            with self.subTest(path=path):
                code, output, errors = self.write_measured((path, value))
                self.assertEqual((code, output), (2, b""))
                self.assertIn("different key for the circuit", errors)
                self.assertFalse(self.record.exists())

    def test_an_existing_edition_is_not_replaced(self):
        self.record.write_bytes(b"reviewed")
        code, output, errors = self.run_command("--write", self.record)
        self.assertEqual((code, output), (2, b""))
        self.assertIn("File exists", errors)
        self.assertEqual(self.record.read_bytes(), b"reviewed")

    def test_a_hand_changed_edition_is_refused_under_the_reviewed_digest(self):
        record = replaced(json.loads(REVIEWED), ("processorComparison", "k"))
        self.record.write_bytes(EDITION["encode"](record))
        with patch.dict(GLOBALS, CURRENT_RECORD=self.record):
            self.refuse("differs from reviewed evidence")

    def test_every_hand_changed_value_is_refused_under_its_own_digest(self):
        record = json.loads(REVIEWED)
        paths = [path for path, _ in leaves(MEASURED)]
        self.assertEqual({path[0] for path in paths} | set(RUN), set(record))
        for path in paths:
            with self.subTest(path=path), self.name_as_current(EDITION["encode"](replaced(record, path))):
                self.refuse("edition changed")

    def test_removed_added_and_reformatted_content_is_refused(self):
        record = json.loads(REVIEWED)
        variants = [EDITION["encode"]({key: value for key, value in record.items() if key != name})
                    for name in MEASURED]
        variants += [EDITION["encode"]({**record, "note": "reviewed"}), REVIEWED + b"\n",
                     json.dumps(record, sort_keys=True).encode()]
        for data in variants:
            with self.name_as_current(data):
                self.refuse("edition changed")


class ProcessorComparison(unittest.TestCase):
    def setUp(self):
        self.path = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve() / "statement.json"
        self.row = {"plan": "claim.impact.json", "zkir": "claim.zkir",
                    "artifactSha256": {"claim.impact.json": "11" * 32, "claim.zkir": "22" * 32}}
        self.sample = {"operation": EDITION["OP"], "callSha256": "22" * 32, "impactSha256": "11" * 32,
                       "k": 9, "verifierKeySha256": "33" * 32, "cases": [1, 2, 3], "proofStatement": ["1", "2"],
                       "changes": [["privateTape", 0, "1", True], ["statement", 1, "2", False]]}

    def join(self, **values):
        self.path.write_text(json.dumps({**self.sample, **values}))
        return EDITION["comparison_identity"](self.path, self.row, "33" * 32)

    def test_the_edition_takes_the_size_of_the_compared_key(self):
        for k in (9, 10, 14):
            joined = self.join(k=k)
            self.assertEqual(joined, {"sha256": hashlib.sha256(self.path.read_bytes()).hexdigest(), "k": k,
                                      "caseCount": 3, "statementWidth": 2, "changes": 2, "refusals": 1})

    def test_another_key_or_size_is_refused(self):
        for values in ({"k": 0}, {"k": "9"}, {"k": 9.0}, {"k": True}, {"verifierKeySha256": "44" * 32}):
            with self.subTest(values=values), self.assertRaisesRegex(ValueError, "verifier key"):
                self.join(**values)

    def test_another_operation_circuit_or_plan_is_refused(self):
        for name in ("operation", "callSha256", "impactSha256"):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "processor inputs"):
                self.join(**{name: "44" * 32})


class Bundle(unittest.TestCase):
    def test_the_edition_names_its_bundle_and_no_run(self):
        build = {"bundleManifestSha256": "6" * 64, "verifierKeySha256": "7" * 64, "parametersSha256": "8" * 64}
        asked = []
        coverage = {"target": {"name": "synthetic"}, "registrySha256": "9" * 64}
        with patch.dict(EDITION["DEPLOYED"], identity=lambda *names: asked.append(names) or build):
            bundle = EDITION["bundle_identity"]({"row": 1}, coverage)
        self.assertEqual(asked, [({"row": 1}, coverage["target"], coverage["registrySha256"])])
        self.assertEqual(bundle, {"manifestSha256": "6" * 64, "verifierKeySha256": "7" * 64,
                                  "parametersSha256": "8" * 64})


if __name__ == "__main__":
    unittest.main()
