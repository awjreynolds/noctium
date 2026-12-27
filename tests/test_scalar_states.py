"""The recorded ScalarWitness states agree with the bundle pins and with every copy of them."""
import hashlib
import json
from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
WRITER = runpy.run_path(str(ROOT / "scripts/proofs/write-scalar-states.py"))
FIXTURE = WRITER["FIXTURE"]
STATES = WRITER["STATES"]
RECORD = json.loads((STATES / "states.json").read_bytes())
COPIES = WRITER["COPIES"]


def renewed(record):
    return {name: "f" * 64 if name.endswith("Sha256") else value + 1 for name, value in record.items()}


class ScalarStates(unittest.TestCase):
    def test_the_record_describes_the_three_state_files(self):
        for field, name in (("deploymentSha256", "deployment"), ("callSha256", "call"),
                            ("secondCallSha256", "second-call")):
            with self.subTest(name=name):
                state = (STATES / f"{name}.bin").read_bytes()
                self.assertEqual(len(state), RECORD["stateBytes"])
                self.assertEqual(hashlib.sha256(state).hexdigest(), RECORD[field])

    def test_the_states_belong_to_the_pinned_bundle(self):
        self.assertEqual(RECORD["manifestSha256"], FIXTURE["MANIFEST"])
        self.assertEqual(RECORD["circuitSha256"], FIXTURE["CIRCUIT"])

    def test_the_sdk_fixture_names_the_pinned_bundle(self):
        text = (ROOT / "sdk/typescript/test/proof/scalar-fixture.mjs").read_text()
        for name in ("MANIFEST", "PARAMETERS", "PLAN"):
            with self.subTest(name=name):
                self.assertEqual(text.count(FIXTURE[name]), 1)

    def test_every_host_copy_has_the_recorded_values(self):
        for name in COPIES:
            with self.subTest(name=name):
                text = (ROOT / name).read_text()
                self.assertEqual(WRITER["copied"](text, name, RECORD, RECORD), text)

    def test_a_new_record_replaces_each_copied_value(self):
        new = renewed(RECORD)
        for name, fields in COPIES.items():
            with self.subTest(name=name):
                text = WRITER["copied"]((ROOT / name).read_text(), name, RECORD, new)
                for field in fields:
                    self.assertNotIn(str(RECORD[field]), text)
                    self.assertIn(str(new[field]), text)

    def test_a_copy_without_the_old_value_is_refused(self):
        for name in COPIES:
            with self.subTest(name=name), self.assertRaisesRegex(SystemExit, name):
                WRITER["copied"]((ROOT / name).read_text(), name, renewed(RECORD), RECORD)

    def test_each_changed_file_is_named(self):
        with tempfile.TemporaryDirectory() as directory:
            fresh = Path(directory)
            for name in WRITER["FILES"]:
                (fresh / name).write_bytes((STATES / name).read_bytes())
            self.assertEqual(WRITER["differences"](fresh), {})
            (fresh / "states.json").write_text(json.dumps(renewed(RECORD)))
            (fresh / "call.bin").write_bytes(b"changed")
            self.assertEqual(set(WRITER["differences"](fresh)),
                             {STATES / "states.json", STATES / "call.bin", *(ROOT / name for name in COPIES)})

    def test_another_bundle_is_refused_before_the_build(self):
        with tempfile.TemporaryDirectory() as directory:
            prepared = Path(directory)
            (prepared / "bundle").mkdir()
            (prepared / "bundle/manifest.json").write_text("{}")
            with patch.object(WRITER["subprocess"], "run") as command:
                with self.assertRaisesRegex(SystemExit, "does not have the pinned SHA-256"):
                    WRITER["build"](prepared, prepared / "states")
                command.assert_not_called()


class ColdKeyRecords(unittest.TestCase):
    def setUp(self):
        self.linux = runpy.run_path(str(ROOT / "scripts/proofs/replay-sdk-scalar-linux.py"))
        self.cold = self.linux["COLD"]
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.work = Path(directory.name)
        self.source = self.work / "source"
        for name in (self.cold["STATE_RECORD"], *self.cold["STATE_FILES"].values(),
                     "runtime/tests/sdk_scalar_key.rs", "runtime/Cargo.lock"):
            (self.source / name).parent.mkdir(parents=True, exist_ok=True)
            (self.source / name).write_bytes((ROOT / name).read_bytes())

    def cold_key(self):
        passed = (b"test emitted_scalar_key_matches_both_retained_states ... ok\n"
                  b"test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out\n")
        check = self.cold["check_key"]
        with patch.dict(check.__globals__, environment=lambda work: {}, command=lambda *arguments: passed), \
                patch.dict(self.cold["VERIFY"], checked=lambda *arguments: b""):
            return check(self.work, "binary")

    def test_the_cold_rebuild_reports_the_recorded_key_and_states(self):
        key = self.cold_key()
        self.assertEqual(key["verifierKeySha256"], RECORD["verifierKeySha256"])
        self.assertEqual(key["stateSha256"], {"deploy": RECORD["deploymentSha256"], "call": RECORD["callSha256"]})

    def test_the_linux_run_needs_the_same_record(self):
        key = self.cold_key()
        for name, pin in self.linux["key_checks"](self.source, key).items():
            with self.subTest(name=name):
                self.assertEqual(hashlib.sha256((self.work / name).read_bytes()).hexdigest(), pin)
        with self.assertRaisesRegex(ValueError, "recorded verifier key"):
            self.linux["key_checks"](self.source, key | {"verifierKeySha256": "0" * 64})


if __name__ == "__main__":
    unittest.main()
